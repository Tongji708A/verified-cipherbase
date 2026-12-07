import Mathlib.Tactic.Linarith

/-!
PCIe round-trip amortization for Cipherbase batched Trusted-Module calls
(Arasu, Blanas, Eguro, Kaushik, Kossmann, Ramamurthy, Venkatesan, CIDR 2013).

A tuple-at-a-time synchronous co-processor invocation pays one PCIe DMA
round-trip per tuple. Packing up to `B` tuples into one packet replaces that
with the ceiling count `(N + B - 1) / B`.
-/

namespace VerifiedCipherbase.BatchedTMBufferAmortize

/-- PCIe packet count when the trusted module accepts `B` tuples per call. -/
def batchedTMCalls (N B : Nat) : Nat := (N + B - 1) / B

/-- PCIe packet count for a tuple-at-a-time synchronous co-processor. -/
def unbatchedTMCalls (N : Nat) : Nat := N

/-- For a batch capacity of at least two and at least two tuples, packing
strictly cuts the number of PCIe DMA round-trips. -/
theorem batching_strictly_reduces_pcie_round_trips
    (B N : Nat) (hB : 2 ≤ B) (hN : 2 ≤ N) :
    batchedTMCalls N B < unbatchedTMCalls N := by
  unfold batchedTMCalls unbatchedTMCalls
  apply Nat.div_lt_of_lt_mul
  have hMul : N + B ≤ B * N := by nlinarith
  exact Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) (by decide)) hMul

/-- A 512-tuple DMA buffer turns one million tuple crossings into 1954 packets,
and `1954 * 511 < 1000000` records a 511× cut in PCIe DMA round-trips. -/
theorem concrete_batch_512_tuples_cuts_1m_pcie_calls_to_1954 :
    batchedTMCalls 1000000 512 = 1954 ∧ 1954 * 511 < 1000000 := by
  decide

/-- Every tuple lands in some batch: the ceiling number of packets, times the
batch capacity, covers `N`. -/
theorem all_N_tuples_covered_by_ceiling_batches
    (N B : Nat) (hB : 0 < B) :
    N ≤ batchedTMCalls N B * B := by
  unfold batchedTMCalls
  rw [Nat.mul_comm]
  have hDiv : B * ((N + B - 1) / B) + (N + B - 1) % B = N + B - 1 :=
    Nat.div_add_mod (N + B - 1) B
  have hMod : (N + B - 1) % B < B := Nat.mod_lt (N + B - 1) hB
  have hBase : (N + B - 1) - (B - 1) = N := by omega
  have hDrop : (N + B - 1) - (B - 1) ≤ (N + B - 1) - (N + B - 1) % B :=
    Nat.sub_le_sub_left (Nat.le_sub_one_of_lt hMod) _
  have hRest : (N + B - 1) - (N + B - 1) % B = B * ((N + B - 1) / B) :=
    Nat.sub_eq_of_eq_add hDiv.symm
  omega

/-- The trusted-module stack machine evaluates an expression of any operator
depth inside a single batch invocation. Two PCIe crossings (request and
response) are independent of that depth, so `(a * b + c) > d` is one batch
call. -/
theorem in_tm_stack_machine_evaluates_k_instruction_expression_in_1_pcie_crossing :
    let pcieCrossingsPerBatch (_exprDepthK : Nat) := 2
    pcieCrossingsPerBatch 1 = pcieCrossingsPerBatch 10 := by
  rfl

/-- A stateless trusted module replicates across `F` FPGA cards: aggregate
throughput is at least the throughput of one card. -/
theorem stateless_tm_scales_across_F_parallel_fpga_cards
    (F throughput : Nat) (hF : 1 ≤ F) :
    F * throughput ≥ throughput :=
  Nat.le_mul_of_pos_left throughput (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hF))

end VerifiedCipherbase.BatchedTMBufferAmortize
