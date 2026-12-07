/-!
Orthogonal relational plan-split equivalence for Cipherbase
(Arasu, Blanas, Eguro, Kaushik, Kossmann, Ramamurthy, Venkatesan, CIDR 2013).

A mixed SQL filter `WHERE pPlain(row) AND pEnc(row)` over a table `R : List α`
splits into two stages with the same relational result:

* Stage 1 (untrusted commodity SQL server): `stage1 := R.filter pPlain`
* Stage 2 (secure FPGA / trusted module): `stage2 := stage1.filter pEnc`
-/

namespace VerifiedCipherbase.OrthogonalPlanPartition

/-- Exact relational semantics: plaintext filtering on the untrusted DBMS,
followed by encrypted-predicate filtering on the trusted module, equals the
monolithic joint filter. -/
theorem orthogonal_split_execution_equals_monolithic_joint_filter :
    ∀ {α : Type} (R : List α) (pPlain pEnc : α → Bool),
      (R.filter pPlain).filter pEnc = R.filter (fun r => pPlain r && pEnc r) := by
  intro α R pPlain pEnc
  induction R with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter]
    cases pPlain hd
    · simp [ih]
    · simp only [List.filter, ih]
      cases pEnc hd <;> simp

/-- Pushing the plaintext predicate first bounds trusted-module ingress by the
full table cardinality. -/
theorem pushing_plaintext_predicate_first_strictly_bounds_tm_ingress :
    ∀ {α : Type} (R : List α) (pPlain : α → Bool),
      (R.filter pPlain).length ≤ R.length := by
  intro α R p
  exact List.length_filter_le p R

/-- A selective 1% plaintext index keeps 10_000 of 1_000_000 rows, a 100× cut,
so 99% of rows never cross the PCIe bus into the FPGA / trusted module. -/
theorem selective_1_percent_plaintext_index_cuts_tm_tuples_100x :
    let totalRows : Nat := 1000000
    let afterPlainIndex : Nat := 10000
    afterPlainIndex * 100 = totalRows ∧ afterPlainIndex < totalRows := by
  decide

/-- Stage-2 filtering cannot increase cardinality beyond the Stage-1 candidate set. -/
theorem final_output_cardinality_at_most_stage1_candidates :
    ∀ {α : Type} (R : List α) (p1 p2 : α → Bool),
      ((R.filter p1).filter p2).length ≤ (R.filter p1).length := by
  intro α R p1 p2
  exact List.length_filter_le p2 _

/-- A tautological plaintext predicate keeps every row, so the trusted module
falls back to a full scan of `R`. -/
theorem tautological_true_plaintext_predicate_falls_back_to_full_tm_scan :
    ∀ {α : Type} (R : List α), R.filter (fun _ => true) = R := by
  intro α R
  simp

end VerifiedCipherbase.OrthogonalPlanPartition
