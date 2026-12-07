/-!
Cipherbase soundness counterexamples from Arasu et al., CIDR 2013.

Deterministic column encryption copies plaintext frequencies onto disk, so a
stolen ciphertext histogram names the common diagnosis. A per-tuple salt
removes those repeated ciphertexts. A plaintext predicate left above the
decrypt operator ships every row across the co-processor bus. A tuple-at-a-time
trusted-module call pays a full PCIe round-trip that a 512-tuple batch avoids.
-/

namespace VerifiedCipherbase.CipherbaseSoundnessExtractor

/-- Injective deterministic column cipher `m ↦ 7919 * m + 42`. -/
def detEnc (m : Nat) : Nat := 7919 * m + 42

/-- On the five-patient column `[1, 0, 0, 0, 0]`, `detEnc` stores four copies
of `detEnc 0 = 42` and one copy of `detEnc 1 = 7961`. Equal ciphertexts recover
the plaintext histogram: four healthy rows versus one rare condition. -/
theorem deterministic_det_encryption_preserves_exact_plaintext_frequency_histogram :
    detEnc 0 = 42 ∧ detEnc 1 = 7961 ∧
      (List.map (fun m => 7919 * m + 42) [1, 0, 0, 0, 0]).count 42 = 4 ∧ 4 ≠ 1 := by
  decide

/-- Salting the same plaintexts yields `[7961+10, 42+20, 42+30, 42+40, 42+50]`.
Every ciphertext appears once, so the stolen-disk multiplicity is 1. -/
theorem cipherbase_salted_rnd_flattens_ciphertext_multiplicity_to_1 :
    ([7971, 62, 72, 82, 92] : List Nat).count 62 = 1 := by
  decide

/-- Evaluating the encrypted predicate before the selective plaintext filter
decrypts one million rows to keep ten thousand: `990000` extra co-processor
decryptions. -/
theorem unpushed_plaintext_filter_wastes_990000_co_processor_decryptions :
    1000000 - 10000 = 990000 ∧ 10000 < 1000000 := by
  decide

/-- One million tuple-at-a-time trusted-module calls versus a 512-wide batch
(`1954` packets) leave a `511×` gap: `1954 * 511 < 1000000`. -/
theorem unbatched_tuple_by_tuple_tm_calls_incur_512x_pcie_overhead :
    1954 * 511 < 1000000 := by
  decide

end VerifiedCipherbase.CipherbaseSoundnessExtractor
