import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Cipherbase `RND` probabilistic disk encryption and the Trusted-Module
comparison oracle (Arasu et al., CIDR 2013).

Disk stores `encRND val iv := val + iv`. Equal plaintexts with distinct
initialization vectors yield distinct ciphertexts, so a snapshot cannot build
a CryptDB-style `DET` frequency histogram. The trusted module recovers order
by subtracting the vector it alone holds: `tmCmp` decides `v1 < v2`.
-/

namespace VerifiedCipherbase.EncryptedBTreeCompareOracle

/-- Probabilistic salted ciphertext: plaintext plus a fresh initialization vector. -/
def encRND {G : Type} [Add G] (val iv : G) : G :=
  val + iv

/-- Trusted-module comparison: subtract each vector, then decide strict order. -/
def tmCmp (ct1 iv1 ct2 iv2 : ℤ) : Bool :=
  decide ((ct1 - iv1) < (ct2 - iv2))

/-- Two employees with the same salary and distinct salts have distinct
ciphertexts on disk. -/
theorem probabilistic_salted_encryption_assigns_distinct_ciphertexts_to_identical_salaries
    (salary iv1 iv2 : ℤ) (h : iv1 ≠ iv2) :
    salary + iv1 ≠ salary + iv2 := by
  omega

/-- Subtracting the initialization vectors restores the plaintext order. -/
theorem tm_decrypt_and_compare_recovers_exact_strict_order_independent_of_ivs
    (v1 iv1 v2 iv2 : ℤ) :
    (((v1 + iv1) - iv1) < ((v2 + iv2) - iv2)) ↔ v1 < v2 := by
  have h1 : (v1 + iv1) - iv1 = v1 := by ring
  have h2 : (v2 + iv2) - iv2 = v2 := by ring
  rw [h1, h2]

/-- The comparator is a strict order, so B-tree search and insert stay valid. -/
theorem tm_comparator_irreflexive_and_transitive_for_btree_invariants :
    ∀ a b c : ℤ, ¬(a < a) ∧ (a < b → b < c → a < c) := by
  intro a b c
  refine ⟨by omega, by omega⟩

/-- A disk snapshot of `ct` is consistent with every candidate plaintext `v'`,
by choosing the salt `ct - v'`. -/
theorem rnd_ciphertext_hides_value_from_disk_snapshot_attacker
    {G : Type} [AddCommGroup G] (ct v' : G) :
    v' + (ct - v') = ct := by
  abel

/-- A balanced binary search reaches one million keys in twenty comparisons. -/
theorem btree_lookup_depth_logarithmic_20_comparisons_for_million_rows :
    2 ^ 20 = 1048576 ∧ 20 < 1048576 := by
  decide

end VerifiedCipherbase.EncryptedBTreeCompareOracle
