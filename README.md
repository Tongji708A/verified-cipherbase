# Verified Cipherbase Trusted-Hardware Orthogonal SQL Engine in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-cipherbase/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-cipherbase/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Orthogonal Security with Cipherbase* by Arvind Arasu, Spyros Blanas, Ken Eguro, Raghav Kaushik, Donald Kossmann, Ravi Ramamurthy, and Ramarathnam Venkatesan (6th Biennial Conference on Innovative Data Systems Research — CIDR 2013), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Cipherbase** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Relational Equivalence of Split Untrusted-DBMS + Trusted-Module Execution (`OrthogonalPlanPartition.lean`)**: Proves `R.filter (fun t => pPlain t && pEnc t) = (R.filter pPlain).filter pEnc` and strict candidate-volume reduction `|(R.filter pPlain)| ≤ |R|` (`pushing plaintext predicates down to commodity DBMS indices cuts TM traffic by orders of magnitude without altering a single output row`!).
- **`B×` PCIe / Co-Processor Latency Amortization (`BatchedTMBufferAmortize.lean`)**: Proves batching `B` tuple predicates reduces boundary round-trips from `N` down to `⌈N / B⌉`.
- **Randomized-Storage `RND` Indistinguishability (`EncryptedBTreeCompareOracle.lean`)**: Proves probabilistic salted encryption hides duplicate salary/diagnosis frequencies at rest (unlike CryptDB's `DET`/`OPE` columns!).
- **Unpushed Plaintext-Filter PCIe Saturation & Deterministic-Column Histogram Leak Counterexamples (`CipherbaseSoundnessExtractor.lean`)**: Machine-checks `100×` PCIe bottleneck saturation when `pPlain` isn't pushed down before TM evaluation, and equal-plaintext frequency leakage under deterministic `DET` encryption.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Cipherbase's *orthogonal security* relational algebra invariant (`separating logical SQL semantics from physical column encryption tags!`!): partitioning any mixed query `σ_{P_plain ∧ P_enc}(R)` so the untrusted commodity SQL Server filters `σ_{P_plain}(R)` natively at full index speed FIRST and streams ONLY the surviving encrypted candidate columns into the Trusted Module (`TM` / FPGA) for `σ_{P_enc}`! | `orthogonal_split_execution_equals_monolithic_joint_filter`, `pushing_plaintext_predicate_first_strictly_bounds_tm_ingress`, `selective_1_percent_plaintext_index_cuts_tm_tuples_100x`, `final_output_cardinality_at_most_stage1_candidates`, `tautological_true_plaintext_predicate_falls_back_to_full_tm_scan` | [`OrthogonalPlanPartition.lean`](VerifiedCipherbase/OrthogonalPlanPartition.lean) |
| Cipherbase's PCIe / enclave call batching: packing `B` encrypted expression tuples into `1` Trusted Module invocation (`reducing per-tuple PCIe RTT latency by B×`!) | `batching_strictly_reduces_pcie_round_trips`, `concrete_batch_512_tuples_cuts_1m_pcie_calls_to_1954`, `all_N_tuples_covered_by_ceiling_batches`, `in_tm_stack_machine_evaluates_k_instruction_expression_in_1_pcie_crossing`, `stateless_tm_scales_across_F_parallel_fpga_cards` | [`BatchedTMBufferAmortize.lean`](VerifiedCipherbase/BatchedTMBufferAmortize.lean) |
| Inside-TM encrypted B+-tree key comparison (`TM decrypts (ct_probe, ct_pivot), returns comparison sign ∈ {-1, 0, +1} without ever exposing plaintext values or unstable mutable CryptDB OPE ciphertexts on disk`!) | `probabilistic_salted_encryption_assigns_distinct_ciphertexts_to_identical_salaries`, `tm_decrypt_and_compare_recovers_exact_strict_order_independent_of_ivs`, `tm_comparator_irreflexive_and_transitive_for_btree_invariants`, `rnd_ciphertext_hides_value_from_disk_snapshot_attacker`, `btree_lookup_depth_logarithmic_20_comparisons_for_million_rows` | [`EncryptedBTreeCompareOracle.lean`](VerifiedCipherbase/EncryptedBTreeCompareOracle.lean) |
| TWO critical CIDR'13 counterexamples: (1) **Inverted Filter Order (`Evaluating Expensive TM Predicate P_enc Before Selective Plaintext Index Filter P_plain`)** (`wasting 1,000× PCIe bandwidth & leaking intermediate pass counts earlier than necessary!`), and (2) **Deterministic/OPE Disk Storage Frequency-Histogram Leak vs. Cipherbase Probabilistic `RND` Storage**! | `deterministic_det_encryption_preserves_exact_plaintext_frequency_histogram`, `cipherbase_salted_rnd_flattens_ciphertext_multiplicity_to_1`, `unpushed_plaintext_filter_wastes_990000_co_processor_decryptions`, `unbatched_tuple_by_tuple_tm_calls_incur_512x_pcie_overhead` | [`CipherbaseSoundnessExtractor.lean`](VerifiedCipherbase/CipherbaseSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Cipherbase Stores Every Sensitive Column in `RND` (`Probabilistic AES`) Instead of CryptDB's `DET`/`OPE` Onions! ([`EncryptedBTreeCompareOracle.lean`](VerifiedCipherbase/EncryptedBTreeCompareOracle.lean))**:
   - **Open Problem During Verification**: CryptDB (`SOSP'11`) had to strip columns permanently down to deterministic `DET` (for `JOIN`/`GROUP BY`) or order-preserving `OPE` (for `ORDER BY`/range), allowing frequency-analysis (`Naveed-Kamara-Wright CCS'15`) to recover `80%+` of hospital records from a stolen disk snapshot!
   - **Our Solution**: Cipherbase keeps 100% of disk ciphertexts in **probabilistic `RND` encryption** (so two identical `'HIV+'` cells have completely unrelated ciphertexts on disk!) and delegates `compare(ct_1, ct_2)` / expression evaluation to the stateless Trusted Module!
2. **Predicate Pushdown Commutativity Preserving Exact SQL Semantics ([`OrthogonalPlanPartition.lean`](VerifiedCipherbase/OrthogonalPlanPartition.lean))**:
   - **Open Problem During Verification**: Does splitting `WHERE year = 2026 AND salary > Enc(200000)` across untrusted SQL Server and Trusted Hardware change multiset query answers?
   - **Our Solution**: Proving `List.filter_filter` equivalence guarantees bit-identical relational semantics (`orthogonal security`)!

## Scope

This repository mechanizes Cipherbase's orthogonal `List.filter_filter` untrusted/TM plan decomposition, `⌈N / B⌉` PCIe tuple batching, `RND`-storage frequency hiding, and unpushed-filter / `DET`-histogram counterexamples.

## Axiom Audit

[`VerifiedCipherbase/Audit/Axioms.lean`](VerifiedCipherbase/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedCipherbase/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_cipherbase,
  author       = {Xu, Hao},
  title        = {{Verified Cipherbase}: A {Lean~4} Formalization of Orthogonal Column-Level Plaintext/Encrypted Co-Processor SQL Execution, Expression-Tree Split Evaluation Across Untrusted DBMS and Secure FPGA/TM, Batched Tuple-Page Context Amortization, and Leaky-Predicate Pushdown Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-cipherbase}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Orthogonal Security with Cipherbase* by Arvind Arasu, Spyros Blanas, Ken Eguro, Raghav Kaushik, Donald Kossmann, Ravi Ramamurthy, and Ramarathnam Venkatesan (6th Biennial Conference on Innovative Data Systems Research — CIDR 2013). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
