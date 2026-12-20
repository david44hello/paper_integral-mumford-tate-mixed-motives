-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import MixedMumfordTate.Defs.WeightAlgebra
public import MixedMumfordTate.Defs.AdelicTopology
public import MixedMumfordTate.Defs.AffineComparison
public import MixedMumfordTate.Defs.MixedMotive
public import MixedMumfordTate.Defs.AbelJacobi

import MixedMumfordTate.Proofs.Section1
import MixedMumfordTate.Proofs.LatticeSmithProofs
import MixedMumfordTate.Proofs.Section2
import MixedMumfordTate.Proofs.WeightAlgebraProofs
import MixedMumfordTate.Proofs.AdelicTopologyProofs
import MixedMumfordTate.Proofs.Section3
import MixedMumfordTate.Proofs.Section4

@[expose] public section

namespace MixedMumfordTate

/-- Proposition 1.2 (`prop:rational`): After a single finite extension `F / K`, all `Γ_p`
preserve `Λ_p` and have Zariski closure `G_{ℚ_p}`, and both properties persist over every
further finite extension `F' ≥ F`. -/
theorem proposition_1_2_rational (T : FieldExtensionTower) (h : Prop12CitedInputs T) :
    ∃ F : T.Ext, ∀ F' : T.Ext, F ≤ F' →
      ∀ p : Nat.Primes, h.PreservesLattice F' p ∧ h.ZariskiClosureEqG F' p :=
  proposition_1_2_rational_proof T h

/-- Lemma 2.2 (`lem:affine-transport`): The two simultaneous subgroup comparisons hold on
smooth affine `m`-fold cohomology `Y = H^m(B, ℚ)` with column marker of weight `w = 2m` and
row target of flag index `h ≥ 2m`, giving a joint selection of embeddings and flag states
with exact equality of both subgroup normalized sizes, column and row arrows, proved
enlarged upper endpoint limit `B_+ + 1 / ν`, and coldness under `limsup < 1`. -/
theorem lemma_2_2_affine_transport (Y : AffineCohomologySetup) (seed : PureSeedModel Y)
    (seq : TwoPrimeSequence Y)
    (hBminus : seed.B_threshold ≤ seq.B_minus) (hBplus : seed.B_threshold ≤ seq.B_plus) :
    AffineTransportConclusion Y seed seq :=
  lemma_2_2_affine_transport_proof Y seed seq hBminus hBplus

/-- Lemma 2.3 (`lem:affine-kernel`): For smooth affine `Y = H^m(B, ℚ)` and integral row `λ`
whose dyadic translates span `P ⊗ ℚ_2` over every finite extension, for all sufficiently large
primes `ℓ`, every `ρ_ℓ`-stable subspace `Δ ⊆ (ZMod ℓ)^n` killed by `λ mod ℓ` lies in the
reduction of `Λ ∩ P^⊥`. -/
theorem lemma_2_3_affine_kernel (Y : AffineCohomologySetup) (h : OneRowKernelInputs Y) :
    ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
      ∀ Δ : Submodule (ZMod ℓ) (Fin Y.n → ZMod ℓ),
        (∀ γ : h.Gal, ∀ v ∈ Δ, h.rhoMod ℓ γ v ∈ Δ) →
        (∀ v ∈ Δ, ∑ i : Fin Y.n, (h.row i : ZMod ℓ) * v i = 0) →
        ∀ v ∈ Δ, ∃ u ∈ h.P_perp_Z, ∀ i : Fin Y.n, (u i : ZMod ℓ) = v i :=
  lemma_2_3_affine_kernel_proof Y h

/-- Künneth `(m, j) = (6q, 4q)` degree/twist equalization used in Proposition 2.1:
for any finite list `(m_i, j_i)`, there exists `q : ℕ` so that `a_i = 2(4q - j_i) - (6q - m_i) ≥ 0`
and `b_i = (6q - m_i) - (4q - j_i) ≥ 0`, with `m_i + a_i + 2 b_i = 6q` and `j_i + a_i + b_i = 4q`. -/
theorem kunneth_residual_equalization {k : ℕ} (m : Fin k → ℕ) (j : Fin k → ℤ) :
    ∃ q : ℕ, ∀ i : Fin k,
      let a : ℤ := 2 * (4 * (q : ℤ) - j i) - (6 * (q : ℤ) - (m i : ℤ))
      let b : ℤ := (6 * (q : ℤ) - (m i : ℤ)) - (4 * (q : ℤ) - j i)
      0 ≤ a ∧ 0 ≤ b ∧ (m i : ℤ) + a + 2 * b = 6 * (q : ℤ) ∧ j i + a + b = 4 * (q : ℤ) :=
  kunneth_residual_equalization_proof m j

/-- Lattice intersection commutes with reduction modulo all sufficiently large primes
(specifically outside primes dividing `|tors(ℤ^m / (A + C))|`), used in Proposition 2.1. -/
theorem lattice_inter_mod_prime {m : ℕ} (A C : Submodule ℤ (Fin m → ℤ)) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ ℓ : ℕ, Nat.Coprime ℓ T₀ →
      ∀ x ∈ A, ∀ y ∈ C, (∀ i : Fin m, (x i : ZMod ℓ) = (y i : ZMod ℓ)) →
        ∃ z ∈ A ⊓ C, ∀ i : Fin m, (x i : ZMod ℓ) = (z i : ZMod ℓ) :=
  lattice_inter_mod_prime_proof A C

/-- Proposition 2.1 (`prop:residual`): Over a fixed `F / K` as in Proposition 1.2 (independent of `D`),
for each fixed degree `D` and all sufficiently large primes `ℓ`, the equations in `P_D(𝔽_ℓ)` of the
reduced image over `F` are precisely the reductions of integral equations in `I_D(G)`. -/
theorem proposition_2_1_residual {n D : ℕ}
    (Gpts : Set (Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ))
    (redImage : ∀ ℓ : ℕ, Set (Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (h : ResidualDegreeInputs n D Gpts redImage) :
    ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
      ∀ f : PolyDegLe (ZMod ℓ) n D,
        f ∈ residualEqSubmodule ℓ n D (redImage ℓ) ↔
          ∃ fZ ∈ integralEqSubmodule n D Gpts, reducePolyDegLe ℓ n D fZ = f :=
  proposition_2_1_residual_proof Gpts redImage h

/-- Lemma 3.1 (`lem:graded`): Over any `F` as in Proposition 1.2, the local graded indices
`[R(ℤ_p) : π(Γ_p)]` are positive and uniformly bounded across all primes `p`. -/
theorem lemma_3_1_graded (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (hG : GradedImageCitedInputs M F hF) :
    ∃ B : ℕ, ∀ p : Nat.Primes, HasPositiveBoundedIndex (M.πΓ_loc_in_RZ F hF p) B :=
  lemma_3_1_graded_proof M F hF hG

/-- Coset-permutation factorial power lemma used in Lemma 3.2:
if `K ≤ H` has positive finite index at most `B`, then `x ^ (B!) ∈ K` for every `x ∈ H`. -/
theorem coset_factorial_power_mem {H : Type*} [Group H] (K : Subgroup H) {B : ℕ}
    (hK : HasPositiveBoundedIndex K B) (x : H) :
    x ^ (Nat.factorial B) ∈ K :=
  coset_factorial_power_mem_proof K hK x

/-- Weight-filtered conjugation differential invertibility used in Lemma 3.2:
for any commutative ring `R`, any lift `z` satisfying `HasGradedWeightAction wt a z` with
inverse `zInv`, and any `z`-conjugation-stable submodule `U` of strictly weight-lowering
matrices, if `(a⁻¹)^d - 1` is a unit in `R` for every positive weight difference `d` of `wt`,
then `X ↦ z X zInv - X` is bijective on `U` (irrespective of the choice of lift `z`). -/
theorem weight_ad_minus_one_bijective {n : ℕ} {R : Type*} [CommRing R]
    (wt : Fin n → ℤ) (a : Rˣ) (z zInv : Matrix (Fin n) (Fin n) R)
    (hz : HasGradedWeightAction wt a z) (hzInv1 : z * zInv = 1) (hzInv2 : zInv * z = 1)
    (U : Submodule R (Matrix (Fin n) (Fin n) R))
    (hU_lower : ∀ X ∈ U, IsStrictlyWeightLowering wt X)
    (hU_conj : ∀ X ∈ U, z * X * zInv ∈ U)
    (hUnit : ∀ d : ℕ, IsPositiveWeightDiff wt d → IsUnit (((a⁻¹ ^ d : Rˣ) : R) - 1)) :
    Function.Bijective
      (fun X : U =>
        (⟨adMinusOne z zInv X.1, U.sub_mem (hU_conj X.1 X.2) X.2⟩ : U)) :=
  weight_ad_minus_one_bijective_proof wt a z zInv hz hzInv1 hzInv2 U hU_lower hU_conj hUnit

/-- Commutator truncated logarithm degree bound, evaluation, and dual-number differential
used in Lemma 3.2:
1. Every matrix entry of `clearedTruncLogMatrix (commutatorMinusOnePoly z zInv)` has total
   degree at most `2 * (n - 1)` in `(X, Z)`.
2. For any linear functional `α : Matrix (Fin n) (Fin n) R →ₗ[R] R`, the explicit polynomial
   `commutatorTestPoly z zInv α` has total degree at most `2 * (n - 1)`, evaluates at `(g, gInv)`
   to `α (clearedTruncLogMatrix (z * g * zInv * gInv - 1))`, and when `2 ≤ n` and `z * zInv = 1`
   its dual-number derivative at `(1, 1)` along `(X, -X)` equals `((n - 1)! : R) * α (adMinusOne z zInv X)`. -/
theorem commutator_log_totalDegree_le {n : ℕ} {R : Type*} [CommRing R]
    (z zInv : Matrix (Fin n) (Fin n) R) :
    (∀ i j : Fin n,
      (clearedTruncLogMatrix (commutatorMinusOnePoly z zInv) i j).totalDegree ≤ 2 * (n - 1)) ∧
    (∀ α : Matrix (Fin n) (Fin n) R →ₗ[R] R,
      (commutatorTestPoly z zInv α).totalDegree ≤ 2 * (n - 1) ∧
      (∀ g gInv : Matrix (Fin n) (Fin n) R,
        evalMatrixPair g gInv (commutatorTestPoly z zInv α) =
          α (clearedTruncLogMatrix (z * g * zInv * gInv - 1))) ∧
      (2 ≤ n → z * zInv = 1 → ∀ X : Matrix (Fin n) (Fin n) R,
        evalDualTangent X (commutatorTestPoly z zInv α) =
          ((Nat.factorial (n - 1) : ℕ) : R) * α (adMinusOne z zInv X))) :=
  commutator_log_totalDegree_le_full z zInv

/-- Lemma 3.2 (`lem:logs`): For `N_p = Γ_p ∩ U(ℚ_p)` (actual kernel before reduction),
the logarithms of `N_p` span `u_{ℚ_p}` at every prime `p`, and their reductions span
`u_Z ⊗ 𝔽_p` for all sufficiently large primes `p`. -/
theorem lemma_3_2_logs (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (hCited : Theorem11CitedInputs M) :
    (∀ p : Nat.Primes,
      Submodule.span (M.K_loc p) (M.log_Q p '' (M.N_loc F hF p : Set (M.U_Q p))) = ⊤) ∧
    (∃ N₀ : ℕ, ∀ p : Nat.Primes, N₀ ≤ p.1 →
      Submodule.span (ZMod p.1) (M.log_F p '' (M.N_loc_in_UZ F hF p : Set (M.U_Z p))) = ⊤) :=
  lemma_3_2_logs_proof M F hF hCited (fun D => proposition_2_1_residual _ _ (hCited.residual F hF D))

/-- Lower central series residual surjectivity used in Lemma 3.3:
if `S ⊆ L` spans `L` over `ZMod ℓ` and `exp(S) ⊆ K`, then `K = ⊤` in the nilpotent group `H`. -/
theorem nilpotent_lcs_surjective {ℓ : ℕ} {L : Type*} [AddCommGroup L] [Module (ZMod ℓ) L]
    {H : Type*} [Group H] (M : NilpotentExpModPrime ℓ L H)
    (K : Subgroup H) (S : Set L)
    (hSpan : Submodule.span (ZMod ℓ) S = ⊤)
    (hSub : ∀ x ∈ S, M.exp x ∈ K) :
    K = ⊤ :=
  nilpotent_lcs_surjective_proof M K S hSpan hSub

/-- Congruence-level lifting used in Lemma 3.3:
if `K ≤ U_Z` is closed and the reduced logarithms `exp⁻¹(red K)` span `L` over `ZMod ℓ`,
then `K = ⊤` in `U_Z`. -/
theorem unipotent_congruence_lift {ℓ : ℕ} {U_Z : Type*} [Group U_Z] [TopologicalSpace U_Z]
    [IsTopologicalGroup U_Z] {L : Type*} [AddCommGroup L] [Module (ZMod ℓ) L]
    (F : UnipotentCongruenceFiltration ℓ U_Z L)
    (K : Subgroup U_Z) (hClosed : IsClosed (K : Set U_Z))
    (hSpan : Submodule.span (ZMod ℓ) ((fun u => F.modPrime.exp.symm (F.red u)) '' (K : Set U_Z)) = ⊤) :
    K = ⊤ :=
  unipotent_congruence_lift_proof F K hClosed hSpan

/-- Lemma 3.3 (`lem:lift`): The local unipotent kernel `N_p = Γ_p ∩ U(ℚ_p)` is open in
`U(ℚ_p)` at every prime `p`, and equals `U(ℤ_p)` at all sufficiently large primes `p`. -/
theorem lemma_3_3_lift (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (hCited : Theorem11CitedInputs M) :
    (∀ p : Nat.Primes, IsOpen (M.N_loc F hF p : Set (M.U_Q p))) ∧
    (∃ N₀ : ℕ, ∀ p : Nat.Primes, N₀ ≤ p.1 → M.N_loc_in_UZ F hF p = ⊤) :=
  lemma_3_3_lift_proof M F hF hCited (fun D => proposition_2_1_residual _ _ (hCited.residual F hF D))

/-- Exact positive finite index product bound for a homomorphism `π : G →* R` (Theorem 1.1(1)):
if `[R : π(Γ)] ≤ B_R` (positive) and `[ker π : Γ ∩ ker π] ≤ B_U` (positive), then
`0 < [G : Γ] ≤ B_R * B_U`. -/
theorem subgroup_index_product_bound {G R : Type*} [Group G] [Group R]
    (π : G →* R) (Γ : Subgroup G) {B_R B_U : ℕ}
    (hR : HasPositiveBoundedIndex (Γ.map π) B_R)
    (hU : HasPositiveBoundedIndex (Γ.comap π.ker.subtype) B_U) :
    HasPositiveBoundedIndex Γ (B_R * B_U) :=
  subgroup_index_product_bound_proof π Γ hR hU

/-- Künneth single-scheme arithmetic lemma used in Theorem 1.1(3) for Gajda–Petersen independence:
given finitely many pairs `(d_i, b_i)`, there exist a single twist `b` and single degree `q > 0`
such that `c_i = b - b_i ≥ 0` and `d_i + c_i ≤ q ≤ d_i + 2 c_i` for every `i`. -/
theorem kunneth_gp_single_scheme {k : ℕ} (d b_init : Fin k → ℤ) :
    ∃ b q : ℤ, 0 < q ∧ ∀ i : Fin k,
      0 ≤ b - b_init i ∧
      d i + (b - b_init i) ≤ q ∧
      q ≤ d i + 2 * (b - b_init i) :=
  kunneth_gp_single_scheme_proof d b_init

/-- Topological group relative-openness and Levi-equivalence lemma used in Theorem 1.1(3):
for a continuous homomorphism `π : G_A →* R_A` into a Hausdorff group `R_A` and a compact
subgroup `Γ ≤ G_A`, if `Γ ∩ ker π` is open in `ker π` then `Γ` is open in `π⁻¹(π Γ)`,
and if `π` is an open map then `Γ` is open in `G_A` iff `π Γ` is open in `R_A`. -/
theorem topological_group_relative_and_full_openness
    {G_A R_A : Type*} [Group G_A] [TopologicalSpace G_A] [IsTopologicalGroup G_A]
    [Group R_A] [TopologicalSpace R_A] [IsTopologicalGroup R_A] [T2Space R_A]
    (π : G_A →* R_A) (hπ_cont : Continuous π) (hπ_open : IsOpenMap π)
    (Γ : Subgroup G_A) (hΓ_comp : IsCompact (Γ : Set G_A))
    (hKer_open : IsOpen ((Γ.comap π.ker.subtype : Subgroup π.ker) : Set π.ker)) :
    IsOpen ((Γ.comap ((Γ.map π).comap π).subtype : Subgroup ((Γ.map π).comap π)) :
      Set ((Γ.map π).comap π)) ∧
    (IsOpen (Γ : Set G_A) ↔ IsOpen ((Γ.map π : Subgroup R_A) : Set R_A)) :=
  topological_group_relative_and_full_openness_proof π hπ_cont hπ_open Γ hΓ_comp hKer_open

/-- Theorem 1.1 (`thm:main`, joint statement with persistence):
There is ONE single finite extension `F / K` such that all three conclusions (1), (2), (3) of
Theorem 1.1 hold at `F` AND persist after every further finite extension `F' ≥ F`. -/
theorem theorem_1_1_joint (M : MixedMotiveData) (hCited : Theorem11CitedInputs M) :
    ∃ (F : M.tower.Ext),
      ∀ (F' : M.tower.Ext), F ≤ F' →
        ∃ hF' : (∀ p : Nat.Primes,
          M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p),
          Theorem11AtField M F' hF' :=
  theorem_1_1_joint_proof M hCited (proposition_1_2_rational M.tower M.prop12Inputs)
    (fun F hF D => proposition_2_1_residual _ _ (hCited.residual F hF D))

/-- Theorem 1.1(1) (`thm:main` part 1): Over one finite extension `F / K` (and every further
finite extension `F' ≥ F`), `Γ ⊆ ∏_p G(ℤ_p)` and the local indices `[G(ℤ_p) : Γ_p]` are
positive and uniformly bounded across all primes `p`. -/
theorem theorem_1_1_part1 (M : MixedMotiveData) (hCited : Theorem11CitedInputs M) :
    ∃ (F : M.tower.Ext),
      ∀ (F' : M.tower.Ext), F ≤ F' →
        ∃ hF' : (∀ p : Nat.Primes,
          M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p),
          (∀ x ∈ M.Γ F' hF', ∀ p : Nat.Primes, x p ∈ M.G_Z p) ∧
          (∃ B : ℕ, ∀ p : Nat.Primes, HasPositiveBoundedIndex (M.Γ_loc_in_GZ F' hF' p) B) :=
  theorem_1_1_part1_proof M hCited (proposition_1_2_rational M.tower M.prop12Inputs)
    (fun F hF D => proposition_2_1_residual _ _ (hCited.residual F hF D))

/-- Theorem 1.1(2) (`thm:main` part 2): Over one finite extension `F / K` independent of `D`
(and every further finite extension `F' ≥ F`), for each fixed `D` and all sufficiently large
primes `p`, residual equations in `P_D(𝔽_p)` in `(X, Z)` equal `I_D(G) mod p`. -/
theorem theorem_1_1_part2 (M : MixedMotiveData) (hCited : Theorem11CitedInputs M) :
    ∃ (F : M.tower.Ext),
      ∀ (F' : M.tower.Ext), F ≤ F' →
        ∃ hF' : (∀ p : Nat.Primes,
          M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p),
          ∀ D : ℕ, ∃ N₀ : ℕ, ∀ p : Nat.Primes, N₀ ≤ p.1 →
            ∀ f : PolyDegLe (ZMod p.1) M.n D,
              f ∈ residualEqSubmodule p.1 M.n D (M.redImage F' hF' p) ↔
                ∃ fZ ∈ integralEqSubmodule M.n D M.G_rat_pts,
                  reducePolyDegLe p.1 M.n D fZ = f :=
  theorem_1_1_part2_proof M hCited (proposition_1_2_rational M.tower M.prop12Inputs)
    (fun F hF D => proposition_2_1_residual _ _ (hCited.residual F hF D))

/-- Theorem 1.1(3) (`thm:main` part 3): Over one finite extension `F / K` (and every further
finite extension `F' ≥ F`), `Γ ∩ U(𝔸_f)` is open in `U(𝔸_f)` and contains `∏_{p ∉ S} U(ℤ_p)`
embedded with `1` at a finite set `S`; `Γ` is open in `π⁻¹(π Γ)`; and `Γ` is open in `G(𝔸_f)`
if and only if `π Γ` is open in `R(𝔸_f)`. -/
theorem theorem_1_1_part3 (M : MixedMotiveData) (hCited : Theorem11CitedInputs M) :
    ∃ (F : M.tower.Ext),
      ∀ (F' : M.tower.Ext), F ≤ F' →
        ∃ hF' : (∀ p : Nat.Primes,
          M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p),
          IsOpen (M.Γ_inter_U_Af F' hF' : Set M.U_Af) ∧
          (∃ S : Finset Nat.Primes, ContainsIntegralTail (M.Γ_inter_U_Af F' hF') S) ∧
          IsOpen (((M.Γ F' hF').comap ((M.Γ F' hF').map M.π_Af |>.comap M.π_Af).subtype :
            Subgroup (((M.Γ F' hF').map M.π_Af).comap M.π_Af)) :
            Set (((M.Γ F' hF').map M.π_Af).comap M.π_Af)) ∧
          (IsOpen (M.Γ F' hF' : Set M.G_Af) ↔
            IsOpen (((M.Γ F' hF').map M.π_Af : Subgroup M.R_Af) : Set M.R_Af)) :=
  theorem_1_1_part3_proof M hCited (proposition_1_2_rational M.tower M.prop12Inputs)
    (fun F hF D => proposition_2_1_residual _ _ (hCited.residual F hF D))

/-- Section 1 squared-cyclotomic caveat (`ℚ(2)`):
1. The product of local unit squares `∏_p (ℤ_p^×)^2` has exact local index `4` at `p = 2` and
   exact local index `2` at every odd prime `p` (uniformly bounded by `4`);
2. Every subgroup `H ≤ cyclotomicSquareAdelic` has empty interior and is not open in `CyclotomicAdeles`;
3. Open-map transfer to `𝔸_f^×`: for ANY topological group `G_A` with an open homomorphism
   `red : G_A →* CyclotomicAdeles` (such as reduction of `𝔸_f^×` modulo principal units),
   every subgroup `H ≤ G_A` with `H.map red ≤ cyclotomicSquareAdelic` (covering the actual `ℚ(2)`
   Galois image over any base field or further finite extension) has empty interior and is not open in `G_A`. -/
theorem section_1_squared_cyclotomic_not_open :
    (∀ p : Nat.Primes,
      (p.1 = 2 → (cyclotomicSquareLocal p).index = 4) ∧
      (p.1 ≠ 2 → (cyclotomicSquareLocal p).index = 2) ∧
      HasPositiveBoundedIndex (cyclotomicSquareLocal p) 4) ∧
    (∀ H : Subgroup CyclotomicAdeles, H ≤ cyclotomicSquareAdelic →
      interior (H : Set CyclotomicAdeles) = ∅ ∧ ¬ IsOpen (H : Set CyclotomicAdeles)) ∧
    (∀ {G_A : Type} [Group G_A] [TopologicalSpace G_A]
      (red : G_A →* CyclotomicAdeles), IsOpenMap red →
      ∀ H : Subgroup G_A, H.map red ≤ cyclotomicSquareAdelic →
        interior (H : Set G_A) = ∅ ∧ ¬ IsOpen (H : Set G_A)) :=
  section_1_squared_cyclotomic_not_open_full

/-- Two-weight smallest support criterion used in Theorem 4.1(a):
the translation map `τ(u) = ι⁻¹(u • e - e)` is independent of the lift `e`, is a group
homomorphism `U →+ H`, satisfies `τ(g u g⁻¹) = g • τ(u)`, and its image `W` is the unique
smallest rational support of `ext`. -/
theorem two_weight_smallest_support {r : ℕ} (ext : TwoWeightExtension r)
    (e : ext.E) (he : ext.q e = 1) :
    (∀ (e' : ext.E) (he' : ext.q e' = 1) (u : ext.U),
      ext.translationMap e' he' u = ext.translationMap e he u) ∧
    (∀ (u₁ u₂ : ext.U),
      ext.translationMap e he (u₁ * u₂) =
        ext.translationMap e he u₁ + ext.translationMap e he u₂) ∧
    (∀ (g : ext.G) (u : ext.U),
      ext.translationMap e he ⟨g * u.1 * g⁻¹, Subgroup.Normal.conj_mem ext.instNormalU u.1 u.2 g⟩ =
        ext.act_H g (ext.translationMap e he u)) ∧
    ext.IsSupport (ext.supportSubspace e he) ∧
    (∀ B : Submodule ℚ (Fin r → ℚ), ext.IsSupport B → ext.supportSubspace e he ≤ B) :=
  two_weight_smallest_support_proof ext e he

/-- Theorem 4.1(a) (`thm:cycles`, support and adelic image):
There is a smallest rational Hodge support `W ⊆ H` of the joint cycle extension `ξ`;
for `T_W = T ∩ W`, there exists `m ≥ 1` such that `m • (T_W ⊗ ℤ̂) ⊆ c(G_L) ⊆ T_W ⊗ ℤ̂`
over the exact field `L` cut out by `T ⊗ ℤ̂` (`G_L = ker ρ_T`), and in particular `c(G_L)`
is open in `W(𝔸_f)`. -/
theorem theorem_4_1_a_support_and_image {r : ℕ} (A : AbelJacobiSetup r)
    (hCited : Theorem11CitedInputs A.motive) :
    ∃ W : Submodule ℚ (Fin r → ℚ),
      A.ext.IsSupport W ∧
      (∀ B : Submodule ℚ (Fin r → ℚ), A.ext.IsSupport B → W ≤ B) ∧
      (∃ m : ℕ, 0 < m ∧
        (∀ w ∈ A.T_W_hat W, m • w ∈ A.ajImage) ∧
        A.ajImage ≤ A.T_W_hat W ∧
        IsOpen (A.embed_W_Af W '' {w : A.T_W_hat W | (w : A.T_hat) ∈ A.ajImage})) :=
  theorem_4_1_a_support_and_image_proof A (theorem_1_1_joint A.motive hCited)

/-- PID / Smith normal form kernel reduction lemma used in Theorem 4.1(b):
for any `ℤ`-linear map `P : (Fin s → ℤ) →ₗ[ℤ] (Fin t → ℤ)`, there exists `b_P ≥ 1`
such that for EVERY `n ≥ 1` (prime or composite) with `Nat.Coprime n b_P`,
`ker(P mod n) = (ker P) mod n`. -/
theorem pid_kernel_mod_coprime {s t : ℕ} (P : (Fin s → ℤ) →ₗ[ℤ] (Fin t → ℤ)) :
    ∃ b_P : ℕ, 0 < b_P ∧ ∀ (n : ℕ), 1 ≤ n → Nat.Coprime n b_P →
      ∀ a : Fin s → ZMod n,
        (∀ j : Fin t, ∑ i : Fin s, a i * (P (Pi.single i 1) j : ZMod n) = 0) ↔
          ∃ aZ ∈ LinearMap.ker P, ∀ i : Fin s, (aZ i : ZMod n) = a i :=
  pid_kernel_mod_coprime_proof P

/-- Theorem 4.1(b) (`thm:cycles`, common-target relations and independence):
In the common-target case `(X_i, r_i) = (X, r)` with common torsion-free lattice `T_0`,
there exists `b ≥ 1` such that for EVERY integer `n ≥ 1` coprime to `b` (including composite `n`),
the kernel of `(ZMod n)^s → H^1(G_L, T_0 / n T_0)` equals the reduction of `D` (`torsionRelationSet`)
modulo `n`; in particular, independence modulo torsion over `ℤ` (`D = {0}`) implies independence
over `ZMod n` for all such `n`. -/
theorem theorem_4_1_b_relations_and_independence {s d₀ : ℕ} (C : CommonTargetSetup s d₀)
    (hCited : Theorem11CitedInputs C.base.motive) :
    ∃ b : ℕ, 0 < b ∧ ∀ (n : ℕ) (hn : 1 ≤ n), Nat.Coprime n b →
      (∀ a : Fin s → ZMod n,
        (∀ σ : C.base.G_L, C.commonTargetCohomologyEval n hn a σ = 1) ↔
          ∃ aZ ∈ C.torsionRelationSet, ∀ i : Fin s, (aZ i : ZMod n) = a i) ∧
      (C.torsionRelationSet = {0} → ∀ a : Fin s → ZMod n,
        (∀ σ : C.base.G_L, C.commonTargetCohomologyEval n hn a σ = 1) → a = 0) :=
  theorem_4_1_b_relations_and_independence_proof C (theorem_1_1_joint C.base.motive hCited)

end MixedMumfordTate
