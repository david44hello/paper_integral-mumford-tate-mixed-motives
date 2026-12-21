-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Defs.Basic
public import MixedMumfordTate.Defs.WeightAlgebra

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

namespace MixedMumfordTate

/-! ### 1. Weight-filtered conjugation differential invertibility (`weight_ad_minus_one_bijective`) -/

/-- Matrix product of weight-lowering matrices adds the weight-lowering bounds. -/
lemma isWeightLoweringAtLeast_mul {n : ℕ} {R : Type*} [CommRing R] (wt : Fin n → ℤ)
    {d₁ d₂ : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsWeightLoweringAtLeast wt d₁ A) (hB : IsWeightLoweringAtLeast wt d₂ B) :
    IsWeightLoweringAtLeast wt (d₁ + d₂) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : wt k - wt i < (d₁ : ℤ)
  · rw [hA i k h1, zero_mul]
  · have h2 : wt j - wt k < (d₂ : ℤ) := by omega
    rw [hB k j h2, mul_zero]

/-- Product of a weight-preserving matrix with a weight-lowering matrix of degree `d` lowers
weights by at least `d`. -/
lemma isWeightLoweringAtLeast_mul_left_pres {n : ℕ} {R : Type*} [CommRing R] (wt : Fin n → ℤ)
    {d : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsWeightPreserving wt A) (hB : IsWeightLoweringAtLeast wt d B) :
    IsWeightLoweringAtLeast wt d (A * B) := by
  have hA0 : IsWeightLoweringAtLeast wt 0 A := fun i j hij => hA i j (by omega)
  simpa using isWeightLoweringAtLeast_mul wt hA0 hB

lemma isWeightLoweringAtLeast_mul_right_pres {n : ℕ} {R : Type*} [CommRing R] (wt : Fin n → ℤ)
    {d : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsWeightLoweringAtLeast wt d A) (hB : IsWeightPreserving wt B) :
    IsWeightLoweringAtLeast wt d (A * B) := by
  have hB0 : IsWeightLoweringAtLeast wt 0 B := fun i j hij => hB i j (by omega)
  simpa using isWeightLoweringAtLeast_mul wt hA hB0

lemma isWeightPreserving_mul {n : ℕ} {R : Type*} [CommRing R] (wt : Fin n → ℤ)
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsWeightPreserving wt A) (hB : IsWeightPreserving wt B) :
    IsWeightPreserving wt (A * B) := by
  intro i j hij
  have h0 : IsWeightLoweringAtLeast wt 0 (A * B) :=
    isWeightLoweringAtLeast_mul_left_pres wt hA (fun a b hab => hB a b (by omega))
  exact h0 i j (by omega)

lemma isWeightPreserving_weightDiag {n : ℕ} {R : Type*} [CommRing R]
    (wt : Fin n → ℤ) (a : Rˣ) :
    IsWeightPreserving wt (weightDiag wt a) := by
  intro i j hij
  unfold weightDiag
  have hne : i ≠ j := fun h => by subst h; omega
  exact Matrix.diagonal_apply_ne _ hne

lemma weightDiag_mul_inv {n : ℕ} {R : Type*} [CommRing R] (wt : Fin n → ℤ) (a : Rˣ) :
    weightDiag wt a * weightDiag wt a⁻¹ = 1 := by
  unfold weightDiag
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp [← Units.val_mul]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

lemma weightDiag_inv_mul {n : ℕ} {R : Type*} [CommRing R] (wt : Fin n → ℤ) (a : Rˣ) :
    weightDiag wt a⁻¹ * weightDiag wt a = 1 := by
  simpa [inv_inv] using weightDiag_mul_inv wt a⁻¹

lemma isWeightLoweringAtLeast_pow {n : ℕ} {R : Type*} [CommRing R] (wt : Fin n → ℤ)
    {N : Matrix (Fin n) (Fin n) R} (hN : IsStrictlyWeightLowering wt N) :
    ∀ k : ℕ, IsWeightLoweringAtLeast wt k (N ^ k)
  | 0 => by
    intro i j hij
    have hne : i ≠ j := fun h => by subst h; omega
    simp [Matrix.one_apply_ne hne]
  | k + 1 => by
    rw [pow_succ]
    exact isWeightLoweringAtLeast_mul wt (isWeightLoweringAtLeast_pow wt hN k) hN

lemma isWeightLoweringAtLeast_zero_of_large {n : ℕ} {R : Type*} [CommRing R] (wt : Fin n → ℤ) :
    ∃ M : ℕ, ∀ A : Matrix (Fin n) (Fin n) R, IsWeightLoweringAtLeast wt M A → A = 0 := by
  let M : ℕ := (Finset.univ : Finset (Fin n × Fin n)).sup
    (fun p => (wt p.2 - wt p.1).toNat) + 1
  refine ⟨M, fun A hA => ?_⟩
  ext i j
  apply hA i j
  have hle : (wt j - wt i).toNat ≤ M - 1 := by
    change (wt j - wt i).toNat ≤
      (Finset.univ : Finset (Fin n × Fin n)).sup (fun p => (wt p.2 - wt p.1).toNat)
    exact Finset.le_sup (f := fun p : Fin n × Fin n => (wt p.2 - wt p.1).toNat)
      (Finset.mem_univ (i, j))
  omega

/-- Any inverse `zInv` of a matrix `z` with `HasGradedWeightAction wt a z` satisfies
`HasGradedWeightAction wt a⁻¹ zInv`. -/
lemma hasGradedWeightAction_inv {n : ℕ} {R : Type*} [CommRing R]
    (wt : Fin n → ℤ) (a : Rˣ) (z zInv : Matrix (Fin n) (Fin n) R)
    (hz : HasGradedWeightAction wt a z) (_hzInv1 : z * zInv = 1) (hzInv2 : zInv * z = 1) :
    HasGradedWeightAction wt a⁻¹ zInv := by
  let D := weightDiag wt a
  let Dinv := weightDiag wt a⁻¹
  let N := Dinv * (z - D)
  have hN : IsStrictlyWeightLowering wt N :=
    isWeightLoweringAtLeast_mul_left_pres wt (isWeightPreserving_weightDiag wt a⁻¹) hz.2
  rcases isWeightLoweringAtLeast_zero_of_large (R := R) wt with ⟨M, hM⟩
  have hNM : N ^ M = 0 := hM (N ^ M) (isWeightLoweringAtLeast_pow wt hN M)
  let S : Matrix (Fin n) (Fin n) R := ∑ k ∈ Finset.range M, (-N) ^ k
  have h1N : (1 + N) * S = 1 := by
    have hmul : (1 - (-N)) * S = 1 - (-N) ^ M := by
      have hcomm : (1 - (-N)) * S = S * (1 - (-N)) := by
        simp only [S, sub_mul, mul_sub, one_mul, mul_one, Finset.mul_sum, Finset.sum_mul,
          Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← pow_succ', ← pow_succ]
      rw [hcomm]
      exact geom_sum_mul_neg (-N) M
    have hnegM : (-N) ^ M = 0 := by rw [neg_pow, hNM, mul_zero]
    rw [sub_neg_eq_add, hnegM, sub_zero] at hmul
    exact hmul
  have hz_eq : z = D * (1 + N) := by
    simp only [N, D, Dinv, mul_add, mul_one, ← Matrix.mul_assoc, weightDiag_mul_inv, one_mul]
    abel
  have hzInv_eq : zInv = S * Dinv := by
    have h1 : z * (S * Dinv) = 1 := by
      rw [hz_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + N), h1N, one_mul, weightDiag_mul_inv]
    calc zInv = zInv * 1 := (Matrix.mul_one zInv).symm
      _ = zInv * (z * (S * Dinv)) := by rw [h1]
      _ = (zInv * z) * (S * Dinv) := by rw [Matrix.mul_assoc]
      _ = S * Dinv := by rw [hzInv2, Matrix.one_mul]
  have hS_sub : IsStrictlyWeightLowering wt (S - 1) := by
    cases M with
    | zero =>
      have h10 : (1 : Matrix (Fin n) (Fin n) R) = 0 := by simpa using hNM
      have hS0 : S - 1 = 0 := by simp [S, h10]
      intro i j _
      rw [hS0]
      rfl
    | succ M' =>
      have hS_eq : S - 1 = ∑ k ∈ Finset.range M', (-N) ^ (k + 1) := by
        simp only [S, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
      rw [hS_eq]
      intro i j hij
      rw [Matrix.sum_apply]
      apply Finset.sum_eq_zero
      intro k _
      have hk : IsWeightLoweringAtLeast wt (k + 1) ((-N) ^ (k + 1)) := by
        have hneg : (-N) ^ (k + 1) = ((-1 : R) ^ (k + 1)) • (N ^ (k + 1)) := by
          rw [← neg_one_smul R N, smul_pow]
        rw [hneg]
        intro a b hab
        simp [isWeightLoweringAtLeast_pow wt hN (k + 1) a b hab]
      exact hk i j (by omega)
  have hdiff : IsStrictlyWeightLowering wt (zInv - Dinv) := by
    have heq : zInv - Dinv = (S - 1) * Dinv := by rw [hzInv_eq, sub_mul, one_mul]
    rw [heq]
    exact isWeightLoweringAtLeast_mul_right_pres wt hS_sub (isWeightPreserving_weightDiag wt a⁻¹)
  refine ⟨?_, hdiff⟩
  intro i j hij
  have h1 : zInv i j - weightDiag wt a⁻¹ i j = 0 := hdiff i j (by omega)
  have h2 : weightDiag wt a⁻¹ i j = 0 := isWeightPreserving_weightDiag wt a⁻¹ i j hij
  rw [h2, sub_zero] at h1
  exact h1

/-- Action of `adMinusOne z zInv` on the leading weight-lowering diagonal `wt j - wt i = d`:
`(adMinusOne z zInv X - ((a⁻¹)^d - 1) • X)` lowers weights by at least `d + 1` whenever `X`
lowers weights by at least `d`. -/
lemma adMinusOne_sub_eigen_lowering {n : ℕ} {R : Type*} [CommRing R]
    (wt : Fin n → ℤ) (a : Rˣ) (z zInv : Matrix (Fin n) (Fin n) R)
    (hz : HasGradedWeightAction wt a z) (hzInv : HasGradedWeightAction wt a⁻¹ zInv)
    (d : ℕ) {X : Matrix (Fin n) (Fin n) R} (hX : IsWeightLoweringAtLeast wt d X) :
    IsWeightLoweringAtLeast wt (d + 1)
      (adMinusOne z zInv X - (((a⁻¹ ^ d : Rˣ) : R) - 1) • X) := by
  let D := weightDiag wt a
  let Dinv := weightDiag wt a⁻¹
  have hdecomp : adMinusOne z zInv X - (((a⁻¹ ^ d : Rˣ) : R) - 1) • X =
      (D * X * Dinv - ((a⁻¹ ^ d : Rˣ) : R) • X) +
      ((z - D) * X * zInv) + (D * X * (zInv - Dinv)) := by
    unfold adMinusOne
    rw [sub_smul, one_smul]
    have hsplit : z * X * zInv = D * X * Dinv + (z - D) * X * zInv + D * X * (zInv - Dinv) := by
      simp only [sub_mul, mul_sub]
      abel
    rw [hsplit]
    abel
  have hterm2 : IsWeightLoweringAtLeast wt (d + 1) ((z - D) * X * zInv) := by
    have h1 : IsWeightLoweringAtLeast wt (1 + d) ((z - D) * X) :=
      isWeightLoweringAtLeast_mul wt hz.2 hX
    have h2 := isWeightLoweringAtLeast_mul_right_pres wt h1 hzInv.1
    simpa [Nat.add_comm] using h2
  have hterm3 : IsWeightLoweringAtLeast wt (d + 1) (D * X * (zInv - Dinv)) := by
    have h1 : IsWeightLoweringAtLeast wt d (D * X) :=
      isWeightLoweringAtLeast_mul_left_pres wt (isWeightPreserving_weightDiag wt a) hX
    exact isWeightLoweringAtLeast_mul wt h1 hzInv.2
  have hterm1 : IsWeightLoweringAtLeast wt (d + 1) (D * X * Dinv - ((a⁻¹ ^ d : Rˣ) : R) • X) := by
    intro i j hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, D, Dinv, weightDiag]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hlt : wt j - wt i < (d : ℤ)
    · rw [hX i j hlt, mul_zero, zero_mul, mul_zero, sub_zero]
    · have heq : wt j - wt i = (d : ℤ) := by omega
      have hpow : ((a ^ wt i : Rˣ) : R) * ((a⁻¹ ^ wt j : Rˣ) : R) = ((a⁻¹ ^ d : Rˣ) : R) := by
        rw [← Units.val_mul]
        congr 1
        rw [inv_zpow, ← zpow_neg, ← zpow_add, inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1
        omega
      calc ((a ^ wt i : Rˣ) : R) * X i j * ((a⁻¹ ^ wt j : Rˣ) : R) -
            ((a⁻¹ ^ d : Rˣ) : R) * X i j
          = (((a ^ wt i : Rˣ) : R) * ((a⁻¹ ^ wt j : Rˣ) : R) - ((a⁻¹ ^ d : Rˣ) : R)) * X i j := by
            ring
        _ = 0 := by rw [hpow, sub_self, zero_mul]
  intro i j hij
  rw [hdecomp]
  simp only [Matrix.add_apply]
  rw [hterm1 i j hij, hterm2 i j hij, hterm3 i j hij, add_zero, add_zero]

/-- Applying `adMinusOne` preserves `IsWeightLoweringAtLeast wt d`. -/
lemma adMinusOne_preserves_lowering {n : ℕ} {R : Type*} [CommRing R]
    (wt : Fin n → ℤ) (a : Rˣ) (z zInv : Matrix (Fin n) (Fin n) R)
    (hz : HasGradedWeightAction wt a z) (hzInv : HasGradedWeightAction wt a⁻¹ zInv)
    (d : ℕ) {X : Matrix (Fin n) (Fin n) R} (hX : IsWeightLoweringAtLeast wt d X) :
    IsWeightLoweringAtLeast wt d (adMinusOne z zInv X) := by
  intro i j hij
  unfold adMinusOne
  have h1 : IsWeightLoweringAtLeast wt d (z * X * zInv) :=
    isWeightLoweringAtLeast_mul_right_pres wt
      (isWeightLoweringAtLeast_mul_left_pres wt hz.1 hX) hzInv.1
  simp only [Matrix.sub_apply]
  rw [h1 i j hij, hX i j hij, sub_zero]

/-- Weight-filtered conjugation differential invertibility used in Lemma 3.2:
for any commutative ring `R`, any lift `z` satisfying `HasGradedWeightAction wt a z` with
inverse `zInv`, and any `z`-conjugation-stable submodule `U` of strictly weight-lowering
matrices, if `(a⁻¹)^d - 1` is a unit in `R` for every positive weight difference `d` of `wt`,
then `X ↦ z X zInv - X` is bijective on `U` (irrespective of the choice of lift `z`). -/
theorem weight_ad_minus_one_bijective_proof {n : ℕ} {R : Type*} [CommRing R]
    (wt : Fin n → ℤ) (a : Rˣ) (z zInv : Matrix (Fin n) (Fin n) R)
    (hz : HasGradedWeightAction wt a z) (hzInv1 : z * zInv = 1) (hzInv2 : zInv * z = 1)
    (U : Submodule R (Matrix (Fin n) (Fin n) R))
    (hU_lower : ∀ X ∈ U, IsStrictlyWeightLowering wt X)
    (hU_conj : ∀ X ∈ U, z * X * zInv ∈ U)
    (hUnit : ∀ d : ℕ, IsPositiveWeightDiff wt d → IsUnit (((a⁻¹ ^ d : Rˣ) : R) - 1)) :
    Function.Bijective
      (fun X : U =>
        (⟨adMinusOne z zInv X.1, U.sub_mem (hU_conj X.1 X.2) X.2⟩ : U)) := by
  have hzInv : HasGradedWeightAction wt a⁻¹ zInv :=
    hasGradedWeightAction_inv wt a z zInv hz hzInv1 hzInv2
  let T : U →ₗ[R] U :=
    { toFun := fun X => ⟨adMinusOne z zInv X.1, U.sub_mem (hU_conj X.1 X.2) X.2⟩
      map_add' := fun X Y => Subtype.ext (by
        unfold adMinusOne
        simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
        abel)
      map_smul' := fun r X => Subtype.ext (by
        unfold adMinusOne
        simp only [SetLike.val_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]) }
  rcases isWeightLoweringAtLeast_zero_of_large (R := R) wt with ⟨M, hM⟩
  have hbuild : ∀ k : ℕ, ∃ (Q : U →ₗ[R] U) (c : R),
      IsUnit c ∧ (∀ X : U, Q (T X) = T (Q X)) ∧
      (∀ X : U, IsWeightLoweringAtLeast wt (k + 1) (T (Q X) - c • X).1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, -1, isUnit_one.neg, fun X => by simp, fun X => ?_⟩
      simpa [neg_smul, one_smul] using hU_lower X.1 X.2
    | succ k ih =>
      rcases ih with ⟨Q, c, hc, hQcomm, hQlower⟩
      by_cases hd : IsPositiveWeightDiff wt (k + 1)
      · set lam : R := ((a⁻¹ ^ (k + 1) : Rˣ) : R) - 1
        have hlam : IsUnit lam := hUnit (k + 1) hd
        let Q' : U →ₗ[R] U := T.comp Q - lam • Q - c • LinearMap.id
        refine ⟨Q', -(lam * c), (hlam.mul hc).neg, ?_, ?_⟩
        · intro X
          simp only [Q', LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
            LinearMap.id_apply, map_sub, map_smul, hQcomm]
        · intro X
          have hstep := adMinusOne_sub_eigen_lowering wt a z zInv hz hzInv (k + 1) (hQlower X)
          have hTsub : T (Q' X) - (-(lam * c)) • X =
              T (T (Q X) - c • X) - lam • (T (Q X) - c • X) := by
            have hneg : -((-(lam * c)) • X) = lam • c • X := by
              apply Subtype.ext
              ext i j
              simp [mul_assoc]
            rw [sub_eq_add_neg (T (Q' X)), hneg]
            simp only [Q', LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
              LinearMap.id_apply, map_sub, map_smul, smul_sub]
            abel
          have heq : (T (Q' X) - (-(lam * c)) • X).1 =
              adMinusOne z zInv (T (Q X) - c • X).1 - lam • (T (Q X) - c • X).1 := by
            rw [hTsub]
            rfl
          rw [heq]
          exact hstep
      · refine ⟨Q, c, hc, hQcomm, fun X i j hij => ?_⟩
        by_cases hlt : wt j - wt i < ((k + 1 : ℕ) : ℤ)
        · exact hQlower X i j hlt
        · exfalso
          apply hd
          refine ⟨Nat.succ_pos k, i, j, by omega⟩
  rcases hbuild M with ⟨Q, c, hc, hQcomm, hQlower⟩
  rcases hc with ⟨cu, hcu⟩
  have hTQ : ∀ X : U, T (Q X) = c • X := by
    intro X
    have hzero : (T (Q X) - c • X).1 = 0 :=
      hM _ (fun i j hij => hQlower X i j (by omega))
    exact sub_eq_zero.mp (Subtype.ext hzero)
  have hQT : ∀ X : U, Q (T X) = c • X := fun X => by rw [hQcomm, hTQ]
  let S : U → U := fun X => ((cu⁻¹ : Rˣ) : R) • Q X
  refine Function.bijective_iff_has_inverse.mpr ⟨S, ?_, ?_⟩
  · intro X
    change ((cu⁻¹ : Rˣ) : R) • Q (T X) = X
    rw [hQT, ← hcu, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  · intro X
    change T (((cu⁻¹ : Rˣ) : R) • Q X) = X
    rw [map_smul, hTQ, ← hcu, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-! ### 2. Commutator polynomial degree bound & `TrivSqZeroExt` dual-number differential -/

/-- Entrywise total degree bound for a product of two polynomial matrices. -/
lemma totalDegree_matrix_mul_le {n : ℕ} {σ R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ R)} {d₁ d₂ : ℕ}
    (hA : ∀ i j, (A i j).totalDegree ≤ d₁) (hB : ∀ i j, (B i j).totalDegree ≤ d₂) :
    ∀ i j, ((A * B) i j).totalDegree ≤ d₁ + d₂ := by
  intro i j
  rw [Matrix.mul_apply]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le (fun k _ => ?_)
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hA i k) (hB k j))

/-- Every entry of `commutatorMinusOnePoly z zInv` has total degree at most `2`. -/
lemma commutatorMinusOnePoly_totalDegree_le {n : ℕ} {R : Type*} [CommRing R]
    (z zInv : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (commutatorMinusOnePoly z zInv i j).totalDegree ≤ 2 := by
  unfold commutatorMinusOnePoly
  have hC : ∀ (M : Matrix (Fin n) (Fin n) R) (a b : Fin n),
      ((M.map (MvPolynomial.C (σ := MatrixTwoVar n))) a b).totalDegree ≤ 0 := by
    intro M a b
    simp [MvPolynomial.totalDegree_C]
  have hX : ∀ (flag : Bool) (a b : Fin n),
      ((Matrix.of fun i j : Fin n =>
        (MvPolynomial.X (flag, i, j) : MvPolynomial (MatrixTwoVar n) R)) a b).totalDegree ≤ 1 := by
    intro flag a b
    by_cases hnt : Nontrivial R
    · simp [MvPolynomial.totalDegree_X]
    · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
      have h0 : (MvPolynomial.X (flag, a, b) : MvPolynomial (MatrixTwoVar n) R) = 0 :=
        Subsingleton.elim _ _
      simp [h0]
  have h1 := totalDegree_matrix_mul_le (hC z) (hX false)
  have h2 := totalDegree_matrix_mul_le h1 (hC zInv)
  have h3 := totalDegree_matrix_mul_le h2 (hX true)
  have h1deg : ((1 : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixTwoVar n) R)) i j).totalDegree ≤ 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  simp only [Matrix.sub_apply]
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · exact le_trans (h3 i j) (by omega)
  · have hneg : (-(1 : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixTwoVar n) R)) i j).totalDegree ≤
        ((1 : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixTwoVar n) R)) i j).totalDegree := by
      rw [← neg_one_smul R]
      exact MvPolynomial.totalDegree_smul_le (-1 : R) _
    exact le_trans hneg (le_trans h1deg (by omega))

/-- Commutator truncated logarithm degree bound used in Lemma 3.2:
every matrix entry of `clearedTruncLogMatrix (commutatorMinusOnePoly z zInv)` is a polynomial
in `(X, Z)` of total degree at most `2 * (n - 1)`. -/
theorem commutator_log_totalDegree_le_proof {n : ℕ} {R : Type*} [CommRing R]
    (z zInv : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (clearedTruncLogMatrix (commutatorMinusOnePoly z zInv) i j).totalDegree ≤ 2 * (n - 1) := by
  set M := commutatorMinusOnePoly z zInv
  have hpow : ∀ k : ℕ, ∀ a b : Fin n, ((M ^ k) a b).totalDegree ≤ 2 * k := by
    intro k
    induction k with
    | zero =>
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    | succ k ih =>
      intro a b
      rw [pow_succ]
      have hmul := totalDegree_matrix_mul_le ih (commutatorMinusOnePoly_totalDegree_le z zInv) a b
      omega
  unfold clearedTruncLogMatrix
  rw [Matrix.sum_apply]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le (fun k hk => ?_)
  rw [Finset.mem_Ico] at hk
  simp only [Matrix.smul_apply]
  have hsmul : ∀ (c : ℤ) (p : MvPolynomial (MatrixTwoVar n) R),
      (c • p).totalDegree ≤ p.totalDegree := by
    intro c p
    rw [zsmul_eq_mul]
    have h1 : (c : MvPolynomial (MatrixTwoVar n) R) = MvPolynomial.C (c : R) := by
      simp
    rw [h1]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
  exact le_trans (hsmul _ _) (le_trans (hpow k i j) (by omega))

/-- Entrywise evaluation of `commutatorMinusOnePoly z zInv` at a matrix pair `(g, gInv)` over an
`R`-algebra `S` equals `z_S * g * zInv_S * gInv - 1`. -/
lemma evalMatrixPair_commutatorMinusOnePoly {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (z zInv : Matrix (Fin n) (Fin n) R)
    (g gInv : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    evalMatrixPair g gInv (MvPolynomial.map (algebraMap R S) (commutatorMinusOnePoly z zInv i j)) =
      (z.map (algebraMap R S) * g * zInv.map (algebraMap R S) * gInv - 1) i j := by
  unfold commutatorMinusOnePoly evalMatrixPair
  simp only [Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul,
    MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Bool.false_eq_true, ↓reduceIte, Matrix.map_apply, Matrix.of_apply]
  congr 1
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

/-- Entrywise evaluation of `clearedTruncLogMatrix (commutatorMinusOnePoly z zInv)` at a matrix
pair `(g, gInv)` over an `R`-algebra `S` equals `clearedTruncLogMatrix (z_S * g * zInv_S * gInv - 1)`. -/
lemma evalMatrixPair_clearedTruncLog_commutator {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (z zInv : Matrix (Fin n) (Fin n) R)
    (g gInv : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    evalMatrixPair g gInv
        (MvPolynomial.map (algebraMap R S)
          (clearedTruncLogMatrix (commutatorMinusOnePoly z zInv) i j)) =
      clearedTruncLogMatrix (z.map (algebraMap R S) * g * zInv.map (algebraMap R S) * gInv - 1) i j := by
  let φ : MvPolynomial (MatrixTwoVar n) R →+* S :=
    (evalMatrixPair g gInv).toRingHom.comp (MvPolynomial.map (algebraMap R S))
  change (clearedTruncLogMatrix (commutatorMinusOnePoly z zInv)).map φ i j =
    clearedTruncLogMatrix (z.map (algebraMap R S) * g * zInv.map (algebraMap R S) * gInv - 1) i j
  have hmap_M : (commutatorMinusOnePoly z zInv).map φ =
      z.map (algebraMap R S) * g * zInv.map (algebraMap R S) * gInv - 1 := by
    apply Matrix.ext
    intro a b
    exact evalMatrixPair_commutatorMinusOnePoly z zInv g gInv a b
  have hmap_pow : ∀ k : ℕ, ((commutatorMinusOnePoly z zInv) ^ k).map φ =
      ((commutatorMinusOnePoly z zInv).map φ) ^ k := by
    intro k
    induction k with
    | zero =>
      apply Matrix.ext
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      exact Matrix.map_mul
  unfold clearedTruncLogMatrix
  simp only [Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, map_zsmul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1
  have := congrFun (congrFun (hmap_pow k) i) j
  simpa [hmap_M] using this

/-- **Dual-number (`TrivSqZeroExt R R`) differential of the commutator polynomial (Lemma 3.2):**
For `2 ≤ n` (for `n ≤ 1`, strictly weight-lowering matrices vanish so `u = 0`), evaluating
`clearedTruncLogMatrix (commutatorMinusOnePoly z zInv)` at the first-order tangent point
`(1 + ε X, 1 - ε X)` over `TrivSqZeroExt R R` yields `ε • ((n - 1)! • adMinusOne z zInv X)`. -/
theorem commutator_log_dual_number_eval_proof {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (z zInv X : Matrix (Fin n) (Fin n) R) (hzInv : z * zInv = 1) :
    let εMat : Matrix (Fin n) (Fin n) (TrivSqZeroExt R R) :=
      X.map (TrivSqZeroExt.inrHom R R)
    let gDual : Matrix (Fin n) (Fin n) (TrivSqZeroExt R R) := 1 + εMat
    let gInvDual : Matrix (Fin n) (Fin n) (TrivSqZeroExt R R) := 1 - εMat
    ∀ i j : Fin n,
      evalMatrixPair gDual gInvDual
        (MvPolynomial.map (algebraMap R (TrivSqZeroExt R R))
          (clearedTruncLogMatrix (commutatorMinusOnePoly z zInv) i j)) =
      TrivSqZeroExt.inr (((Nat.factorial (n - 1) : ℕ) : R) * adMinusOne z zInv X i j) := by
  intro εMat gDual gInvDual i j
  rw [evalMatrixPair_clearedTruncLog_commutator]
  let zD := z.map (algebraMap R (TrivSqZeroExt R R))
  let zInvD := zInv.map (algebraMap R (TrivSqZeroExt R R))
  have hzD_mul : zD * zInvD = 1 := by
    change z.map (algebraMap R (TrivSqZeroExt R R)) *
      zInv.map (algebraMap R (TrivSqZeroExt R R)) = 1
    rw [← Matrix.map_mul, hzInv]
    apply Matrix.ext
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  have hε_sq : ∀ (A B : Matrix (Fin n) (Fin n) R),
      A.map (TrivSqZeroExt.inrHom R R) * B.map (TrivSqZeroExt.inrHom R R) = 0 := by
    intro A B
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp [TrivSqZeroExt.inr_mul_inr]
  have hz_ε : zD * εMat * zInvD = (z * X * zInv).map (TrivSqZeroExt.inrHom R R) := by
    apply Matrix.ext
    intro a b
    simp only [zD, zInvD, εMat, Matrix.mul_apply, Matrix.map_apply,
      TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inrHom_apply,
      TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inl, Finset.sum_mul,
      ← TrivSqZeroExt.inr_sum]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [smul_eq_mul, op_smul_eq_mul, Finset.sum_mul, mul_assoc]
  have hcomm_eq : zD * gDual * zInvD * gInvDual - 1 =
      (adMinusOne z zInv X).map (TrivSqZeroExt.inrHom R R) := by
    have h1 : zD * gDual * zInvD = 1 + (z * X * zInv).map (TrivSqZeroExt.inrHom R R) := by
      simp only [gDual, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hzD_mul, hz_ε]
    rw [h1]
    simp only [gInvDual, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    have hkill : (z * X * zInv).map (TrivSqZeroExt.inrHom R R) * εMat = 0 := hε_sq (z * X * zInv) X
    rw [hkill, add_zero]
    apply Matrix.ext
    intro a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
      TrivSqZeroExt.inrHom_apply, adMinusOne, εMat]
    rw [TrivSqZeroExt.inr_sub]
    abel
  rw [hcomm_eq]
  set Y := adMinusOne z zInv X
  unfold clearedTruncLogMatrix
  rw [Matrix.sum_apply]
  have h1mem : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.sub_self, pow_zero, one_mul, Nat.div_one, pow_one, Matrix.smul_apply,
      Matrix.map_apply, TrivSqZeroExt.inrHom_apply]
    rw [zsmul_eq_mul]
    simp only [Int.cast_natCast]
    have hcast : ((Nat.factorial (n - 1) : ℕ) : TrivSqZeroExt R R) =
        TrivSqZeroExt.inl ((Nat.factorial (n - 1) : ℕ) : R) := by
      simp [TrivSqZeroExt.inl_natCast]
    rw [hcast, TrivSqZeroExt.inl_mul_inr, smul_eq_mul]
  · intro k hk hk1
    rw [Finset.mem_Ico] at hk
    have hk2 : 2 ≤ k := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
    have hpow0 : (Y.map (TrivSqZeroExt.inrHom R R)) ^ (m + 2) = 0 := by
      rw [pow_add, pow_two, hε_sq, Matrix.mul_zero]
    simp [hpow0]
  · intro hnot
    exact absurd h1mem hnot

/-- Helper: any matrix `M` equals `∑ i j, M i j • Matrix.single i j 1`. -/
lemma matrix_eq_sum_single {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : R) := by
  apply Matrix.ext
  intro a b
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      simp [Matrix.of_apply, hjb]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hia
    apply Finset.sum_eq_zero
    intro j _
    simp [Matrix.of_apply, hia]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Combined commutator-log theorem (`commutator_log_totalDegree_le`):
degree bound for `clearedTruncLogMatrix (commutatorMinusOnePoly z zInv)` AND for
`commutatorTestPoly z zInv α`, evaluation at `(g, gInv)`, and `evalDualTangent` along `(X, -X)`. -/
theorem commutator_log_totalDegree_le_full {n : ℕ} {R : Type*} [CommRing R]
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
          ((Nat.factorial (n - 1) : ℕ) : R) * α (adMinusOne z zInv X))) := by
  refine ⟨commutator_log_totalDegree_le_proof z zInv, fun α => ⟨?_, ?_, ?_⟩⟩
  · -- totalDegree (commutatorTestPoly z zInv α) ≤ 2 * (n - 1)
    unfold commutatorTestPoly
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact commutator_log_totalDegree_le_proof z zInv i j
  · -- evalMatrixPair g gInv (commutatorTestPoly z zInv α) = α (clearedTruncLogMatrix (z*g*zInv*gInv - 1))
    intro g gInv
    unfold commutatorTestPoly
    simp only [map_sum, map_mul, evalMatrixPair, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    have hev : ∀ i j : Fin n,
        MvPolynomial.aeval (fun v : MatrixTwoVar n =>
          if v.1 then gInv v.2.1 v.2.2 else g v.2.1 v.2.2)
          (clearedTruncLogMatrix (commutatorMinusOnePoly z zInv) i j) =
        clearedTruncLogMatrix (z * g * zInv * gInv - 1) i j := by
      intro i j
      have h := evalMatrixPair_clearedTruncLog_commutator (S := R) z zInv g gInv i j
      simpa [evalMatrixPair, MvPolynomial.map_id] using h
    simp_rw [hev]
    set M := clearedTruncLogMatrix (z * g * zInv * gInv - 1)
    conv_rhs => rw [matrix_eq_sum_single M]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))
  · -- evalDualTangent X (commutatorTestPoly z zInv α) = ((n-1)! : R) * α (adMinusOne z zInv X)
    intro hn hzInv X
    unfold evalDualTangent commutatorTestPoly
    have hdual_eq1 : dualOnePlus X =
        1 + X.map (TrivSqZeroExt.inrHom R R) := by
      apply Matrix.ext
      intro a b
      simp only [dualOnePlus, Matrix.of_apply, Matrix.add_apply, Matrix.map_apply,
        TrivSqZeroExt.inrHom_apply]
      congr 1
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    have hdual_eq2 : dualOneMinus X =
        1 - X.map (TrivSqZeroExt.inrHom R R) := by
      apply Matrix.ext
      intro a b
      simp only [dualOneMinus, Matrix.of_apply, Matrix.sub_apply, Matrix.map_apply,
        TrivSqZeroExt.inrHom_apply]
      congr 1
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    rw [hdual_eq1, hdual_eq2]
    have hinl_alg : TrivSqZeroExt.inlHom R R = algebraMap R (TrivSqZeroExt R R) := rfl
    rw [hinl_alg]
    simp only [map_sum, map_mul, MvPolynomial.map_C]
    have hterm : ∀ i j : Fin n,
        evalMatrixPair (1 + X.map (TrivSqZeroExt.inrHom R R)) (1 - X.map (TrivSqZeroExt.inrHom R R))
          (MvPolynomial.C (algebraMap R (TrivSqZeroExt R R) (α (Matrix.single i j 1)))) *
        evalMatrixPair (1 + X.map (TrivSqZeroExt.inrHom R R)) (1 - X.map (TrivSqZeroExt.inrHom R R))
          (MvPolynomial.map (algebraMap R (TrivSqZeroExt R R))
            (clearedTruncLogMatrix (commutatorMinusOnePoly z zInv) i j)) =
        TrivSqZeroExt.inr (α (Matrix.single i j 1) *
          (((Nat.factorial (n - 1) : ℕ) : R) * adMinusOne z zInv X i j)) := by
      intro i j
      rw [commutator_log_dual_number_eval_proof hn z zInv X hzInv i j]
      simp only [evalMatrixPair, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_mul_inr, smul_eq_mul]
    simp_rw [hterm, ← TrivSqZeroExt.inr_sum, TrivSqZeroExt.snd_inr]
    set Y := adMinusOne z zInv X
    conv_rhs => rw [matrix_eq_sum_single Y]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-! ### 3. Nilpotent lower central series surjectivity & congruence lifting (Lemma 3.3) -/

/-- Monotonicity of the lower central series `lcs k` and `exp_lcs_subgroup k`. -/
lemma lcs_antitone {ℓ : ℕ} {L : Type*} [AddCommGroup L] [Module (ZMod ℓ) L]
    {H : Type*} [Group H] (M : NilpotentExpModPrime ℓ L H) :
    Antitone M.lcs :=
  antitone_nat_of_succ_le M.lcs_succ_le

lemma exp_lcs_antitone {ℓ : ℕ} {L : Type*} [AddCommGroup L] [Module (ZMod ℓ) L]
    {H : Type*} [Group H] (M : NilpotentExpModPrime ℓ L H) :
    Antitone M.exp_lcs_subgroup := by
  intro a b hab h hh
  rw [M.mem_exp_lcs] at hh ⊢
  exact lcs_antitone M hab hh

lemma exp_mem_exp_lcs {ℓ : ℕ} {L : Type*} [AddCommGroup L] [Module (ZMod ℓ) L]
    {H : Type*} [Group H] (M : NilpotentExpModPrime ℓ L H) {k : ℕ} {x : L} (hx : x ∈ M.lcs k) :
    M.exp x ∈ M.exp_lcs_subgroup k := by
  rw [M.mem_exp_lcs, Equiv.symm_apply_apply]
  exact hx

/-- Quotient-level additivity of `exp` on `lcs k` modulo `exp_lcs_subgroup (k + 1)`. -/
lemma approx_add {ℓ : ℕ} {L : Type*} [AddCommGroup L] [Module (ZMod ℓ) L]
    {H : Type*} [Group H] (M : NilpotentExpModPrime ℓ L H)
    {k : ℕ} {x y : L} {hx hy : H}
    (hxl : x ∈ M.lcs k) (hyl : y ∈ M.lcs k)
    (hax : (M.exp x)⁻¹ * hx ∈ M.exp_lcs_subgroup (k + 1))
    (hay : (M.exp y)⁻¹ * hy ∈ M.exp_lcs_subgroup (k + 1)) :
    (M.exp (x + y))⁻¹ * (hx * hy) ∈ M.exp_lcs_subgroup (k + 1) := by
  set N := M.exp_lcs_subgroup (k + 1)
  have : N.Normal := M.exp_lcs_normal (k + 1)
  have h1 : (M.exp (x + y))⁻¹ * (M.exp x * M.exp y) ∈ N := M.exp_add_mod k x y hxl hyl
  have h2 : (M.exp y)⁻¹ * ((M.exp x)⁻¹ * hx) * M.exp y ∈ N := by
    have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) _ hax (M.exp y)
    simpa [mul_assoc] using this
  have hprod : ((M.exp (x + y))⁻¹ * (M.exp x * M.exp y)) *
      ((M.exp y)⁻¹ * ((M.exp x)⁻¹ * hx) * M.exp y) * ((M.exp y)⁻¹ * hy) ∈ N :=
    N.mul_mem (N.mul_mem h1 h2) hay
  have hid : ((M.exp (x + y))⁻¹ * (M.exp x * M.exp y)) *
      ((M.exp y)⁻¹ * ((M.exp x)⁻¹ * hx) * M.exp y) * ((M.exp y)⁻¹ * hy) =
      (M.exp (x + y))⁻¹ * (hx * hy) := by
    group
  rwa [hid] at hprod

lemma approx_neg {ℓ : ℕ} {L : Type*} [AddCommGroup L] [Module (ZMod ℓ) L]
    {H : Type*} [Group H] (M : NilpotentExpModPrime ℓ L H)
    {k : ℕ} {x : L} {hx : H} (hxl : x ∈ M.lcs k)
    (hax : (M.exp x)⁻¹ * hx ∈ M.exp_lcs_subgroup (k + 1)) :
    (M.exp (-x))⁻¹ * hx⁻¹ ∈ M.exp_lcs_subgroup (k + 1) := by
  set N := M.exp_lcs_subgroup (k + 1)
  have : N.Normal := M.exp_lcs_normal (k + 1)
  have hadd : (M.exp (-x + x))⁻¹ * (M.exp (-x) * M.exp x) ∈ N :=
    M.exp_add_mod k (-x) x (Submodule.neg_mem _ hxl) hxl
  rw [neg_add_cancel, M.exp_zero, inv_one, one_mul] at hadd
  have hinv1 : (M.exp x)⁻¹ * (M.exp (-x))⁻¹ ∈ N := by
    have := N.inv_mem hadd
    simpa [mul_inv_rev] using this
  have hinv2 : (M.exp (-x))⁻¹ * (M.exp x)⁻¹ ∈ N := by
    have := Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ hinv1 (M.exp (-x))⁻¹
    simpa [mul_assoc] using this
  have hax_inv : hx⁻¹ * M.exp x ∈ N := by
    have := N.inv_mem hax
    simpa [mul_inv_rev] using this
  have hconj : (M.exp x) * (hx⁻¹ * M.exp x) * (M.exp x)⁻¹ ∈ N := by
    have := Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ hax_inv (M.exp x)
    simpa [mul_assoc] using this
  have hprod : ((M.exp (-x))⁻¹ * (M.exp x)⁻¹) *
      ((M.exp x) * (hx⁻¹ * M.exp x) * (M.exp x)⁻¹) ∈ N :=
    N.mul_mem hinv2 hconj
  have hid : ((M.exp (-x))⁻¹ * (M.exp x)⁻¹) *
      ((M.exp x) * (hx⁻¹ * M.exp x) * (M.exp x)⁻¹) = (M.exp (-x))⁻¹ * hx⁻¹ := by
    group
  rwa [hid] at hprod

lemma approx_zsmul {ℓ : ℕ} {L : Type*} [AddCommGroup L] [Module (ZMod ℓ) L]
    {H : Type*} [Group H] (M : NilpotentExpModPrime ℓ L H)
    {k : ℕ} {x : L} {hx : H} (hxl : x ∈ M.lcs k)
    (hax : (M.exp x)⁻¹ * hx ∈ M.exp_lcs_subgroup (k + 1)) (m : ℤ) :
    (M.exp (m • x))⁻¹ * hx ^ m ∈ M.exp_lcs_subgroup (k + 1) := by
  have hnat : ∀ n : ℕ, (M.exp ((n : ℤ) • x))⁻¹ * hx ^ (n : ℤ) ∈ M.exp_lcs_subgroup (k + 1) := by
    intro n
    induction n with
    | zero =>
      simp [M.exp_zero, (M.exp_lcs_subgroup (k + 1)).one_mem]
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℤ) • x = (n : ℤ) • x + x := by
        push_cast
        rw [add_zsmul, one_zsmul]
      rw [hcast]
      have hpow : hx ^ ((n + 1 : ℕ) : ℤ) = hx ^ (n : ℤ) * hx := by
        push_cast
        rw [zpow_add, zpow_one]
      rw [hpow]
      have hmem : (n : ℤ) • x ∈ M.lcs k := by
        rw [← Int.cast_smul_eq_zsmul (ZMod ℓ) (n : ℤ) x]
        exact Submodule.smul_mem _ _ hxl
      exact approx_add M hmem hxl ih hax
  cases m with
  | ofNat n =>
    exact hnat n
  | negSucc n =>
    have h1 := hnat (n + 1)
    have hmem : ((n + 1 : ℕ) : ℤ) • x ∈ M.lcs k := by
      rw [← Int.cast_smul_eq_zsmul (ZMod ℓ) ((n + 1 : ℕ) : ℤ) x]
      exact Submodule.smul_mem _ _ hxl
    have h2 := approx_neg M hmem h1
    have heq1 : Int.negSucc n • x = -(((n + 1 : ℕ) : ℤ) • x) := by
      rw [Int.negSucc_eq, neg_zsmul]
      rfl
    have heq2 : hx ^ Int.negSucc n = (hx ^ ((n + 1 : ℕ) : ℤ))⁻¹ := by
      rw [Int.negSucc_eq, zpow_neg]
      rfl
    rw [heq1, heq2]
    exact h2

/-- Core commutator approximation step for `nilpotent_lcs_surjective`:
if `s : L`, `y ∈ lcs k`, and `h` approximates `exp y` modulo `exp(l_{k+1})`, then
`[exp s, h]` approximates `exp (bracket s y)` modulo `exp(l_{k+2})`. -/
lemma approx_comm {ℓ : ℕ} {L : Type*} [AddCommGroup L] [Module (ZMod ℓ) L]
    {H : Type*} [Group H] (M : NilpotentExpModPrime ℓ L H)
    {k : ℕ} (s : L) {y : L} {h : H} (hyl : y ∈ M.lcs k)
    (hah : (M.exp y)⁻¹ * h ∈ M.exp_lcs_subgroup (k + 1)) :
    (M.exp (M.bracket s y))⁻¹ * (M.exp s * h * (M.exp s)⁻¹ * h⁻¹) ∈ M.exp_lcs_subgroup (k + 2) := by
  set N₂ := M.exp_lcs_subgroup (k + 2)
  have : N₂.Normal := M.exp_lcs_normal (k + 2)
  set u : H := (M.exp y)⁻¹ * h
  have hu : u ∈ M.exp_lcs_subgroup (k + 1) := hah
  have hh : h = M.exp y * u := by simp [u]
  set w : L := M.exp.symm u
  have hwl : w ∈ M.lcs (k + 1) := (M.mem_exp_lcs (k + 1) u).mp hu
  have hu_eq : u = M.exp w := (Equiv.apply_symm_apply M.exp u).symm
  have hcomm_u : M.exp s * u * (M.exp s)⁻¹ * u⁻¹ ∈ N₂ := by
    rw [hu_eq]
    have hmod3 : (M.exp (M.bracket s w))⁻¹ * (M.exp s * M.exp w * (M.exp s)⁻¹ * (M.exp w)⁻¹) ∈
        M.exp_lcs_subgroup (k + 3) := M.exp_comm_mod (k + 1) s w hwl
    have hmod2 : (M.exp (M.bracket s w))⁻¹ * (M.exp s * M.exp w * (M.exp s)⁻¹ * (M.exp w)⁻¹) ∈ N₂ :=
      exp_lcs_antitone M (Nat.le_succ (k + 2)) hmod3
    have hbr : M.exp (M.bracket s w) ∈ N₂ := exp_mem_exp_lcs M (M.bracket_mem_lcs (k + 1) s w hwl)
    have hmul := N₂.mul_mem hbr hmod2
    simpa [mul_assoc] using hmul
  have hconj_u : M.exp y * (M.exp s * u * (M.exp s)⁻¹ * u⁻¹) * (M.exp y)⁻¹ ∈ N₂ :=
    Subgroup.Normal.conj_mem (inferInstance : N₂.Normal) _ hcomm_u (M.exp y)
  have hcomm_y : (M.exp (M.bracket s y))⁻¹ * (M.exp s * M.exp y * (M.exp s)⁻¹ * (M.exp y)⁻¹) ∈ N₂ :=
    M.exp_comm_mod k s y hyl
  have hprod := N₂.mul_mem hcomm_y hconj_u
  have hid : ((M.exp (M.bracket s y))⁻¹ * (M.exp s * M.exp y * (M.exp s)⁻¹ * (M.exp y)⁻¹)) *
      (M.exp y * (M.exp s * u * (M.exp s)⁻¹ * u⁻¹) * (M.exp y)⁻¹) =
      (M.exp (M.bracket s y))⁻¹ * (M.exp s * h * (M.exp s)⁻¹ * h⁻¹) := by
    rw [hh]
    group
  rwa [hid] at hprod

/-- Lower central series residual surjectivity used in Lemma 3.3:
if `S ⊆ L` spans `L` over `ZMod ℓ` and `exp(S) ⊆ K`, then `K = ⊤` in the nilpotent group `H`. -/
theorem nilpotent_lcs_surjective_proof {ℓ : ℕ} {L : Type*} [AddCommGroup L] [Module (ZMod ℓ) L]
    {H : Type*} [Group H] (M : NilpotentExpModPrime ℓ L H)
    (K : Subgroup H) (S : Set L)
    (hSpan : Submodule.span (ZMod ℓ) S = ⊤)
    (hSub : ∀ x ∈ S, M.exp x ∈ K) :
    K = ⊤ := by
  have happrox : ∀ k : ℕ, ∀ y ∈ M.lcs k,
      ∃ h ∈ K, (M.exp y)⁻¹ * h ∈ M.exp_lcs_subgroup (k + 1) := by
    have hsubmod : ∀ k : ℕ, ∀ T : Set L, (∀ x ∈ T, x ∈ M.lcs k) →
        (∀ x ∈ T, ∃ h ∈ K, (M.exp x)⁻¹ * h ∈ M.exp_lcs_subgroup (k + 1)) →
        ∀ y ∈ Submodule.span (ZMod ℓ) T,
          ∃ h ∈ K, (M.exp y)⁻¹ * h ∈ M.exp_lcs_subgroup (k + 1) := by
      intro k T hT_lcs hT_approx y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro x hx
        exact hT_approx x hx
      · refine ⟨1, K.one_mem, ?_⟩
        simp [M.exp_zero, (M.exp_lcs_subgroup (k + 1)).one_mem]
      · intro x₁ x₂ hx₁ hx₂ ⟨h₁, hh₁K, ha₁⟩ ⟨h₂, hh₂K, ha₂⟩
        have hx₁l : x₁ ∈ M.lcs k := Submodule.span_le.mpr hT_lcs hx₁
        have hx₂l : x₂ ∈ M.lcs k := Submodule.span_le.mpr hT_lcs hx₂
        exact ⟨h₁ * h₂, K.mul_mem hh₁K hh₂K, approx_add M hx₁l hx₂l ha₁ ha₂⟩
      · intro c x hx ⟨h, hhK, ha⟩
        have hxl : x ∈ M.lcs k := Submodule.span_le.mpr hT_lcs hx
        obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
        rw [Int.cast_smul_eq_zsmul (ZMod ℓ) m x]
        exact ⟨h ^ m, K.zpow_mem hhK m, approx_zsmul M hxl ha m⟩
    intro k
    induction k with
    | zero =>
      intro y _
      have hy : y ∈ Submodule.span (ZMod ℓ) S := by rw [hSpan]; trivial
      refine hsubmod 0 S (fun x _ => by rw [M.lcs_zero]; trivial) ?_ y hy
      intro x hx
      exact ⟨M.exp x, hSub x hx, by simp [(M.exp_lcs_subgroup 1).one_mem]⟩
    | succ k ih =>
      let T : Set L := {z | ∃ s ∈ S, ∃ y ∈ M.lcs k, M.bracket s y = z}
      have hT_span : M.lcs (k + 1) ≤ Submodule.span (ZMod ℓ) T := by
        refine le_trans (M.lcs_succ_span k) ?_
        rw [Submodule.span_le]
        rintro z ⟨x, y, hyl, rfl⟩
        have hx : x ∈ Submodule.span (ZMod ℓ) S := by rw [hSpan]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro s hs
          exact Submodule.subset_span ⟨s, hs, y, hyl, rfl⟩
        · simp
        · intro a b _ _ ha hb
          rw [map_add, LinearMap.add_apply]
          exact Submodule.add_mem _ ha hb
        · intro c a _ ha
          rw [map_smul, LinearMap.smul_apply]
          exact Submodule.smul_mem _ c ha
      intro z hz
      refine hsubmod (k + 1) T ?_ ?_ z (hT_span hz)
      · rintro _ ⟨s, _, y, hyl, rfl⟩
        exact M.bracket_mem_lcs k s y hyl
      · rintro _ ⟨s, hs, y, hyl, rfl⟩
        rcases ih y hyl with ⟨h, hhK, hah⟩
        have hcommK : M.exp s * h * (M.exp s)⁻¹ * h⁻¹ ∈ K :=
          K.mul_mem (K.mul_mem (K.mul_mem (hSub s hs) hhK) (K.inv_mem (hSub s hs))) (K.inv_mem hhK)
        exact ⟨M.exp s * h * (M.exp s)⁻¹ * h⁻¹, hcommK, approx_comm M s hyl hah⟩
  have hdown : ∀ m : ℕ, m ≤ M.nilpClass → M.exp_lcs_subgroup (M.nilpClass - m) ≤ K := by
    intro m
    induction m with
    | zero =>
      intro _ h hh
      rw [Nat.sub_zero, M.mem_exp_lcs, M.lcs_top_zero, Submodule.mem_bot] at hh
      have h1 : h = 1 := by
        calc h = M.exp (M.exp.symm h) := (Equiv.apply_symm_apply M.exp h).symm
          _ = M.exp 0 := by rw [hh]
          _ = 1 := M.exp_zero
      rw [h1]
      exact K.one_mem
    | succ m ih =>
      intro hm h hh
      have hsucc : M.nilpClass - (m + 1) + 1 = M.nilpClass - m := by omega
      have hle_next : M.exp_lcs_subgroup (M.nilpClass - (m + 1) + 1) ≤ K := by
        rw [hsucc]
        exact ih (Nat.le_of_succ_le hm)
      set y : L := M.exp.symm h
      have hyl : y ∈ M.lcs (M.nilpClass - (m + 1)) := (M.mem_exp_lcs _ h).mp hh
      rcases happrox (M.nilpClass - (m + 1)) y hyl with ⟨k_el, hkK, hak⟩
      have huK : (M.exp y)⁻¹ * k_el ∈ K := hle_next hak
      have h_eq : h = k_el * ((M.exp y)⁻¹ * k_el)⁻¹ := by
        have hyh : M.exp y = h := Equiv.apply_symm_apply M.exp h
        rw [hyh]
        group
      rw [h_eq]
      exact K.mul_mem hkK (K.inv_mem huK)
  have h0 := hdown M.nilpClass le_rfl
  rw [Nat.sub_self] at h0
  ext h
  simp only [Subgroup.mem_top, iff_true]
  apply h0
  rw [M.mem_exp_lcs, M.lcs_zero]
  trivial

/-- Congruence-level lifting used in Lemma 3.3:
if `K ≤ U_Z` is closed and the reduced logarithms `exp⁻¹(red K)` span `L` over `ZMod ℓ`,
then `K = ⊤` in `U_Z`. -/
theorem unipotent_congruence_lift_proof {ℓ : ℕ} {U_Z : Type*} [Group U_Z] [TopologicalSpace U_Z]
    [IsTopologicalGroup U_Z] {L : Type*} [AddCommGroup L] [Module (ZMod ℓ) L]
    (F : UnipotentCongruenceFiltration ℓ U_Z L)
    (K : Subgroup U_Z) (hClosed : IsClosed (K : Set U_Z))
    (hSpan : Submodule.span (ZMod ℓ) ((fun u => F.modPrime.exp.symm (F.red u)) '' (K : Set U_Z)) = ⊤) :
    K = ⊤ := by
  have hred_top : K.map F.red = ⊤ := by
    refine nilpotent_lcs_surjective_proof F.modPrime (K.map F.red)
      ((fun u => F.modPrime.exp.symm (F.red u)) '' (K : Set U_Z)) hSpan ?_
    rintro x ⟨u, huK, rfl⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨u, huK, rfl⟩
  have hcong : ∀ r : ℕ, 1 ≤ r → ∀ g : U_Z, ∃ k ∈ K, k⁻¹ * g ∈ F.cong r := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        intro g
        have hmem : F.red g ∈ K.map F.red := by rw [hred_top]; trivial
        rcases hmem with ⟨k, hkK, hred_eq⟩
        refine ⟨k, hkK, ?_⟩
        rw [← F.red_ker, map_mul, map_inv, hred_eq, inv_mul_cancel]
      | succ r' =>
        intro g
        have hr1 : 1 ≤ r' + 1 := Nat.succ_pos r'
        rcases ih hr1 g with ⟨k, hkK, hu⟩
        set u : U_Z := k⁻¹ * g
        set v : L := Multiplicative.toAdd (F.gradedMap (r' + 1) hr1 ⟨u, hu⟩)
        have hmem : F.modPrime.exp v ∈ K.map F.red := by rw [hred_top]; trivial
        rcases hmem with ⟨w, hwK, hred_w⟩
        have hpow_mem : w ^ (ℓ ^ (r' + 1)) ∈ F.cong (r' + 1) := F.pow_mem_cong w (r' + 1) hr1
        have hpow_K : w ^ (ℓ ^ (r' + 1)) ∈ K := K.pow_mem hwK _
        have hgr_eq : F.gradedMap (r' + 1) hr1 ⟨w ^ (ℓ ^ (r' + 1)), hpow_mem⟩ =
            F.gradedMap (r' + 1) hr1 ⟨u, hu⟩ := by
          rw [F.pow_gradedMap w (r' + 1) hr1, hred_w, Equiv.symm_apply_apply]
          rfl
        have hker : (⟨w ^ (ℓ ^ (r' + 1)), hpow_mem⟩ : F.cong (r' + 1))⁻¹ * ⟨u, hu⟩ ∈
            (F.gradedMap (r' + 1) hr1).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hgr_eq, inv_mul_cancel]
        have hnext : (w ^ (ℓ ^ (r' + 1)))⁻¹ * u ∈ F.cong (r' + 2) :=
          (F.gradedMap_ker (r' + 1) hr1 _).mp hker
        refine ⟨k * w ^ (ℓ ^ (r' + 1)), K.mul_mem hkK hpow_K, ?_⟩
        have hid : (k * w ^ (ℓ ^ (r' + 1)))⁻¹ * g = (w ^ (ℓ ^ (r' + 1)))⁻¹ * u := by
          simp only [u]
          group
        rwa [hid]
  ext g
  simp only [Subgroup.mem_top, iff_true]
  change g ∈ (K : Set U_Z)
  rw [← hClosed.closure_eq, mem_closure_iff]
  intro s hs hgs
  let s' : Set U_Z := (fun x : U_Z => g * x) ⁻¹' s
  have hs'_open : IsOpen s' := hs.preimage (continuous_const.mul continuous_id)
  have h1s' : (1 : U_Z) ∈ s' := by simpa [s'] using hgs
  rcases F.cong_basis s' hs'_open h1s' with ⟨r, hr_sub⟩
  have hle : F.cong (max r 1) ≤ F.cong r := antitone_nat_of_succ_le F.cong_antitone (le_max_left r 1)
  rcases hcong (max r 1) (le_max_right r 1) g with ⟨k, hkK, hkg⟩
  have hgk : g⁻¹ * k ∈ F.cong r := by
    have hinv := (F.cong (max r 1)).inv_mem hkg
    have heq : (k⁻¹ * g)⁻¹ = g⁻¹ * k := by group
    rw [heq] at hinv
    exact hle hinv
  have hks : k ∈ s := by
    have := hr_sub hgk
    simpa [s', mul_assoc] using this
  exact ⟨k, hks, hkK⟩

end MixedMumfordTate
