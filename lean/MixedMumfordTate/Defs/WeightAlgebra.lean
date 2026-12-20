-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Defs.Basic

@[expose] public section

namespace MixedMumfordTate

/-- Two-matrix indeterminates `(X, Z)` for polynomial equations evaluated at `(g, g⁻¹)`:
`false` indexes entries of `X`, `true` indexes entries of `Z`. -/
abbrev MatrixTwoVar (n : ℕ) : Type := Bool × Fin n × Fin n

/-- A square matrix `A` preserves the increasing weight filtration determined by `wt`
when `A i j = 0` whenever `wt j < wt i`. -/
def IsWeightPreserving {n : ℕ} {R : Type*} [Zero R] (wt : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, wt j < wt i → A i j = 0

/-- A square matrix `A` lowers weights by at least `d` when `A i j = 0` whenever
`wt j - wt i < d`. -/
def IsWeightLoweringAtLeast {n : ℕ} {R : Type*} [Zero R] (wt : Fin n → ℤ)
    (d : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, wt j - wt i < (d : ℤ) → A i j = 0

/-- A square matrix is strictly weight-lowering when it lowers weights by at least `1`. -/
abbrev IsStrictlyWeightLowering {n : ℕ} {R : Type*} [Zero R] (wt : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  IsWeightLoweringAtLeast wt 1 A

/-- The diagonal matrix of the central weight cocharacter `w(a)` acting by `a ^ (wt i)`
on the basis vector of weight `wt i`. -/
noncomputable def weightDiag {n : ℕ} {R : Type*} [CommRing R] (wt : Fin n → ℤ) (a : Rˣ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun i => ((a ^ wt i : Rˣ) : R))

/-- A matrix `z` acts as the weight cocharacter `w(a)` on the weight-graded object when it
preserves the weight filtration and `z - weightDiag wt a` is strictly weight-lowering. -/
def HasGradedWeightAction {n : ℕ} {R : Type*} [CommRing R] (wt : Fin n → ℤ)
    (a : Rˣ) (z : Matrix (Fin n) (Fin n) R) : Prop :=
  IsWeightPreserving wt z ∧ IsStrictlyWeightLowering wt (z - weightDiag wt a)

/-- The finite set of positive weight differences `wt j - wt i` occurring in `wt`. -/
def IsPositiveWeightDiff {n : ℕ} (wt : Fin n → ℤ) (d : ℕ) : Prop :=
  0 < d ∧ ∃ i j : Fin n, wt j - wt i = (d : ℤ)

/-- Conjugation differential `X ↦ z X z⁻¹ - X` on square matrices. -/
def adMinusOne {n : ℕ} {R : Type*} [CommRing R]
    (z zInv : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  z * X * zInv - X

/-- The submodule `P_D(B)` of formal polynomials over `B` of total degree at most `D`
in two `n × n` matrix variables `(X, Z)`. -/
def PolyDegLe (B : Type*) [CommRing B] (n D : ℕ) :
    Submodule B (MvPolynomial (MatrixTwoVar n) B) where
  carrier := {f | f.totalDegree ≤ D}
  add_mem' {a b} ha hb := le_trans (MvPolynomial.totalDegree_add a b) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c {x} hx := le_trans (MvPolynomial.totalDegree_smul_le c x) hx

/-- Evaluation of a polynomial in `(X, Z)` at a matrix pair `(g, gInv)`. -/
noncomputable def evalMatrixPair {R : Type*} [CommRing R] {n : ℕ}
    (g gInv : Matrix (Fin n) (Fin n) R) : MvPolynomial (MatrixTwoVar n) R →ₐ[R] R :=
  MvPolynomial.aeval (fun v => if v.1 then gInv v.2.1 v.2.2 else g v.2.1 v.2.2)

/-- Right translation `(r(g, gInv) f)(X, Z) = f(X g, g⁻¹ Z)` on `MvPolynomial (MatrixTwoVar n) R`. -/
noncomputable def rightTranslatePoly {R : Type*} [CommRing R] {n : ℕ}
    (g gInv : Matrix (Fin n) (Fin n) R) :
    MvPolynomial (MatrixTwoVar n) R →ₐ[R] MvPolynomial (MatrixTwoVar n) R :=
  MvPolynomial.aeval (fun v =>
    if v.1 then
      ∑ k : Fin n, MvPolynomial.C (gInv v.2.1 k) * MvPolynomial.X (true, k, v.2.2)
    else
      ∑ k : Fin n, MvPolynomial.X (false, v.2.1, k) * MvPolynomial.C (g k v.2.2))

/-- Evaluation of a polynomial in `(X, Z)` at the identity pair `(1, 1)`. -/
noncomputable def evalIdentity {R : Type*} [CommRing R] (n : ℕ) :
    MvPolynomial (MatrixTwoVar n) R →ₐ[R] R :=
  evalMatrixPair (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n) (Fin n) R)

/-- First-order dual-number matrix `1 + ε X` over `TrivSqZeroExt R R`. -/
def dualOnePlus {R : Type*} [CommRing R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (TrivSqZeroExt R R) :=
  Matrix.of fun i j => TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) R) i j) +
    TrivSqZeroExt.inr (X i j)

/-- First-order dual-number matrix `1 - ε X` over `TrivSqZeroExt R R`, inverse to `1 + ε X`. -/
def dualOneMinus {R : Type*} [CommRing R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (TrivSqZeroExt R R) :=
  Matrix.of fun i j => TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) R) i j) -
    TrivSqZeroExt.inr (X i j)

/-- First-order directional derivative of `f ∈ MvPolynomial (MatrixTwoVar n) R` at `(1, 1)` along
`(X, -X)`, computed via `TrivSqZeroExt R R` (`ε² = 0`). -/
noncomputable def evalDualTangent {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (f : MvPolynomial (MatrixTwoVar n) R) : R :=
  TrivSqZeroExt.snd
    (evalMatrixPair (dualOnePlus X) (dualOneMinus X)
      (MvPolynomial.map (TrivSqZeroExt.inlHom R R) f))

/-- Integral equations `I_D(G) ⊆ P_D(ℤ)` vanishing on a set of rational matrix pairs `(g, g⁻¹)`. -/
noncomputable def integralEqSubmodule (n D : ℕ)
    (Gpts : Set (Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ)) :
    Submodule ℤ (PolyDegLe ℤ n D) where
  carrier := {f | ∀ p ∈ Gpts,
    evalMatrixPair p.1 p.2 (MvPolynomial.map (Int.castRingHom ℚ) f.1) = 0}
  add_mem' {a b} ha hb p hp := by
    change evalMatrixPair p.1 p.2 (MvPolynomial.map (Int.castRingHom ℚ) (a.1 + b.1)) = 0
    rw [map_add, map_add, ha p hp, hb p hp, add_zero]
  zero_mem' p _ := by
    change evalMatrixPair p.1 p.2 (MvPolynomial.map (Int.castRingHom ℚ) 0) = 0
    simp
  smul_mem' c {x} hx p hp := by
    change evalMatrixPair p.1 p.2 (MvPolynomial.map (Int.castRingHom ℚ) (c • x.1)) = 0
    rw [Algebra.smul_def, map_mul, map_mul, hx p hp, mul_zero]

/-- Residual equations in `P_D(ZMod ℓ)` vanishing on a set of reduced matrix pairs `(g, g⁻¹)`. -/
noncomputable def residualEqSubmodule (ℓ n D : ℕ)
    (S : Set (Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ))) :
    Submodule (ZMod ℓ) (PolyDegLe (ZMod ℓ) n D) where
  carrier := {f | ∀ p ∈ S, evalMatrixPair p.1 p.2 f.1 = 0}
  add_mem' {a b} ha hb p hp := by
    change evalMatrixPair p.1 p.2 (a.1 + b.1) = 0
    rw [map_add, ha p hp, hb p hp, add_zero]
  zero_mem' p _ := by
    change evalMatrixPair p.1 p.2 0 = 0
    simp
  smul_mem' c {x} hx p hp := by
    change evalMatrixPair p.1 p.2 (c • x.1) = 0
    rw [Algebra.smul_def, map_mul, hx p hp, mul_zero]

/-- Coefficient-wise ring map does not increase `totalDegree`. -/
lemma totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial σ R) :
    (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_mono
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hs
  exact MvPolynomial.mem_support_iff.mpr (fun h => hs (by rw [h, map_zero]))

/-- Coefficient-wise reduction modulo `ℓ` from `P_D(ℤ)` to `P_D(ZMod ℓ)`. -/
noncomputable def reducePolyDegLe (ℓ n D : ℕ) :
    PolyDegLe ℤ n D →+ PolyDegLe (ZMod ℓ) n D where
  toFun f := ⟨MvPolynomial.map (Int.castRingHom (ZMod ℓ)) f.1,
    le_trans (totalDegree_map_le (Int.castRingHom (ZMod ℓ)) f.1) f.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

/-- Entrywise polynomial representation of `z X z⁻¹ Z - 1` (the commutator minus identity)
as an `n × n` matrix of polynomials in `(X, Z)` of total degree at most `2`. -/
noncomputable def commutatorMinusOnePoly {R : Type*} [CommRing R] {n : ℕ}
    (z zInv : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (MvPolynomial (MatrixTwoVar n) R) :=
  (z.map MvPolynomial.C) * (Matrix.of fun i j => MvPolynomial.X (false, i, j)) *
    (zInv.map MvPolynomial.C) * (Matrix.of fun i j => MvPolynomial.X (true, i, j)) - 1

/-- Cleared-denominator truncated logarithm `∑_{k=1}^{n-1} (-1)^(k-1) * ((n-1)!/k) * N^k`,
integral over every commutative ring `R` and matching `(n-1)! • log(1 + N)` in char 0. -/
def clearedTruncLogMatrix {R : Type*} [CommRing R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  ∑ k ∈ Finset.Ico 1 n, (((-1 : ℤ) ^ (k - 1) * ((Nat.factorial (n - 1) / k : ℕ) : ℤ)) • (N ^ k))

/-- Explicit commutator-log test polynomial `f_α(X, Z) = ∑ i j, α(E_{i,j}) * (clearedTruncLog(z X z⁻¹ Z - 1))_{i,j}`
constructed from an ambient linear functional `α : Matrix (Fin n) (Fin n) R →ₗ[R] R`. -/
noncomputable def commutatorTestPoly {R : Type*} [CommRing R] {n : ℕ}
    (z zInv : Matrix (Fin n) (Fin n) R)
    (α : Matrix (Fin n) (Fin n) R →ₗ[R] R) : MvPolynomial (MatrixTwoVar n) R :=
  ∑ i : Fin n, ∑ j : Fin n,
    MvPolynomial.C (α (Matrix.single i j (1 : R))) *
      clearedTruncLogMatrix (commutatorMinusOnePoly z zInv) i j

/-- The nilpotent lower central series model of a Lie algebra over `ZMod ℓ` with a group
exponential bijection matching Section 3 (Lemma 3.3).
Note the exact commutator precision `k + 2` and bracket containment `bracket x y ∈ lcs (k + 1)`
for `y ∈ lcs k` (without `k + 2`, the statement fails on abelian `𝔽_3^3` with `exp(x,y,z)=(x,y,z-xy)`). -/
structure NilpotentExpModPrime (ℓ : ℕ) (L : Type*) [AddCommGroup L] [Module (ZMod ℓ) L]
    (H : Type*) [Group H] where
  /-- Lie bracket on `L`. -/
  bracket : L →ₗ[ZMod ℓ] L →ₗ[ZMod ℓ] L
  /-- Lower central series submodules `l_k` (`l_0 = ⊤`, `l_{k+1} = [L, l_k]`). -/
  lcs : ℕ → Submodule (ZMod ℓ) L
  lcs_zero : lcs 0 = ⊤
  lcs_succ_le : ∀ k, lcs (k + 1) ≤ lcs k
  /-- Nilpotency step `c` where `l_c = ⊥`. -/
  nilpClass : ℕ
  lcs_top_zero : lcs nilpClass = ⊥
  /-- Bracket lands in the next lower central series level: `[L, l_k] ⊆ l_{k+1}`. -/
  bracket_mem_lcs : ∀ (k : ℕ) (x y : L), y ∈ lcs k → bracket x y ∈ lcs (k + 1)
  /-- For every `k`, `l_{k+1}` is spanned by `[X, Y]` with `X ∈ L` and `Y ∈ l_k`. -/
  lcs_succ_span : ∀ k, lcs (k + 1) ≤
    Submodule.span (ZMod ℓ) {z | ∃ x : L, ∃ y ∈ lcs k, bracket x y = z}
  /-- Group exponential bijection `exp : L ≃ H`. -/
  exp : L ≃ H
  exp_zero : exp 0 = 1
  /-- Each `exp (l_k)` is a normal subgroup of `H`. -/
  exp_lcs_subgroup : ℕ → Subgroup H
  mem_exp_lcs : ∀ k h, h ∈ exp_lcs_subgroup k ↔ exp.symm h ∈ lcs k
  exp_lcs_normal : ∀ k, (exp_lcs_subgroup k).Normal
  /-- Modulo `exp (l_{k+1})`, `exp` is additive on `l_k`. -/
  exp_add_mod : ∀ (k : ℕ) (x y : L), x ∈ lcs k → y ∈ lcs k →
    (exp (x + y))⁻¹ * (exp x * exp y) ∈ exp_lcs_subgroup (k + 1)
  /-- Modulo `exp (l_{k+2})`, group commutators realize Lie brackets `[x, y] ∈ l_{k+1}` for `y ∈ l_k`. -/
  exp_comm_mod : ∀ (k : ℕ) (x y : L), y ∈ lcs k →
    (exp (bracket x y))⁻¹ * (exp x * exp y * (exp x)⁻¹ * (exp y)⁻¹) ∈ exp_lcs_subgroup (k + 2)

/-- Congruence filtration `U^(0) ⊇ U^(1) ⊇ ...` of a compact `ℓ`-adic unipotent group
with additive graded pieces `U^(r) / U^(r+1) ≃ L` generated by `ℓ^r`-th powers (Lemma 3.3). -/
structure UnipotentCongruenceFiltration (ℓ : ℕ) (U_Z : Type*) [Group U_Z] [TopologicalSpace U_Z]
    (L : Type*) [AddCommGroup L] [Module (ZMod ℓ) L] where
  /-- Descending chain of open normal congruence subgroups `U^(r)`. -/
  cong : ℕ → Subgroup U_Z
  cong_zero : cong 0 = ⊤
  cong_antitone : ∀ r, cong (r + 1) ≤ cong r
  cong_open : ∀ r, IsOpen (cong r : Set U_Z)
  /-- The `cong r` form a neighborhood basis of `1`: any open neighborhood of `1`
  contains some `cong r`. -/
  cong_basis : ∀ s : Set U_Z, IsOpen s → (1 : U_Z) ∈ s → ∃ r, (cong r : Set U_Z) ⊆ s
  /-- Reduction homomorphism `U^(r) →+ L` for `r ≥ 1` with kernel `U^(r+1)`. -/
  gradedMap : ∀ r : ℕ, 1 ≤ r → cong r →* Multiplicative L
  gradedMap_surj : ∀ r (hr : 1 ≤ r), Function.Surjective (gradedMap r hr)
  gradedMap_ker : ∀ r (hr : 1 ≤ r) (x : cong r),
    gradedMap r hr x = 1 ↔ (x : U_Z) ∈ cong (r + 1)
  /-- Residual reduction homomorphism `red : U_Z →* H` with kernel `U^(1)`. -/
  H : Type*
  [instGroupH : Group H]
  red : U_Z →* H
  red_surj : Function.Surjective red
  red_ker : ∀ x : U_Z, red x = 1 ↔ x ∈ cong 1
  /-- Nilpotent Lie exponential model on `H`. -/
  modPrime : NilpotentExpModPrime ℓ L H
  /-- Compatibility of `ℓ^r`-th powers with `gradedMap r`: if `u ∈ U_Z` reduces to `exp x`,
  then `u ^ (ℓ^r) ∈ U^(r)` maps to `x` under `gradedMap r`. -/
  pow_mem_cong : ∀ (u : U_Z) (r : ℕ), 1 ≤ r → u ^ (ℓ ^ r) ∈ cong r
  pow_gradedMap : ∀ (u : U_Z) (r : ℕ) (hr : 1 ≤ r),
    gradedMap r hr ⟨u ^ (ℓ ^ r), pow_mem_cong u r hr⟩ =
      Multiplicative.ofAdd (modPrime.exp.symm (red u))

attribute [instance] UnipotentCongruenceFiltration.instGroupH

end MixedMumfordTate
