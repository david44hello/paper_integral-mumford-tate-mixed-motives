-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Order.Basic
import MixedMumfordTate

/-!
# Registry Solution Module for Proposition 2.1

Self-contained Mathlib-only statement of Proposition 2.1 (`prop:residual`) from
*Integral Mumford–Tate Conjecture Proven for Mixed Motives*: for fixed matrix dimension `n`,
fixed degree `D`, rational point set `Gpts`, family of mod-`ℓ` reduced images `redImage`,
and explicit hypothesis structure `ResidualDegreeInputs n D Gpts redImage`, at all sufficiently
large primes `ℓ` the degree-`≤ D` residual equations in `(X, Z)` vanishing on `redImage ℓ`
are precisely the mod-`ℓ` reductions of integral equations vanishing on `Gpts`.

In the paper these inputs are interpreted over a fixed finite extension `F / K` independent of `D`
(as in Proposition 1.2); this standalone comparison certifies only the conditional deduction of
Proposition 2.1 from `ResidualDegreeInputs` and makes no unconditional motivic claim.
-/

@[expose] public section

namespace MixedMumfordTate.Registry

/-- Two independent `n × n` matrix variables `(X, Z)`: `false` indexes entries of `X`,
`true` indexes entries of `Z` (evaluated at a matrix and its inverse in the paper's application). -/
abbrev MatrixTwoVar (n : ℕ) : Type := Bool × Fin n × Fin n

/-- Submodule `P_D(B)` of formal polynomials over `B` of total degree at most `D`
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

/-- Right translation `(r(g, gInv) f)(X, Z) = f(X g, gInv Z)` on `MvPolynomial (MatrixTwoVar n) R`,
with `gInv` the second matrix entry (equal to `g⁻¹` in the paper's application). -/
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

/-- Integral equation submodule `I_D(G) ⊆ P_D(ℤ)` of polynomials vanishing pointwise on a set of
rational matrix pairs `(g, gInv)` (interpreted at `(g, g⁻¹)` in the application). -/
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

/-- Residual equation submodule in `P_D(ZMod ℓ)` of polynomials vanishing pointwise on a set of
reduced matrix pairs `(g, gInv)` (interpreted at `(g, g⁻¹)` in the application). -/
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

/-- Weight and Hodge bounds for degree-`m` Betti cohomology `Y = H^m(B, ℚ)` of a smooth
affine `m`-fold `B` over a number field `L ⊂ ℂ`. -/
structure AffineCohomologySetup where
  m : ℕ
  n : ℕ
  wt : Fin n → ℤ
  wt_lower : ∀ i : Fin n, (m : ℤ) ≤ wt i
  wt_upper : ∀ i : Fin n, wt i ≤ 2 * (m : ℤ)
  hodgeP : Fin n → ℕ
  hodgeQ : Fin n → ℕ
  hodgeP_le : ∀ i : Fin n, hodgeP i ≤ m
  hodgeQ_le : ∀ i : Fin n, hodgeQ i ≤ m
  w : ℕ
  hw : w = 2 * m
  h : ℕ
  hh : 2 * m ≤ h

/-- Moving-frame entry multiplier `k ^ ((i - j) / 2)` for a matrix entry mapping weight `j`
to weight `i`. -/
noncomputable def movingFrameFactor (k : ℝ) (wtTarget wtSource : ℤ) : ℝ :=
  k ^ (((wtTarget - wtSource : ℤ) : ℝ) / 2)

/-- Parameter sequence for the two-prime affine comparison: primes `ℓ_t → ∞`, exponent `ν > 0`,
integer ceiling scale `k_t = ⌈ℓ_t^ν⌉ ≥ 2`, dyadic caps `a_t, b_t`, two prescribed subgroups
of `(Λ / N_t Λ)^2` (`N_t = 2^{a_t + b_t} ℓ_t`), and two finite packets of embeddings with
normalized cardinality lower bound `δ_t ≥ k_t^{-1/2 + ε}`. -/
structure TwoPrimeSequence (Y : AffineCohomologySetup) where
  ℓ : ℕ → ℕ
  ℓ_prime : ∀ t, Nat.Prime (ℓ t)
  ℓ_tendsto : Filter.Tendsto (fun t => (ℓ t : ℝ)) Filter.atTop Filter.atTop
  ν : ℝ
  hν : 0 < ν
  kNat : ℕ → ℕ
  hkNat_eq : ∀ t, kNat t = Nat.ceil ((ℓ t : ℝ) ^ ν)
  hkNat_ge_two : ∀ t, 2 ≤ kNat t
  a : ℕ → ℕ
  b : ℕ → ℕ
  B_minus : ℝ
  B_plus : ℝ
  a_tendsto : Filter.Tendsto (fun t => (a t : ℝ) * Real.log 2 / Real.log (kNat t : ℝ))
    Filter.atTop (nhds B_minus)
  b_tendsto : Filter.Tendsto (fun t => (b t : ℝ) * Real.log 2 / Real.log (kNat t : ℝ))
    Filter.atTop (nhds B_plus)
  subgroups : ∀ t : ℕ, Fin 2 →
    Submodule (ZMod (2 ^ (a t + b t) * ℓ t))
      ((Fin Y.n → ZMod (2 ^ (a t + b t) * ℓ t)) × (Fin Y.n → ZMod (2 ^ (a t + b t) * ℓ t)))
  Embedding : ℕ → Type
  [instDecEqEmb : ∀ t, DecidableEq (Embedding t)]
  absDeg : ℕ → ℕ
  habsDeg_pos : ∀ t, 0 < absDeg t
  packet1 : ∀ t : ℕ, Finset (Embedding t)
  packet2 : ∀ t : ℕ, Finset (Embedding t)
  hcard1_le : ∀ t, (packet1 t).card ≤ absDeg t
  hcard2_le : ∀ t, (packet2 t).card ≤ absDeg t
  δ : ℕ → ℝ
  hδ_pos : ∀ t, 0 < δ t
  hδ_le_p1 : ∀ t, δ t ≤ ((packet1 t).card : ℝ) / (absDeg t : ℝ)
  hδ_le_p2 : ∀ t, δ t ≤ ((packet2 t).card : ℝ) / (absDeg t : ℝ)
  ε : ℝ
  hε : 0 < ε
  hδ_lower : ∀ᶠ t in Filter.atTop, ((kNat t : ℝ)) ^ (-(1 / 2 : ℝ) + ε) ≤ δ t

attribute [instance] TwoPrimeSequence.instDecEqEmb

/-- Integer sup norm `‖v‖_∞ = max_i |v_i|` on `ℤ^n`. -/
def intSupNorm {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  Finset.univ.sup (fun i => (v i).natAbs)

/-- Doubled wire embedding of two copies of `Δ ⊆ (ZMod ℓ)^n` into `(Λ / N Λ)^2`
(`N = 2^{a + b} ℓ`) by multiplying by `2^{a + b}`. -/
def embedDoubledModEll {n : ℕ} (a b ℓ : ℕ)
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)) :
    Submodule (ZMod (2 ^ (a + b) * ℓ))
      ((Fin n → ZMod (2 ^ (a + b) * ℓ)) × (Fin n → ZMod (2 ^ (a + b) * ℓ))) where
  carrier := {p | ∃ u₁ u₂ : Fin n → ℤ,
    (fun i => (u₁ i : ZMod ℓ)) ∈ Δ ∧
    (fun i => (u₂ i : ZMod ℓ)) ∈ Δ ∧
    p.1 = (fun i => ((2 ^ (a + b) : ℕ) : ZMod (2 ^ (a + b) * ℓ)) * (u₁ i : ZMod (2 ^ (a + b) * ℓ))) ∧
    p.2 = (fun i => ((2 ^ (a + b) : ℕ) : ZMod (2 ^ (a + b) * ℓ)) * (u₂ i : ZMod (2 ^ (a + b) * ℓ)))}
  add_mem' := by
    rintro p q ⟨u₁, u₂, hu₁, hu₂, hp1, hp2⟩ ⟨v₁, v₂, hv₁, hv₂, hq1, hq2⟩
    refine ⟨u₁ + v₁, u₂ + v₂, ?_, ?_, ?_, ?_⟩
    · have : (fun i => ((u₁ + v₁) i : ZMod ℓ)) = (fun i => (u₁ i : ZMod ℓ)) + (fun i => (v₁ i : ZMod ℓ)) := by
        ext i; simp
      rw [this]; exact Δ.add_mem hu₁ hv₁
    · have : (fun i => ((u₂ + v₂) i : ZMod ℓ)) = (fun i => (u₂ i : ZMod ℓ)) + (fun i => (v₂ i : ZMod ℓ)) := by
        ext i; simp
      rw [this]; exact Δ.add_mem hu₂ hv₂
    · ext i; change p.1 i + q.1 i = _; rw [hp1, hq1]; simp [mul_add]
    · ext i; change p.2 i + q.2 i = _; rw [hp2, hq2]; simp [mul_add]
  zero_mem' := ⟨0, 0,
    by have : (fun i : Fin n => ((0 : Fin n → ℤ) i : ZMod ℓ)) = 0 := by ext i; simp
       rw [this]; exact Δ.zero_mem,
    by have : (fun i : Fin n => ((0 : Fin n → ℤ) i : ZMod ℓ)) = 0 := by ext i; simp
       rw [this]; exact Δ.zero_mem,
    by ext i; simp, by ext i; simp⟩
  smul_mem' := by
    rintro c p ⟨u₁, u₂, hu₁, hu₂, hp1, hp2⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    refine ⟨k • u₁, k • u₂, ?_, ?_, ?_, ?_⟩
    · have : (fun i => ((k • u₁) i : ZMod ℓ)) = (k : ZMod ℓ) • (fun i => (u₁ i : ZMod ℓ)) := by
        ext i; simp
      rw [this]; exact Δ.smul_mem (k : ZMod ℓ) hu₁
    · have : (fun i => ((k • u₂) i : ZMod ℓ)) = (k : ZMod ℓ) • (fun i => (u₂ i : ZMod ℓ)) := by
        ext i; simp
      rw [this]; exact Δ.smul_mem (k : ZMod ℓ) hu₂
    · ext i; change (k : ZMod (2 ^ (a + b) * ℓ)) * p.1 i = _; rw [hp1]; simp [mul_left_comm]
    · ext i; change (k : ZMod (2 ^ (a + b) * ℓ)) * p.2 i = _; rw [hp2]; simp [mul_left_comm]

/-- Doubled scaled image of two copies of `W_Z` in `(Λ / N Λ)^2` (`N = 2^{a + b} ℓ`) via
multiplication by `2^{a + b - s} ℓ` (giving an embedding of `(W_Z / 2^s W_Z)^2` in the intended
direct-summand range `s ≤ a + b`). -/
def embedDoubledModTwoPow {n : ℕ} (a b s ℓ : ℕ)
    (W_Z : Submodule ℤ (Fin n → ℤ)) :
    Submodule (ZMod (2 ^ (a + b) * ℓ))
      ((Fin n → ZMod (2 ^ (a + b) * ℓ)) × (Fin n → ZMod (2 ^ (a + b) * ℓ))) where
  carrier := {p | ∃ v₁ v₂ : W_Z,
    p.1 = (fun i => ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod (2 ^ (a + b) * ℓ)) * (v₁.1 i : ZMod (2 ^ (a + b) * ℓ))) ∧
    p.2 = (fun i => ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod (2 ^ (a + b) * ℓ)) * (v₂.1 i : ZMod (2 ^ (a + b) * ℓ)))}
  add_mem' := by
    rintro p q ⟨v₁, v₂, hp1, hp2⟩ ⟨w₁, w₂, hq1, hq2⟩
    refine ⟨v₁ + w₁, v₂ + w₂, ?_, ?_⟩
    · ext i; change p.1 i + q.1 i = _; rw [hp1, hq1]; simp [mul_add]
    · ext i; change p.2 i + q.2 i = _; rw [hp2, hq2]; simp [mul_add]
  zero_mem' := ⟨0, 0, by ext i; simp, by ext i; simp⟩
  smul_mem' := by
    rintro c p ⟨v₁, v₂, hp1, hp2⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    refine ⟨k • v₁, k • v₂, ?_, ?_⟩
    · ext i; change (k : ZMod (2 ^ (a + b) * ℓ)) * p.1 i = _; rw [hp1]; simp [mul_left_comm]
    · ext i; change (k : ZMod (2 ^ (a + b) * ℓ)) * p.2 i = _; rw [hp2]; simp [mul_left_comm]

/-- Doubled scaled image of the dyadic translate `trans(W_Z)` in `(Λ / N Λ)^2`
(`N = 2^{a + b} ℓ`) via multiplication by `2^{a + b - s} ℓ` (giving an embedding of the
translated `2^s`-torsion quotient in the intended direct-summand range `s ≤ a + b`). -/
def embedDoubledModTwoPowTranslated {n : ℕ} (a b s ℓ : ℕ)
    (trans : (Fin n → ZMod (2 ^ (a + b))) ≃ₗ[ZMod (2 ^ (a + b))] (Fin n → ZMod (2 ^ (a + b))))
    (W_Z : Submodule ℤ (Fin n → ℤ)) :
    Submodule (ZMod (2 ^ (a + b) * ℓ))
      ((Fin n → ZMod (2 ^ (a + b) * ℓ)) × (Fin n → ZMod (2 ^ (a + b) * ℓ))) where
  carrier := {p | ∃ (v₁ v₂ : W_Z) (w₁ w₂ : Fin n → ℤ),
    (∀ i, (w₁ i : ZMod (2 ^ (a + b))) = trans (fun j => (v₁.1 j : ZMod (2 ^ (a + b)))) i) ∧
    (∀ i, (w₂ i : ZMod (2 ^ (a + b))) = trans (fun j => (v₂.1 j : ZMod (2 ^ (a + b)))) i) ∧
    p.1 = (fun i => ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod (2 ^ (a + b) * ℓ)) * (w₁ i : ZMod (2 ^ (a + b) * ℓ))) ∧
    p.2 = (fun i => ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod (2 ^ (a + b) * ℓ)) * (w₂ i : ZMod (2 ^ (a + b) * ℓ)))}
  add_mem' := by
    rintro p q ⟨v₁, v₂, w₁, w₂, hw₁, hw₂, hp1, hp2⟩ ⟨v₁', v₂', w₁', w₂', hw₁', hw₂', hq1, hq2⟩
    refine ⟨v₁ + v₁', v₂ + v₂', w₁ + w₁', w₂ + w₂', fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have hcast : (fun j => ((v₁ + v₁').1 j : ZMod (2 ^ (a + b)))) =
          (fun j => (v₁.1 j : ZMod (2 ^ (a + b)))) + (fun j => (v₁'.1 j : ZMod (2 ^ (a + b)))) := by
        ext j; simp
      rw [hcast, map_add]; simp [hw₁ i, hw₁' i]
    · have hcast : (fun j => ((v₂ + v₂').1 j : ZMod (2 ^ (a + b)))) =
          (fun j => (v₂.1 j : ZMod (2 ^ (a + b)))) + (fun j => (v₂'.1 j : ZMod (2 ^ (a + b)))) := by
        ext j; simp
      rw [hcast, map_add]; simp [hw₂ i, hw₂' i]
    · ext i; change p.1 i + q.1 i = _; rw [hp1, hq1]; simp [mul_add]
    · ext i; change p.2 i + q.2 i = _; rw [hp2, hq2]; simp [mul_add]
  zero_mem' := ⟨0, 0, 0, 0,
    fun i => by
      have : (fun j : Fin n => ((0 : W_Z).1 j : ZMod (2 ^ (a + b)))) = 0 := by ext j; simp
      rw [this, map_zero]; simp,
    fun i => by
      have : (fun j : Fin n => ((0 : W_Z).1 j : ZMod (2 ^ (a + b)))) = 0 := by ext j; simp
      rw [this, map_zero]; simp,
    by ext i; simp, by ext i; simp⟩
  smul_mem' := by
    rintro c p ⟨v₁, v₂, w₁, w₂, hw₁, hw₂, hp1, hp2⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    refine ⟨k • v₁, k • v₂, k • w₁, k • w₂, fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have hcast : (fun j => ((k • v₁).1 j : ZMod (2 ^ (a + b)))) =
          (k : ZMod (2 ^ (a + b))) • (fun j => (v₁.1 j : ZMod (2 ^ (a + b)))) := by
        ext j; simp
      rw [hcast, map_smul]; simp [hw₁ i]
    · have hcast : (fun j => ((k • v₂).1 j : ZMod (2 ^ (a + b)))) =
          (k : ZMod (2 ^ (a + b))) • (fun j => (v₂.1 j : ZMod (2 ^ (a + b)))) := by
        ext j; simp
      rw [hcast, map_smul]; simp [hw₂ i]
    · ext i; change (k : ZMod (2 ^ (a + b) * ℓ)) * p.1 i = _; rw [hp1]; simp [mul_left_comm]
    · ext i; change (k : ZMod (2 ^ (a + b) * ℓ)) * p.2 i = _; rw [hp2]; simp [mul_left_comm]

/-- Pullback of a subgroup `S ≤ (Λ / N Λ)^2` along the cleared integral presentation
`q : T_1_Z → Λ` to a subgroup of `(Λ_seed / N Λ_seed)^2`. -/
def liftSubgroupToSeed {n d' : ℕ} (T1_Z : Submodule ℤ (Fin d' → ℤ))
    (q : T1_Z →ₗ[ℤ] (Fin n → ℤ)) (N : ℕ)
    (S : Submodule (ZMod N) ((Fin n → ZMod N) × (Fin n → ZMod N))) :
    Submodule (ZMod N) ((Fin d' → ZMod N) × (Fin d' → ZMod N)) where
  carrier := {p | ∃ u₁ u₂ : T1_Z,
    p.1 = (fun i => (u₁.1 i : ZMod N)) ∧
    p.2 = (fun i => (u₂.1 i : ZMod N)) ∧
    ((fun j => (q u₁ j : ZMod N)), (fun j => (q u₂ j : ZMod N))) ∈ S}
  add_mem' := by
    rintro p r ⟨u₁, u₂, hp1, hp2, hpS⟩ ⟨v₁, v₂, hr1, hr2, hrS⟩
    refine ⟨u₁ + v₁, u₂ + v₂, ?_, ?_, ?_⟩
    · ext i; change p.1 i + r.1 i = _; rw [hp1, hr1]; simp
    · ext i; change p.2 i + r.2 i = _; rw [hp2, hr2]; simp
    · have hpair : ((fun j => (q (u₁ + v₁) j : ZMod N)), (fun j => (q (u₂ + v₂) j : ZMod N))) =
          ((fun j => (q u₁ j : ZMod N)), (fun j => (q u₂ j : ZMod N))) +
          ((fun j => (q v₁ j : ZMod N)), (fun j => (q v₂ j : ZMod N))) := by
        ext j <;> simp [map_add]
      rw [hpair]; exact S.add_mem hpS hrS
  zero_mem' := ⟨0, 0, by ext i; simp, by ext i; simp, by
    have : ((fun j => (q 0 j : ZMod N)), (fun j => (q 0 j : ZMod N))) = 0 := by ext j <;> simp
    rw [this]; exact S.zero_mem⟩
  smul_mem' := by
    rintro c p ⟨u₁, u₂, hp1, hp2, hpS⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    refine ⟨k • u₁, k • u₂, ?_, ?_, ?_⟩
    · ext i; change (k : ZMod N) * p.1 i = _; rw [hp1]; simp
    · ext i; change (k : ZMod N) * p.2 i = _; rw [hp2]; simp
    · have hpair : ((fun j => (q (k • u₁) j : ZMod N)), (fun j => (q (k • u₂) j : ZMod N))) =
          (k : ZMod N) • ((fun j => (q u₁ j : ZMod N)), (fun j => (q u₂ j : ZMod N))) := by
        ext j <;> simp
      rw [hpair]; exact S.smul_mem (k : ZMod N) hpS

/-- Direct-summand unimodular basis predicate with explicit coordinate projection `proj`. -/
def IsDirectSummandBasis {n e : ℕ} (W_Z : Submodule ℤ (Fin n → ℤ))
    (col : Fin e → Fin n → ℤ) (proj : (Fin n → ℤ) →ₗ[ℤ] (Fin e → ℤ)) : Prop :=
  W_Z = Submodule.span ℤ (Set.range col) ∧
  ∀ j k : Fin e, proj (col j) k = if j = k then 1 else 0

/-- Diagonal doubled-wire automorphism induced by a `ZMod N`-linear automorphism `g`. -/
def wireProdEquiv {n N : ℕ}
    (g : (Fin n → ZMod N) ≃ₗ[ZMod N] (Fin n → ZMod N)) :
    ((Fin n → ZMod N) × (Fin n → ZMod N)) ≃ₗ[ZMod N] ((Fin n → ZMod N) × (Fin n → ZMod N)) :=
  LinearEquiv.prodCongr g g

/-- Reduction modulo `N` of an integral automorphism `T : ℤ^{d'} ≃ₗ ℤ^{d'}`. -/
def monodromyMod {d' : ℕ} (T : (Fin d' → ℤ) ≃ₗ[ℤ] (Fin d' → ℤ)) (N : ℕ) :
    (Fin d' → ZMod N) →ₗ[ZMod N] (Fin d' → ZMod N) where
  toFun v i := ∑ j : Fin d', (T (Pi.single j 1) i : ZMod N) * v j
  map_add' u v := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    change ∑ j, (T (Pi.single j 1) i : ZMod N) * (c * v j) =
      c * ∑ j, (T (Pi.single j 1) i : ZMod N) * v j
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

/-- Admissible pure-seed subgroup instruction on `(Λ_seed / N Λ_seed)^2`: contained in
`(T_1 / N T_1)^2`, containing `(T_0 / N T_0)^2`, and invariant under `monodromyMod T N`. -/
def IsAdmissibleSeedSubgroup {d' : ℕ} (T0_Z T1_Z : Submodule ℤ (Fin d' → ℤ))
    (T : (Fin d' → ℤ) ≃ₗ[ℤ] (Fin d' → ℤ)) (N : ℕ)
    (S : Submodule (ZMod N) ((Fin d' → ZMod N) × (Fin d' → ZMod N))) : Prop :=
  (∀ p ∈ S, (∃ u₁ ∈ T1_Z, ∀ i, (u₁ i : ZMod N) = p.1 i) ∧
            (∃ u₂ ∈ T1_Z, ∀ i, (u₂ i : ZMod N) = p.2 i)) ∧
  (∀ u₁ ∈ T0_Z, ∀ u₂ ∈ T0_Z,
    ((fun i => (u₁ i : ZMod N)), (fun i => (u₂ i : ZMod N))) ∈ S) ∧
  (∀ p ∈ S, (monodromyMod T N p.1, monodromyMod T N p.2) ∈ S)

/-- Fixed pure-seed variation inputs presenting `Y = T_1 / T_0` before choosing `ν` or a sequence:
monodromy-invariant saturated chain `T_0_Z ≤ T_1_Z ≤ ℤ^{d'}`, cleared presentation `q_seed`,
concrete Galois wire transport `packetAction`, ultrafilter normalized size `seedTransportedSize`
(interpreted relative to the lower chain at each marking), pure-seed concentration/selection
on admissible monodromy-invariant chain subgroups, and the three general wire-size laws. -/
structure PureSeedModel (Y : AffineCohomologySetup) where
  B_threshold : ℝ
  d' : ℕ
  T0_Z : Submodule ℤ (Fin d' → ℤ)
  T1_Z : Submodule ℤ (Fin d' → ℤ)
  T0_le_T1 : T0_Z ≤ T1_Z
  T0_saturated : ∀ (k : ℕ), 0 < k → ∀ v : Fin d' → ℤ, k • v ∈ T0_Z → v ∈ T0_Z
  T1_saturated : ∀ (k : ℕ), 0 < k → ∀ v : Fin d' → ℤ, k • v ∈ T1_Z → v ∈ T1_Z
  monodromy : (Fin d' → ℤ) ≃ₗ[ℤ] (Fin d' → ℤ)
  monodromy_preserves_T1 : ∀ v ∈ T1_Z, monodromy v ∈ T1_Z
  monodromy_trivial_quot : ∀ v : T1_Z, monodromy v.1 - v.1 ∈ T0_Z
  q_seed : T1_Z →ₗ[ℤ] (Fin Y.n → ℤ)
  q_seed_ker_iff : ∀ v : T1_Z, q_seed v = 0 ↔ v.1 ∈ T0_Z
  c_seed : ℕ
  hc_seed_pos : 0 < c_seed
  q_seed_coker : ∀ w : Fin Y.n → ℤ, (c_seed : ℤ) • w ∈ LinearMap.range q_seed
  packetAction : ∀ (seq : TwoPrimeSequence Y) (t : ℕ), seq.Embedding t →
    (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ≃ₗ[ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)]
      (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
  FlagState : ∀ (seq : TwoPrimeSequence Y), (∀ t, seq.Embedding t) → Type
  seedTransportedSize : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t),
    FlagState seq emb →
    (∀ t : ℕ, Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
      ((Fin d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
        (Fin d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)))) → ℝ
  seedTransportedSize_congr_eventually :
    ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t) (st : FlagState seq emb)
      (S₁ S₂ : ∀ t : ℕ, Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
        ((Fin d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
          (Fin d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)))),
      (∀ᶠ t in Filter.atTop, S₁ t = S₂ t) →
      seedTransportedSize seq emb st S₁ = seedTransportedSize seq emb st S₂
  ColumnArrow : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t),
    FlagState seq emb → Prop
  columnArrow_of_moving : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t)
    (st : FlagState seq emb),
    B_threshold ≤ seq.B_minus → B_threshold ≤ seq.B_plus →
    (∀ i : Fin Y.n, ∀ k : ℝ, 1 < k → movingFrameFactor k (Y.wt i) (Y.w : ℤ) ≤ 1) →
    ColumnArrow seq emb st
  ColumnMarkerReading : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t),
    FlagState seq emb → (lowerBinaryCut : ℝ) → (rightEndpoint : ℝ) → Prop
  columnMarkerReading_of_caps : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t)
    (st : FlagState seq emb),
    B_threshold ≤ seq.B_minus → B_threshold ≤ seq.B_plus →
    Filter.Tendsto
      (fun t => ((seq.b t : ℝ) * Real.log 2 + Real.log (seq.ℓ t : ℝ)) / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds (seq.B_plus + 1 / seq.ν)) →
    ColumnMarkerReading seq emb st ((Y.w : ℝ) / 2) (seq.B_plus + 1 / seq.ν)
  RowArrow : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t),
    FlagState seq emb → Prop
  rowArrow_of_moving : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t)
    (st : FlagState seq emb),
    B_threshold ≤ seq.B_minus → B_threshold ≤ seq.B_plus →
    (∀ i : Fin Y.n, ∀ k : ℝ, 1 < k → movingFrameFactor k 0 (Y.wt i) ≤ 1) →
    RowArrow seq emb st
  RowTargetCold : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t),
    FlagState seq emb → (ℕ → ℕ) → Prop
  rowTargetCold_of_eventually_lt_one : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t)
    (st : FlagState seq emb) (s : ℕ → ℕ),
    B_threshold ≤ seq.B_minus →
    (∃ c : ℝ, c < 1 ∧ ∀ᶠ t in Filter.atTop,
      (s t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ) ≤ c) →
    RowTargetCold seq emb st s
  pure_seed_selection :
    ∀ (seq : TwoPrimeSequence Y) (L : ℕ)
      (tests : Fin L → ∀ t : ℕ, Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
        ((Fin d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
          (Fin d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)))),
      (∀ (j : Fin L) (t : ℕ),
        IsAdmissibleSeedSubgroup T0_Z T1_Z monodromy (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (tests j t)) →
      B_threshold ≤ seq.B_minus → B_threshold ≤ seq.B_plus →
      Filter.Tendsto
        (fun t => Real.log ((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℝ) / Real.log (seq.kNat t : ℝ))
        Filter.atTop (nhds (seq.B_minus + seq.B_plus + 1 / seq.ν)) →
      Filter.Tendsto
        (fun t => ((seq.b t : ℝ) * Real.log 2 + Real.log (seq.ℓ t : ℝ)) / Real.log (seq.kNat t : ℝ))
        Filter.atTop (nhds (seq.B_plus + 1 / seq.ν)) →
      (∀ᶠ t in Filter.atTop,
        (1 + Real.log (seq.kNat t : ℝ)) / seq.δ t ≤ ((seq.kNat t : ℝ)) ^ (1 / 2 : ℝ)) →
      (∃ β_minus : ℝ, 3 / 4 < β_minus ∧ β_minus < 1 ∧
        Filter.Tendsto (fun t =>
          ((seq.kNat t : ℝ)) ^ (1 - β_minus) / seq.δ t *
            (((seq.kNat t : ℝ))⁻¹ + (1 + Real.log (seq.kNat t : ℝ)) * ((seq.kNat t : ℝ)) ^ (-β_minus)))
          Filter.atTop (nhds 0)) →
      ∃ (emb1 : ∀ t, seq.Embedding t) (emb2 : ∀ t, seq.Embedding t)
        (st1 : FlagState seq emb1) (st2 : FlagState seq emb2),
        (∀ t, emb1 t ∈ seq.packet1 t) ∧ (∀ t, emb2 t ∈ seq.packet2 t) ∧
        ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (u ξ : ℝ), 1 ≤ u → 0 < ξ →
          ∀ j : Fin L,
            |seedTransportedSize seq emb1 st1 (tests j) - seedTransportedSize seq emb2 st2 (tests j)| ≤
              C₀ * (1 / u + ξ)
  hot_upper_bound_dyadic :
    ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t) (st : FlagState seq emb)
      (A B : ∀ t : ℕ, Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
        ((Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
          (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))))
      (H : ℝ),
      (∀ t, A t ≤ B t) →
      (∀ᶠ t in Filter.atTop, ∀ p, (seq.ℓ t : ℤ) • p = 0 → (p ∈ A t ↔ p ∈ B t)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in Filter.atTop,
        Real.log ((Nat.card (B t) : ℝ) / (Nat.card (A t) : ℝ)) / Real.log (seq.kNat t : ℝ) ≤ H + ε) →
      seedTransportedSize seq emb st
        (fun t => liftSubgroupToSeed T1_Z q_seed (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (B t)) -
      seedTransportedSize seq emb st
        (fun t => liftSubgroupToSeed T1_Z q_seed (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (A t)) ≤ H
  reference_hot_quotient_of_box_separation :
    ∀ (seq : TwoPrimeSequence Y) (e : ℕ) (c θ : ℝ)
      (Δ_seq : ∀ t, Submodule (ZMod (seq.ℓ t)) (Fin Y.n → ZMod (seq.ℓ t)))
      (W_Z : ℕ → Submodule ℤ (Fin Y.n → ℤ))
      (col : ℕ → Fin e → Fin Y.n → ℤ)
      (proj : ℕ → (Fin Y.n → ℤ) →ₗ[ℤ] (Fin e → ℤ))
      (s : ℕ → ℕ),
      1 ≤ e → e ≤ Y.n → 0 < c → 0 < θ →
      seq.ν * (seq.B_minus + (Y.w : ℝ) / 2) < c / 2 →
      (Y.w : ℝ) / 2 < seq.B_plus →
      (∀ t, IsDirectSummandBasis (W_Z t) (col t) (proj t)) →
      (∀ t, ∀ v ∈ Δ_seq t, ∃ w ∈ W_Z t, ∀ i : Fin Y.n, (w i : ZMod (seq.ℓ t)) = v i) →
      (∀ j : Fin e, Filter.Tendsto
        (fun t => Real.log ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) / Real.log (seq.ℓ t : ℝ))
        Filter.atTop (nhds 0)) →
      Filter.Tendsto (fun t => (s t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ))
        Filter.atTop (nhds θ) →
      (∀ᶠ t in Filter.atTop, s t < seq.a t) →
      (∀ᶠ t in Filter.atTop, ∀ r_W : Fin e → ℤ,
        r_W ≠ 0 →
        (∀ w ∈ W_Z t, (fun i : Fin Y.n => (w i : ZMod (seq.ℓ t))) ∈ Δ_seq t →
          ∑ j : Fin e, (r_W j : ZMod (seq.ℓ t)) * (proj t w j : ZMod (seq.ℓ t)) = 0) →
        ((seq.ℓ t : ℝ)) ^ c < (intSupNorm r_W : ℝ)) →
      let S₁ := fun t => embedDoubledModEll (seq.a t) (seq.b t) (seq.ℓ t) (Δ_seq t)
      let J := fun t => embedDoubledModTwoPow (seq.a t) (seq.b t) (s t) (seq.ℓ t) (W_Z t)
      ∀ (emb1 : ∀ t, seq.Embedding t) (st1 : FlagState seq emb1),
        (∀ t, (S₁ t).map (wireProdEquiv (packetAction seq t (emb1 t))).toLinearMap = S₁ t) →
        (∀ t, (J t).map (wireProdEquiv (packetAction seq t (emb1 t))).toLinearMap = J t) →
        ColumnArrow seq emb1 st1 →
        ColumnMarkerReading seq emb1 st1 ((Y.w : ℝ) / 2) (seq.B_plus + 1 / seq.ν) →
        seedTransportedSize seq emb1 st1
          (fun t => liftSubgroupToSeed T1_Z q_seed (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (S₁ t ⊔ J t)) -
        seedTransportedSize seq emb1 st1
          (fun t => liftSubgroupToSeed T1_Z q_seed (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (S₁ t)) =
          2 * (e : ℝ) * θ
  cold_row_image_vanishing :
    ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t) (st : FlagState seq emb)
      (A B : ∀ t : ℕ, Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
        ((Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
          (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))))
      (row : Fin Y.n → ℤ) (s : ℕ → ℕ),
      (∀ t, A t ≤ B t) →
      RowArrow seq emb st →
      RowTargetCold seq emb st s →
      (∀ᶠ t in Filter.atTop,
        let A' := (A t).map (wireProdEquiv (packetAction seq t (emb t))).toLinearMap
        let B' := (B t).map (wireProdEquiv (packetAction seq t (emb t))).toLinearMap
        (∀ p ∈ B',
          (∑ i : Fin Y.n, (row i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * p.1 i = 0 ∧
           ∑ i : Fin Y.n, (row i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * p.2 i = 0) ↔
          p ∈ A') ∧
        (∀ p ∈ B',
          ((2 ^ (s t) : ℕ) : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) *
            (∑ i : Fin Y.n, (row i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * p.1 i) = 0 ∧
          ((2 ^ (s t) : ℕ) : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) *
            (∑ i : Fin Y.n, (row i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * p.2 i) = 0)) →
      seedTransportedSize seq emb st
        (fun t => liftSubgroupToSeed T1_Z q_seed (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (B t)) -
      seedTransportedSize seq emb st
        (fun t => liftSubgroupToSeed T1_Z q_seed (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (A t)) ≤ 0

/-- Container-descent and doubled-wire inputs on `Y` feeding the internal one-row kernel test
(Lemma 2.3): mod-`ℓ` action `rhoMod`, char-`0` dyadic action `rho2` and mod-`2^k` reduction
`rho2Mod`, finite-extension span persistence, minimal-dimension container descent with
low-valuation translate, and doubled wire packet construction. -/
structure OneRowKernelInputs (Y : AffineCohomologySetup) where
  seed : PureSeedModel Y
  row : Fin Y.n → ℤ
  Gal : Type
  [instGroupGal : Group Gal]
  rhoMod : ∀ ℓ : ℕ, Gal →* ((Fin Y.n → ZMod ℓ) ≃ₗ[ZMod ℓ] (Fin Y.n → ZMod ℓ))
  K2 : Type
  [instFieldK2 : Field K2]
  [instCharZeroK2 : CharZero K2]
  Gal2 : Type
  [instGroupGal2 : Group Gal2]
  rho2 : Gal2 →* ((Fin Y.n → K2) ≃ₗ[K2] (Fin Y.n → K2))
  rho2Mod : ∀ k : ℕ, Gal2 →* ((Fin Y.n → ZMod (2 ^ k)) ≃ₗ[ZMod (2 ^ k)] (Fin Y.n → ZMod (2 ^ k)))
  dyadic_span_persists : ∀ (H : Subgroup Gal2), 0 < H.index →
    ∀ v : Fin Y.n → K2,
      (∀ γ : H, ∑ i : Fin Y.n, (row i : K2) * (rho2 γ.1 v) i = 0) →
      ∀ γ : Gal2, ∑ i : Fin Y.n, (row i : K2) * (rho2 γ v) i = 0
  minimal_container_descent :
    ∀ (ℓ : ℕ → ℕ), (∀ t, Nat.Prime (ℓ t)) →
      Filter.Tendsto (fun t => (ℓ t : ℝ)) Filter.atTop Filter.atTop →
      ∀ (Δ : ∀ t, Submodule (ZMod (ℓ t)) (Fin Y.n → ZMod (ℓ t))),
        (∀ t (γ : Gal), ∀ v ∈ Δ t, rhoMod (ℓ t) γ v ∈ Δ t) →
        (∀ t, ∀ v ∈ Δ t, ∑ i : Fin Y.n, (row i : ZMod (ℓ t)) * v i = 0) →
        (∀ t, ¬ ∀ v ∈ Δ t, ∃ u : Fin Y.n → ℤ,
          (∀ γ : Gal2, ∑ i : Fin Y.n, (row i : K2) * (rho2 γ (fun j => (u j : K2))) i = 0) ∧
          ∀ i, (u i : ZMod (ℓ t)) = v i) →
      ∃ (φ : ℕ → ℕ) (e : ℕ) (c : ℝ)
        (W_Z : ℕ → Submodule ℤ (Fin Y.n → ℤ))
        (col : ℕ → Fin e → Fin Y.n → ℤ)
        (proj : ℕ → (Fin Y.n → ℤ) →ₗ[ℤ] (Fin e → ℤ))
        (γ : ℕ → Gal2) (t_val : ℕ → ℕ),
        StrictMono φ ∧ 1 ≤ e ∧ e ≤ Y.n ∧ 0 < c ∧
        (∀ t, IsDirectSummandBasis (W_Z t) (col t) (proj t)) ∧
        (∀ t, ∀ v ∈ Δ (φ t), ∃ w ∈ W_Z t, ∀ i : Fin Y.n, (w i : ZMod (ℓ (φ t))) = v i) ∧
        (∀ j : Fin e, Filter.Tendsto
          (fun t => Real.log ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) / Real.log (ℓ (φ t) : ℝ))
          Filter.atTop (nhds 0)) ∧
        (∀ᶠ t in Filter.atTop, ∀ r_W : Fin e → ℤ,
          r_W ≠ 0 →
          (∀ w ∈ W_Z t, (fun i : Fin Y.n => (w i : ZMod (ℓ (φ t)))) ∈ Δ (φ t) →
            ∑ j : Fin e, (r_W j : ZMod (ℓ (φ t))) * (proj t w j : ZMod (ℓ (φ t))) = 0) →
          ((ℓ (φ t) : ℝ)) ^ c < (intSupNorm r_W : ℝ)) ∧
        Filter.Tendsto (fun t => (t_val t : ℝ) / Real.log (ℓ (φ t) : ℝ))
          Filter.atTop (nhds 0) ∧
        (∀ᶠ t in Filter.atTop, ∀ k : ℕ, t_val t < k →
          ∃ (j₀ : Fin e) (m : ℕ) (u : (ZMod (2 ^ k))ˣ), m ≤ t_val t ∧
            ∑ i : Fin Y.n, (row i : ZMod (2 ^ k)) *
              (rho2Mod k (γ t) (fun r => (col t j₀ r : ZMod (2 ^ k)))) i =
              ((2 ^ m : ℕ) : ZMod (2 ^ k)) * (u : ZMod (2 ^ k)))
  build_wire_sequence :
    ∀ (ℓ : ℕ → ℕ), (∀ t, Nat.Prime (ℓ t)) →
      Filter.Tendsto (fun t => (ℓ t : ℝ)) Filter.atTop Filter.atTop →
      ∀ (Δ : ∀ t, Submodule (ZMod (ℓ t)) (Fin Y.n → ZMod (ℓ t))),
        (∀ t (γ : Gal), ∀ v ∈ Δ t, rhoMod (ℓ t) γ v ∈ Δ t) →
        (∀ t, ∀ v ∈ Δ t, ∑ i : Fin Y.n, (row i : ZMod (ℓ t)) * v i = 0) →
        (∀ t, ¬ ∀ v ∈ Δ t, ∃ u : Fin Y.n → ℤ,
          (∀ γ : Gal2, ∑ i : Fin Y.n, (row i : K2) * (rho2 γ (fun j => (u j : K2))) i = 0) ∧
          ∀ i, (u i : ZMod (ℓ t)) = v i) →
        ∀ (φ : ℕ → ℕ) (e : ℕ) (c : ℝ)
          (W_Z : ℕ → Submodule ℤ (Fin Y.n → ℤ))
          (col : ℕ → Fin e → Fin Y.n → ℤ)
          (proj : ℕ → (Fin Y.n → ℤ) →ₗ[ℤ] (Fin e → ℤ))
          (γ : ℕ → Gal2),
          StrictMono φ → 1 ≤ e → e ≤ Y.n → 0 < c →
          (∀ t, IsDirectSummandBasis (W_Z t) (col t) (proj t)) →
          ∀ (B_minus B_plus ν θ : ℝ),
            seed.B_threshold ≤ B_minus → 0 < B_minus →
            seed.B_threshold ≤ B_plus → (Y.w : ℝ) / 2 < B_plus →
            0 < ν → ν * (B_minus + (Y.w : ℝ) / 2) < c / 2 →
            0 < θ → θ < 1 / (4 * (Y.n : ℝ) ^ 2) → θ < B_minus →
            ∃ (seq : TwoPrimeSequence Y) (hℓ_eq : seq.ℓ = ℓ ∘ φ),
              seq.ν = ν ∧ seq.B_minus = B_minus ∧ seq.B_plus = B_plus ∧
              let s : ℕ → ℕ := fun t => Nat.floor (θ * Real.log (seq.kNat t : ℝ) / Real.log 2)
              let Δ_seq : ∀ t, Submodule (ZMod (seq.ℓ t)) (Fin Y.n → ZMod (seq.ℓ t)) :=
                fun t => (congrFun hℓ_eq t).symm ▸ Δ (φ t)
              let S₁ := fun t => embedDoubledModEll (seq.a t) (seq.b t) (seq.ℓ t) (Δ_seq t)
              let J := fun t => embedDoubledModTwoPow (seq.a t) (seq.b t) (s t) (seq.ℓ t) (W_Z t)
              (∀ t, seq.subgroups t 1 = S₁ t) ∧
              (∀ t, seq.subgroups t 0 = S₁ t ⊔ J t) ∧
              (∀ t, ∀ e₁ ∈ seq.packet1 t,
                (S₁ t).map (wireProdEquiv (seed.packetAction seq t e₁)).toLinearMap = S₁ t ∧
                (J t).map (wireProdEquiv (seed.packetAction seq t e₁)).toLinearMap = J t) ∧
              (∀ t, ∀ e₂ ∈ seq.packet2 t,
                (S₁ t).map (wireProdEquiv (seed.packetAction seq t e₂)).toLinearMap = S₁ t ∧
                (J t).map (wireProdEquiv (seed.packetAction seq t e₂)).toLinearMap =
                  embedDoubledModTwoPowTranslated (seq.a t) (seq.b t) (s t) (seq.ℓ t)
                    (rho2Mod (seq.a t + seq.b t) (γ t)) (W_Z t))

attribute [instance] OneRowKernelInputs.instGroupGal OneRowKernelInputs.instFieldK2
  OneRowKernelInputs.instCharZeroK2 OneRowKernelInputs.instGroupGal2

/-- Explicit external and geometric realization inputs for Proposition 2.1 (`prop:residual`) at
fixed matrix dimension `n` and degree `D`: identity-pair membership and reversed second-coordinate
multiplication on `redImage ℓ` (mutual inverses are not separately enforced formally and belong to
the paper's application), local integral rings `R_loc ℓ` (`ℤ_ℓ`) embedding injectively into
`K_loc ℓ` (`ℚ_ℓ`) with residue map `toRes ℓ` and base-change vanishing on `G_loc_pts ℓ`, equalized
smooth affine `6q`-fold presentation (`sublatticeA`, `psi`, finite cokernel `cokerBound`), mod-`ℓ`
equivariance of `psi`, and `K2`-valued dyadic row evaluation with Zariski density of the dyadic
orbit. -/
structure ResidualDegreeInputs (n D : ℕ)
    (Gpts : Set (Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ))
    (redImage : ∀ ℓ : ℕ, Set (Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ))) where
  redImage_one : ∀ ℓ : ℕ, Nat.Prime ℓ →
    ((1 : Matrix (Fin n) (Fin n) (ZMod ℓ)), (1 : Matrix (Fin n) (Fin n) (ZMod ℓ))) ∈ redImage ℓ
  redImage_mul : ∀ ℓ : ℕ, Nat.Prime ℓ →
    ∀ p q : Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ),
      p ∈ redImage ℓ → q ∈ redImage ℓ → (p.1 * q.1, q.2 * p.2) ∈ redImage ℓ
  R_loc : ℕ → Type
  [instCommRingRloc : ∀ ℓ, CommRing (R_loc ℓ)]
  K_loc : ℕ → Type
  [instFieldKloc : ∀ ℓ, Field (K_loc ℓ)]
  [instCharZeroKloc : ∀ ℓ, CharZero (K_loc ℓ)]
  toFrac : ∀ ℓ : ℕ, R_loc ℓ →+* K_loc ℓ
  toFrac_injective : ∀ ℓ : ℕ, Function.Injective (toFrac ℓ)
  toRes : ∀ ℓ : ℕ, R_loc ℓ →+* ZMod ℓ
  G_loc_pts : ∀ ℓ : ℕ, Set (Matrix (Fin n) (Fin n) (K_loc ℓ) × Matrix (Fin n) (Fin n) (K_loc ℓ))
  integralEq_vanish_loc : ∀ (ℓ : ℕ), Nat.Prime ℓ →
    ∀ fZ : PolyDegLe ℤ n D, fZ ∈ integralEqSubmodule n D Gpts →
      ∀ p ∈ G_loc_pts ℓ,
        evalMatrixPair p.1 p.2 (MvPolynomial.map (Int.castRingHom (K_loc ℓ)) fZ.1) = 0
  redImage_local_lift : ∀ (ℓ : ℕ), Nat.Prime ℓ →
    ∀ q ∈ redImage ℓ,
      ∃ (gR gInvR : Matrix (Fin n) (Fin n) (R_loc ℓ)),
        (gR.map (toFrac ℓ), gInvR.map (toFrac ℓ)) ∈ G_loc_pts ℓ ∧
        gR.map (toRes ℓ) = q.1 ∧
        gInvR.map (toRes ℓ) = q.2
  numSummands : ℕ
  initDeg : Fin numSummands → ℕ
  initTwist : Fin numSummands → ℤ
  mkAffine : ∀ (q : ℕ),
    (∀ i : Fin numSummands,
      0 ≤ 2 * (4 * (q : ℤ) - initTwist i) - (6 * (q : ℤ) - (initDeg i : ℤ)) ∧
      0 ≤ (6 * (q : ℤ) - (initDeg i : ℤ)) - (4 * (q : ℤ) - initTwist i)) →
    AffineCohomologySetup
  mkAffine_dim : ∀ (q : ℕ) (hq : _), (mkAffine q hq).m = 6 * q
  mkRowInputs : ∀ (q : ℕ)
    (hq : ∀ i : Fin numSummands,
      0 ≤ 2 * (4 * (q : ℤ) - initTwist i) - (6 * (q : ℤ) - (initDeg i : ℤ)) ∧
      0 ≤ (6 * (q : ℤ) - (initDeg i : ℤ)) - (4 * (q : ℤ) - initTwist i)),
    OneRowKernelInputs (mkAffine q hq)
  sublatticeA : ∀ (q : ℕ) (hq : _), Submodule ℤ (Fin (mkAffine q hq).n → ℤ)
  sublatticeA_saturated : ∀ (q : ℕ) (hq : _) (k : ℕ), 0 < k →
    ∀ v : Fin (mkAffine q hq).n → ℤ, k • v ∈ sublatticeA q hq → v ∈ sublatticeA q hq
  psi : ∀ (q : ℕ) (hq : _), sublatticeA q hq →ₗ[ℤ] PolyDegLe ℤ n D
  cokerBound : ∀ (q : ℕ),
    (∀ i : Fin numSummands,
      0 ≤ 2 * (4 * (q : ℤ) - initTwist i) - (6 * (q : ℤ) - (initDeg i : ℤ)) ∧
      0 ≤ (6 * (q : ℤ) - (initDeg i : ℤ)) - (4 * (q : ℤ) - initTwist i)) → ℕ
  cokerBound_pos : ∀ (q : ℕ) (hq : _), 0 < cokerBound q hq
  psi_coker_annih : ∀ (q : ℕ) (hq : _) (f : PolyDegLe ℤ n D),
    (cokerBound q hq : ℤ) • f ∈ LinearMap.range (psi q hq)
  row_extends_eval : ∀ (q : ℕ) (hq : _) (v : sublatticeA q hq),
    ∑ i : Fin (mkAffine q hq).n, (mkRowInputs q hq).row i * v.1 i =
      evalIdentity n (psi q hq v).1
  spec_gal_to_redImage : ∀ (q : ℕ) (hq : _) (ℓ : ℕ), Nat.Prime ℓ →
    (mkRowInputs q hq).Gal → Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ)
  spec_gal_mem_redImage : ∀ (q : ℕ) (hq : _) (ℓ : ℕ) (hℓ : Nat.Prime ℓ)
    (γ : (mkRowInputs q hq).Gal),
    spec_gal_to_redImage q hq ℓ hℓ γ ∈ redImage ℓ
  spec_cyclotomic : ∀ (q : ℕ) (hq : _) (ℓ : ℕ), Nat.Prime ℓ →
    (mkRowInputs q hq).Gal → (ZMod ℓ)ˣ
  psi_mod_equivariant : ∀ (q : ℕ) (hq : _) (ℓ : ℕ) (hℓ : Nat.Prime ℓ)
    (γ : (mkRowInputs q hq).Gal) (v : sublatticeA q hq),
    ∃ v' : sublatticeA q hq,
      (∀ i, (v'.1 i : ZMod ℓ) = (mkRowInputs q hq).rhoMod ℓ γ (fun j => (v.1 j : ZMod ℓ)) i) ∧
      (reducePolyDegLe ℓ n D (psi q hq v')).1 =
        ((spec_cyclotomic q hq ℓ hℓ γ : ZMod ℓ)) •
          rightTranslatePoly
            (spec_gal_to_redImage q hq ℓ hℓ γ).1
            (spec_gal_to_redImage q hq ℓ hℓ γ).2
            (reducePolyDegLe ℓ n D (psi q hq v)).1
  dyadic_gal_matrix : ∀ (q : ℕ) (hq : _),
    (mkRowInputs q hq).Gal2 →
      Matrix (Fin n) (Fin n) (mkRowInputs q hq).K2 ×
      Matrix (Fin n) (Fin n) (mkRowInputs q hq).K2
  dyadic_cyclotomic : ∀ (q : ℕ) (hq : _),
    (mkRowInputs q hq).Gal2 → (mkRowInputs q hq).K2
  dyadic_cyclotomic_ne_zero : ∀ (q : ℕ) (hq : _) (γ : (mkRowInputs q hq).Gal2),
    dyadic_cyclotomic q hq γ ≠ 0
  dyadic_row_eval : ∀ (q : ℕ) (hq : _) (γ : (mkRowInputs q hq).Gal2) (v : sublatticeA q hq),
    ∑ i : Fin (mkAffine q hq).n,
      ((mkRowInputs q hq).row i : (mkRowInputs q hq).K2) *
        ((mkRowInputs q hq).rho2 γ (fun j => (v.1 j : (mkRowInputs q hq).K2))) i =
      dyadic_cyclotomic q hq γ *
        evalMatrixPair (dyadic_gal_matrix q hq γ).1 (dyadic_gal_matrix q hq γ).2
          (MvPolynomial.map (Int.castRingHom (mkRowInputs q hq).K2) (psi q hq v).1)
  dyadic_orbit_zariski_dense : ∀ (q : ℕ) (hq : _) (f : PolyDegLe ℤ n D),
    (∀ γ : (mkRowInputs q hq).Gal2,
      evalMatrixPair (dyadic_gal_matrix q hq γ).1 (dyadic_gal_matrix q hq γ).2
        (MvPolynomial.map (Int.castRingHom (mkRowInputs q hq).K2) f.1) = 0) →
    ∀ p ∈ Gpts, evalMatrixPair p.1 p.2 (MvPolynomial.map (Int.castRingHom ℚ) f.1) = 0

attribute [instance] ResidualDegreeInputs.instCommRingRloc
  ResidualDegreeInputs.instFieldKloc ResidualDegreeInputs.instCharZeroKloc

private def AffineCohomologySetup.toInternal (Y : AffineCohomologySetup) :
    MixedMumfordTate.AffineCohomologySetup where
  m := Y.m
  n := Y.n
  wt := Y.wt
  wt_lower := Y.wt_lower
  wt_upper := Y.wt_upper
  hodgeP := Y.hodgeP
  hodgeQ := Y.hodgeQ
  hodgeP_le := Y.hodgeP_le
  hodgeQ_le := Y.hodgeQ_le
  w := Y.w
  hw := Y.hw
  h := Y.h
  hh := Y.hh

private def TwoPrimeSequence.toInternal {Y : AffineCohomologySetup}
    (seq : TwoPrimeSequence Y) : MixedMumfordTate.TwoPrimeSequence Y.toInternal where
  ℓ := seq.ℓ
  ℓ_prime := seq.ℓ_prime
  ℓ_tendsto := seq.ℓ_tendsto
  ν := seq.ν
  hν := seq.hν
  kNat := seq.kNat
  hkNat_eq := seq.hkNat_eq
  hkNat_ge_two := seq.hkNat_ge_two
  a := seq.a
  b := seq.b
  B_minus := seq.B_minus
  B_plus := seq.B_plus
  a_tendsto := seq.a_tendsto
  b_tendsto := seq.b_tendsto
  subgroups := seq.subgroups
  Embedding := seq.Embedding
  instDecEqEmb := seq.instDecEqEmb
  absDeg := seq.absDeg
  habsDeg_pos := seq.habsDeg_pos
  packet1 := seq.packet1
  packet2 := seq.packet2
  hcard1_le := seq.hcard1_le
  hcard2_le := seq.hcard2_le
  δ := seq.δ
  hδ_pos := seq.hδ_pos
  hδ_le_p1 := seq.hδ_le_p1
  hδ_le_p2 := seq.hδ_le_p2
  ε := seq.ε
  hε := seq.hε
  hδ_lower := seq.hδ_lower

private def TwoPrimeSequence.ofInternal {Y : AffineCohomologySetup}
    (seq : MixedMumfordTate.TwoPrimeSequence Y.toInternal) : TwoPrimeSequence Y where
  ℓ := seq.ℓ
  ℓ_prime := seq.ℓ_prime
  ℓ_tendsto := seq.ℓ_tendsto
  ν := seq.ν
  hν := seq.hν
  kNat := seq.kNat
  hkNat_eq := seq.hkNat_eq
  hkNat_ge_two := seq.hkNat_ge_two
  a := seq.a
  b := seq.b
  B_minus := seq.B_minus
  B_plus := seq.B_plus
  a_tendsto := seq.a_tendsto
  b_tendsto := seq.b_tendsto
  subgroups := seq.subgroups
  Embedding := seq.Embedding
  instDecEqEmb := seq.instDecEqEmb
  absDeg := seq.absDeg
  habsDeg_pos := seq.habsDeg_pos
  packet1 := seq.packet1
  packet2 := seq.packet2
  hcard1_le := seq.hcard1_le
  hcard2_le := seq.hcard2_le
  δ := seq.δ
  hδ_pos := seq.hδ_pos
  hδ_le_p1 := seq.hδ_le_p1
  hδ_le_p2 := seq.hδ_le_p2
  ε := seq.ε
  hε := seq.hε
  hδ_lower := seq.hδ_lower

private def PureSeedModel.toInternal {Y : AffineCohomologySetup}
    (seed : PureSeedModel Y) : MixedMumfordTate.PureSeedModel Y.toInternal where
  B_threshold := seed.B_threshold
  d' := seed.d'
  T0_Z := seed.T0_Z
  T1_Z := seed.T1_Z
  T0_le_T1 := seed.T0_le_T1
  T0_saturated := seed.T0_saturated
  T1_saturated := seed.T1_saturated
  monodromy := seed.monodromy
  monodromy_preserves_T1 := seed.monodromy_preserves_T1
  monodromy_trivial_quot := seed.monodromy_trivial_quot
  q_seed := seed.q_seed
  q_seed_ker_iff := seed.q_seed_ker_iff
  c_seed := seed.c_seed
  hc_seed_pos := seed.hc_seed_pos
  q_seed_coker := seed.q_seed_coker
  packetAction := fun seq => seed.packetAction (TwoPrimeSequence.ofInternal seq)
  FlagState := fun seq => seed.FlagState (TwoPrimeSequence.ofInternal seq)
  seedTransportedSize := fun seq => seed.seedTransportedSize (TwoPrimeSequence.ofInternal seq)
  seedTransportedSize_congr_eventually := fun seq =>
    seed.seedTransportedSize_congr_eventually (TwoPrimeSequence.ofInternal seq)
  ColumnArrow := fun seq => seed.ColumnArrow (TwoPrimeSequence.ofInternal seq)
  columnArrow_of_moving := fun seq => seed.columnArrow_of_moving (TwoPrimeSequence.ofInternal seq)
  ColumnMarkerReading := fun seq => seed.ColumnMarkerReading (TwoPrimeSequence.ofInternal seq)
  columnMarkerReading_of_caps := fun seq =>
    seed.columnMarkerReading_of_caps (TwoPrimeSequence.ofInternal seq)
  RowArrow := fun seq => seed.RowArrow (TwoPrimeSequence.ofInternal seq)
  rowArrow_of_moving := fun seq => seed.rowArrow_of_moving (TwoPrimeSequence.ofInternal seq)
  RowTargetCold := fun seq => seed.RowTargetCold (TwoPrimeSequence.ofInternal seq)
  rowTargetCold_of_eventually_lt_one := fun seq =>
    seed.rowTargetCold_of_eventually_lt_one (TwoPrimeSequence.ofInternal seq)
  pure_seed_selection := fun seq => seed.pure_seed_selection (TwoPrimeSequence.ofInternal seq)
  hot_upper_bound_dyadic := fun seq => seed.hot_upper_bound_dyadic (TwoPrimeSequence.ofInternal seq)
  reference_hot_quotient_of_box_separation := fun seq =>
    seed.reference_hot_quotient_of_box_separation (TwoPrimeSequence.ofInternal seq)
  cold_row_image_vanishing := fun seq =>
    seed.cold_row_image_vanishing (TwoPrimeSequence.ofInternal seq)

private def OneRowKernelInputs.toInternal {Y : AffineCohomologySetup}
    (h : OneRowKernelInputs Y) : MixedMumfordTate.OneRowKernelInputs Y.toInternal where
  seed := h.seed.toInternal
  row := h.row
  Gal := h.Gal
  instGroupGal := h.instGroupGal
  rhoMod := h.rhoMod
  K2 := h.K2
  instFieldK2 := h.instFieldK2
  instCharZeroK2 := h.instCharZeroK2
  Gal2 := h.Gal2
  instGroupGal2 := h.instGroupGal2
  rho2 := h.rho2
  rho2Mod := h.rho2Mod
  dyadic_span_persists := h.dyadic_span_persists
  minimal_container_descent := h.minimal_container_descent
  build_wire_sequence := fun ℓ hℓp hℓt Δ hΔ1 hΔ2 hΔ3 φ e c W_Z col proj γ hφ he1 he2 hc hB
      Bm Bp ν θ hBm1 hBm2 hBp1 hBp2 hν1 hν2 hθ1 hθ2 hθ3 => by
    obtain ⟨seq, hℓ_eq, hν_eq, hBm_eq, hBp_eq, hsub1, hsub0, hp1, hp2⟩ :=
      h.build_wire_sequence ℓ hℓp hℓt Δ hΔ1 hΔ2 hΔ3 φ e c W_Z col proj γ hφ he1 he2 hc hB
        Bm Bp ν θ hBm1 hBm2 hBp1 hBp2 hν1 hν2 hθ1 hθ2 hθ3
    exact ⟨seq.toInternal, hℓ_eq, hν_eq, hBm_eq, hBp_eq, hsub1, hsub0, hp1, hp2⟩

private def ResidualDegreeInputs.toInternal {n D : ℕ}
    {Gpts : Set (Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ)}
    {redImage : ∀ ℓ : ℕ, Set (Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ))}
    (h : ResidualDegreeInputs n D Gpts redImage) :
    MixedMumfordTate.ResidualDegreeInputs n D Gpts redImage where
  redImage_one := h.redImage_one
  redImage_mul := h.redImage_mul
  R_loc := h.R_loc
  instCommRingRloc := h.instCommRingRloc
  K_loc := h.K_loc
  instFieldKloc := h.instFieldKloc
  instCharZeroKloc := h.instCharZeroKloc
  toFrac := h.toFrac
  toFrac_injective := h.toFrac_injective
  toRes := h.toRes
  G_loc_pts := h.G_loc_pts
  integralEq_vanish_loc := h.integralEq_vanish_loc
  redImage_local_lift := h.redImage_local_lift
  numSummands := h.numSummands
  initDeg := h.initDeg
  initTwist := h.initTwist
  mkAffine := fun q hq => (h.mkAffine q hq).toInternal
  mkAffine_dim := h.mkAffine_dim
  mkRowInputs := fun q hq => (h.mkRowInputs q hq).toInternal
  sublatticeA := h.sublatticeA
  sublatticeA_saturated := h.sublatticeA_saturated
  psi := h.psi
  cokerBound := h.cokerBound
  cokerBound_pos := h.cokerBound_pos
  psi_coker_annih := h.psi_coker_annih
  row_extends_eval := h.row_extends_eval
  spec_gal_to_redImage := h.spec_gal_to_redImage
  spec_gal_mem_redImage := h.spec_gal_mem_redImage
  spec_cyclotomic := h.spec_cyclotomic
  psi_mod_equivariant := h.psi_mod_equivariant
  dyadic_gal_matrix := h.dyadic_gal_matrix
  dyadic_cyclotomic := h.dyadic_cyclotomic
  dyadic_cyclotomic_ne_zero := h.dyadic_cyclotomic_ne_zero
  dyadic_row_eval := h.dyadic_row_eval
  dyadic_orbit_zariski_dense := h.dyadic_orbit_zariski_dense

/-- Proposition 2.1 (`prop:residual`, both directions at fixed degree `D` for all sufficiently
large primes `ℓ`, conditional on explicit `ResidualDegreeInputs`; the paper interprets these
inputs over a fixed finite extension `F / K` as in Proposition 1.2): for every polynomial
`f ∈ P_D(𝔽_ℓ)` in `(X, Z)`, `f` vanishes on `redImage ℓ` if and only if `f` is the mod-`ℓ`
reduction of an integral polynomial `fZ ∈ I_D(G)` vanishing on `Gpts`. -/
theorem proposition_2_1_residual {n D : ℕ}
    (Gpts : Set (Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ))
    (redImage : ∀ ℓ : ℕ, Set (Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (h : ResidualDegreeInputs n D Gpts redImage) :
    ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
      ∀ f : PolyDegLe (ZMod ℓ) n D,
        f ∈ residualEqSubmodule ℓ n D (redImage ℓ) ↔
          ∃ fZ ∈ integralEqSubmodule n D Gpts, reducePolyDegLe ℓ n D fZ = f :=
  MixedMumfordTate.proposition_2_1_residual Gpts redImage h.toInternal

end MixedMumfordTate.Registry
