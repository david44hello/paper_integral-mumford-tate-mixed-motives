-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Order.Basic
public import MixedMumfordTate.Defs.WeightAlgebra

@[expose] public section

namespace MixedMumfordTate

/-- Weight and Hodge bounds for the degree-`m` Betti cohomology `Y = H^m(B, ℚ)` of a smooth
affine `m`-fold `B` over a number field `L ⊂ ℂ` (Section 2.1). Allows `n = 0` for zero cohomology. -/
structure AffineCohomologySetup where
  /-- Dimension `m` of the smooth affine variety `B`. -/
  m : ℕ
  /-- Betti rank `n = dim_ℚ Y`. -/
  n : ℕ
  /-- Weights of an adapted basis of `Y`; by the weight spectral sequence they lie in `[m, 2m]`. -/
  wt : Fin n → ℤ
  wt_lower : ∀ i : Fin n, (m : ℤ) ≤ wt i
  wt_upper : ∀ i : Fin n, wt i ≤ 2 * (m : ℤ)
  /-- Hodge indices of the adapted basis; they lie in `[0, m]`. -/
  hodgeP : Fin n → ℕ
  hodgeQ : Fin n → ℕ
  hodgeP_le : ∀ i : Fin n, hodgeP i ≤ m
  hodgeQ_le : ∀ i : Fin n, hodgeQ i ≤ m
  /-- Column marker weight `w = 2m` and row target flag index `h ≥ 2m`. -/
  w : ℕ
  hw : w = 2 * m
  h : ℕ
  hh : 2 * m ≤ h

/-- Moving-frame entry multiplier `k ^ ((i - j) / 2)` for a matrix entry mapping weight `j`
to weight `i` (Section 2.1, proof of Lemma 2.2). -/
noncomputable def movingFrameFactor (k : ℝ) (wtTarget wtSource : ℤ) : ℝ :=
  k ^ (((wtTarget - wtSource : ℤ) : ℝ) / 2)

/-- Parameter sequence for the two-prime affine comparison of Lemma 2.2:
primes `ℓ_t → ∞`, fixed `ν > 0`, exact integer ceiling scale `k_t = ⌈ℓ_t^ν⌉`, `r_t = log k_t`,
dyadic caps `a_t, b_t` with `a_t log 2 / r_t → B_minus` and `b_t log 2 / r_t → B_plus`,
two prescribed subgroups of `(Λ / N_t Λ)^2` (`N_t = 2^{a_t + b_t} ℓ_t`), and two finite packets
of complex embeddings whose actual normalized cardinalities `|packet_i| / absDeg_t` are bounded
below by `δ_t ≥ k_t^{-1/2 + ε}`. -/
structure TwoPrimeSequence (Y : AffineCohomologySetup) where
  /-- Sequence of primes tending to infinity. -/
  ℓ : ℕ → ℕ
  ℓ_prime : ∀ t, Nat.Prime (ℓ t)
  ℓ_tendsto : Filter.Tendsto (fun t => (ℓ t : ℝ)) Filter.atTop Filter.atTop
  /-- Exponent `ν > 0`. -/
  ν : ℝ
  hν : 0 < ν
  /-- Exact integer ceiling scale `kNat t = ⌈(ℓ t)^ν⌉ ≥ 2`. -/
  kNat : ℕ → ℕ
  hkNat_eq : ∀ t, kNat t = Nat.ceil ((ℓ t : ℝ) ^ ν)
  hkNat_ge_two : ∀ t, 2 ≤ kNat t
  /-- Dyadic exponents `a_t, b_t` with `a_t log 2 / log k_t → B_minus` and
  `b_t log 2 / log k_t → B_plus`. -/
  a : ℕ → ℕ
  b : ℕ → ℕ
  B_minus : ℝ
  B_plus : ℝ
  a_tendsto : Filter.Tendsto (fun t => (a t : ℝ) * Real.log 2 / Real.log (kNat t : ℝ))
    Filter.atTop (nhds B_minus)
  b_tendsto : Filter.Tendsto (fun t => (b t : ℝ) * Real.log 2 / Real.log (kNat t : ℝ))
    Filter.atTop (nhds B_plus)
  /-- Two prescribed subgroups of `(Λ / N_t Λ)^2`, where `N_t = 2^{a_t + b_t} ℓ_t`. -/
  subgroups : ∀ t : ℕ, Fin 2 →
    Submodule (ZMod (2 ^ (a t + b t) * ℓ t))
      ((Fin Y.n → ZMod (2 ^ (a t + b t) * ℓ t)) × (Fin Y.n → ZMod (2 ^ (a t + b t) * ℓ t)))
  /-- Complex embeddings of the variable data field (of absolute degree `absDeg t > 0`),
  and two finite packets `packet1 t, packet2 t : Finset (Embedding t)` with actual mass bounds. -/
  Embedding : ℕ → Type
  [instDecEqEmb : ∀ t, DecidableEq (Embedding t)]
  absDeg : ℕ → ℕ
  habsDeg_pos : ∀ t, 0 < absDeg t
  packet1 : ∀ t : ℕ, Finset (Embedding t)
  packet2 : ∀ t : ℕ, Finset (Embedding t)
  hcard1_le : ∀ t, (packet1 t).card ≤ absDeg t
  hcard2_le : ∀ t, (packet2 t).card ≤ absDeg t
  /-- Smaller packet mass `δ_t > 0`, honestly bounded above by both normalized packet sizes
  `|packet_i t| / absDeg t`, and bounded below by `k_t^{-1/2 + ε}` for a fixed `ε > 0`. -/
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
(`N = 2^{a + b} ℓ`) by multiplying by `N / ℓ = 2^{a + b}` (Section 2.2, proof of Lemma 2.3). -/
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
    · ext i
      change p.1 i + q.1 i = _
      rw [hp1, hq1]; simp [mul_add]
    · ext i
      change p.2 i + q.2 i = _
      rw [hp2, hq2]; simp [mul_add]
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
    · ext i
      change (k : ZMod (2 ^ (a + b) * ℓ)) * p.1 i = _
      rw [hp1]; simp [mul_left_comm]
    · ext i
      change (k : ZMod (2 ^ (a + b) * ℓ)) * p.2 i = _
      rw [hp2]; simp [mul_left_comm]

/-- Doubled wire embedding of two copies of `W_Z / 2^s W_Z` into `(Λ / N Λ)^2`
(`N = 2^{a + b} ℓ`) by multiplying by `N / 2^s = 2^{a + b - s} ℓ` (Section 2.2, proof of Lemma 2.3). -/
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
    · ext i
      change p.1 i + q.1 i = _
      rw [hp1, hq1]; simp [mul_add]
    · ext i
      change p.2 i + q.2 i = _
      rw [hp2, hq2]; simp [mul_add]
  zero_mem' := ⟨0, 0, by ext i; simp, by ext i; simp⟩
  smul_mem' := by
    rintro c p ⟨v₁, v₂, hp1, hp2⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    refine ⟨k • v₁, k • v₂, ?_, ?_⟩
    · ext i
      change (k : ZMod (2 ^ (a + b) * ℓ)) * p.1 i = _
      rw [hp1]; simp [mul_left_comm]
    · ext i
      change (k : ZMod (2 ^ (a + b) * ℓ)) * p.2 i = _
      rw [hp2]; simp [mul_left_comm]

/-- Doubled wire embedding of the dyadic translate `trans(W_Z / 2^s W_Z)` into `(Λ / N Λ)^2`
(`N = 2^{a + b} ℓ`), where `trans` is a `ZMod (2^{a + b})`-linear automorphism of `Λ / 2^{a + b} Λ`
(Section 2.2, proof of Lemma 2.3). -/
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

/-- Pullback of a subgroup `S ≤ (Λ / N Λ)^2` on the mixed quotient `Y = T_1 / T_0` along the
cleared integral presentation `q : T_1_Z → Λ` to a subgroup of `(Λ_seed / N Λ_seed)^2` on the
pure seed lattice `Λ_seed = ℤ^{d'}` (Section 2.1, proof of Lemma 2.2). -/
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

/-- Direct-summand unimodular basis predicate with explicit projection `proj : ℤ^n → ℤ^e`:
`W_Z = span (range col)` and `proj (col j) k = δ_{jk}` (so `col` extends to a unimodular basis
of `ℤ^n`, `proj` gives the `W`-coordinates on `Λ_W`, and `W_Z / 2^s W_Z ≅ (ZMod (2^s))^e`). -/
def IsDirectSummandBasis {n e : ℕ} (W_Z : Submodule ℤ (Fin n → ℤ))
    (col : Fin e → Fin n → ℤ) (proj : (Fin n → ℤ) →ₗ[ℤ] (Fin e → ℤ)) : Prop :=
  W_Z = Submodule.span ℤ (Set.range col) ∧
  ∀ j k : Fin e, proj (col j) k = if j = k then 1 else 0

/-- Diagonal doubled-wire automorphism induced by a `ZMod N`-linear automorphism `g` of `(ZMod N)^n`. -/
def wireProdEquiv {n N : ℕ}
    (g : (Fin n → ZMod N) ≃ₗ[ZMod N] (Fin n → ZMod N)) :
    ((Fin n → ZMod N) × (Fin n → ZMod N)) ≃ₗ[ZMod N] ((Fin n → ZMod N) × (Fin n → ZMod N)) :=
  LinearEquiv.prodCongr g g

/-- Reduction modulo `N` of an integral automorphism `T : ℤ^{d'} ≃ₗ ℤ^{d'}` (such as the
cusp unipotent monodromy of the pure seed variation). -/
def monodromyMod {d' : ℕ} (T : (Fin d' → ℤ) ≃ₗ[ℤ] (Fin d' → ℤ)) (N : ℕ) :
    (Fin d' → ZMod N) →ₗ[ZMod N] (Fin d' → ZMod N) where
  toFun v i := ∑ j : Fin d', (T (Pi.single j 1) i : ZMod N) * v j
  map_add' u v := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    change ∑ j, (T (Pi.single j 1) i : ZMod N) * (c * v j) =
      c * ∑ j, (T (Pi.single j 1) i : ZMod N) * v j
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

/-- Admissible pure-seed subgroup instruction on `(Λ_seed / N Λ_seed)^2` (`[P, pp. 18–19, 21]`,
`[MP, Thm. 5.4, p. 32]`): `S` is contained in `(T_1 / N T_1)^2`, contains `(T_0 / N T_0)^2`,
and is invariant under the cusp unipotent monodromy `monodromyMod T N` on both real copies
(excluding non-invariant raw subgroups of the full seed such as the second coordinate line
under a nontrivial shear). -/
def IsAdmissibleSeedSubgroup {d' : ℕ} (T0_Z T1_Z : Submodule ℤ (Fin d' → ℤ))
    (T : (Fin d' → ℤ) ≃ₗ[ℤ] (Fin d' → ℤ)) (N : ℕ)
    (S : Submodule (ZMod N) ((Fin d' → ZMod N) × (Fin d' → ZMod N))) : Prop :=
  (∀ p ∈ S, (∃ u₁ ∈ T1_Z, ∀ i, (u₁ i : ZMod N) = p.1 i) ∧
            (∃ u₂ ∈ T1_Z, ∀ i, (u₂ i : ZMod N) = p.2 i)) ∧
  (∀ u₁ ∈ T0_Z, ∀ u₂ ∈ T0_Z,
    ((fun i => (u₁ i : ZMod N)), (fun i => (u₂ i : ZMod N))) ∈ S) ∧
  (∀ p ∈ S, (monodromyMod T N p.1, monodromyMod T N p.2) ∈ S)

/-- Fixed pure-seed variation data on the punctured line of weight `0` presenting `Y = T_1 / T_0`,
defined BEFORE choosing `ν` or any sequence (preserving uniformity of `B_threshold` in `ν` and
strict separation from Pure `[P, Thm. 4.3]`):
- `[MP, Lemma 8.1 & Prop. 8.2]` (one-variable pure seed variation + dyadic compatibility) and
  paper §2.1 (odd-prime finite-coefficient specialization + CRT): fixed pure seed of rank `d'`
  with saturated chain `T_0_Z ≤ T_1_Z ≤ ℤ^{d'}`, cusp unipotent monodromy `monodromy` preserving
  `T_1_Z` and acting trivially on `T_1_Z / T_0_Z`, and cleared `q_seed : T_1_Z → Λ_Y` with
  `ker q_seed = T_0_Z` and bounded cokernel `c_seed > 0`;
- Concrete Galois wire transport `packetAction seq t e` for each embedding `e : seq.Embedding t`;
- Pure-seed normalized size `seedTransportedSize` on `(Λ_seed / N_t Λ_seed)^2` (invariant under
  changing finitely many terms along the fixed nonprincipal ultrafilter), with mixed size on `Y`
  DEFINED as `seedTransportedSize (lift S) - seedTransportedSize (lift ⊥)`;
- Cited pure-seed concentration & increasing-prefix selection (`[AC, Thm. G.12]`,
  `[P, Prop. 3.2, Lem. 4.2, §4.3]`, `[MP, Thm. 5.2, Thm. 5.4, §9.3, Prop. 11.2]`) restricted
  strictly to admissible monodromy-invariant chain instructions `IsAdmissibleSeedSubgroup`;
- Three general primitive `[P, §4.1, §4.3, §5.1]` & `[MP, §5.1]` wire-size laws (hot upper bound,
  reference box-separation hot quotient, and cold row-image vanishing). -/
structure PureSeedModel (Y : AffineCohomologySetup) where
  /-- Fixed threshold `B_threshold` depending only on the fixed weight/Hodge range of the seed
  (strictly independent of `ν`). -/
  B_threshold : ℝ
  /-- Fixed rank `d'` of the pure polarized variation on the punctured line (`[MP, Lem. 8.1]`). -/
  d' : ℕ
  /-- Saturated rational chain `T_0_Z ≤ T_1_Z ≤ Λ_seed = ℤ^{d'}` with cusp unipotent monodromy
  `monodromy` preserving `T_1_Z` and acting trivially on `T_1_Z / T_0_Z`, and cleared surjection
  `q_seed : T_1_Z → Λ_Y` (`ker q_seed = T_0_Z`, bounded cokernel `c_seed > 0`). -/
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
  /-- Concrete Galois wire transport automorphism of `Λ / N_t Λ` induced by each complex
  embedding `e : seq.Embedding t` (carrying each prescribed subgroup `S` to `wireProdEquiv (packetAction e) '' S`). -/
  packetAction : ∀ (seq : TwoPrimeSequence Y) (t : ℕ), seq.Embedding t →
    (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ≃ₗ[ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)]
      (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
  /-- Flag state type attached to a chosen sequence of embeddings in a packet. -/
  FlagState : ∀ (seq : TwoPrimeSequence Y), (∀ t, seq.Embedding t) → Type
  /-- Limiting normalized size (along the fixed nonprincipal ultrafilter) of ANY sequence of
  subgroups `S_t ≤ (Λ_seed / N_t Λ_seed)^2` on the pure seed lattice `Λ_seed = ℤ^{d'}`. -/
  seedTransportedSize : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t),
    FlagState seq emb →
    (∀ t : ℕ, Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
      ((Fin d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
        (Fin d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)))) → ℝ
  /-- Nonprincipal ultrafilter invariance: changing a pure-seed subgroup sequence at finitely
  many indices does not change its limiting normalized size. -/
  seedTransportedSize_congr_eventually :
    ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t) (st : FlagState seq emb)
      (S₁ S₂ : ∀ t : ℕ, Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
        ((Fin d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
          (Fin d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)))),
      (∀ᶠ t in Filter.atTop, S₁ t = S₂ t) →
      seedTransportedSize seq emb st S₁ = seedTransportedSize seq emb st S₂
  /-- Column-arrow predicate on a flag state (all `k^{o(1)}` integral columns from weight `w = 2m`,
  Hodge `(0, 0)` into `Y`), proved from the moving-coordinate bound (`[MP, §9.2d]`, `[P, Lem. 4.2]`). -/
  ColumnArrow : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t),
    FlagState seq emb → Prop
  columnArrow_of_moving : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t)
    (st : FlagState seq emb),
    B_threshold ≤ seq.B_minus → B_threshold ≤ seq.B_plus →
    (∀ i : Fin Y.n, ∀ k : ℝ, 1 < k → movingFrameFactor k (Y.wt i) (Y.w : ℤ) ≤ 1) →
    ColumnArrow seq emb st
  /-- Column-marker reading predicate: on `(seq, emb, st)`, the weight-`w` column marker retains
  the binary band `[w/2, B_+]` (in units `log 2 / r`) and the full upper `ℓ`-factor of length
  `1 / ν`, achieving right endpoint `B_+ + 1 / ν` (`[MP, Thm. 5.2, (5.3)]`, `[P, Lem. 4.2]`). -/
  ColumnMarkerReading : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t),
    FlagState seq emb → (lowerBinaryCut : ℝ) → (rightEndpoint : ℝ) → Prop
  columnMarkerReading_of_caps : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t)
    (st : FlagState seq emb),
    B_threshold ≤ seq.B_minus → B_threshold ≤ seq.B_plus →
    Filter.Tendsto
      (fun t => ((seq.b t : ℝ) * Real.log 2 + Real.log (seq.ℓ t : ℝ)) / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds (seq.B_plus + 1 / seq.ν)) →
    ColumnMarkerReading seq emb st ((Y.w : ℝ) / 2) (seq.B_plus + 1 / seq.ν)
  /-- Row-arrow predicate on a flag state (all `k^{o(1)}` integral rows from `Y` to weight `0`,
  Hodge `(h, h)`). -/
  RowArrow : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t),
    FlagState seq emb → Prop
  rowArrow_of_moving : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t)
    (st : FlagState seq emb),
    B_threshold ≤ seq.B_minus → B_threshold ≤ seq.B_plus →
    (∀ i : Fin Y.n, ∀ k : ℝ, 1 < k → movingFrameFactor k 0 (Y.wt i) ≤ 1) →
    RowArrow seq emb st
  /-- Coldness of the row target on subgroups of order `2^{s_t}` per real coordinate whenever
  there exists `c < 1` eventually bounding `s_t log 2 / log k_t ≤ c`. -/
  RowTargetCold : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t),
    FlagState seq emb → (ℕ → ℕ) → Prop
  rowTargetCold_of_eventually_lt_one : ∀ (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t)
    (st : FlagState seq emb) (s : ℕ → ℕ),
    B_threshold ≤ seq.B_minus →
    (∃ c : ℝ, c < 1 ∧ ∀ᶠ t in Filter.atTop,
      (s t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ) ≤ c) →
    RowTargetCold seq emb st s
  /-- Cited PURE-SEED concentration + increasing-prefix selection on admissible chain instructions
  (`[AC, Thm. G.12]`, `[P, Prop. 3.2, Lem. 4.2, §4.3 pp. 18–23]`, `[MP, Prop. 8.2, Thm. 5.2,
  Thm. 5.4 p. 32, §9.3, Prop. 11.2]`, combined with paper §2.1 finite-coefficient odd-prime
  comparison + CRT and the two conditioned cusp frames):
  restricted strictly to finite lists of `L` **admissible monodromy-invariant chain subgroups**
  `IsAdmissibleSeedSubgroup T0_Z T1_Z monodromy N_t (tests j t)` (lying between `T_0` and `T_1`
  and invariant under the cusp unipotent monodromy), once all five quantitative hypotheses hold:
  1. Resolved binary band (`B_threshold ≤ seq.B_minus, seq.B_plus`, independent of `ν`),
  2. Proved normalized log-cardinality limit `log N_t / log k_t → B_- + B_+ + 1 / ν`,
  3. Proved enlarged right endpoint limit `(b_t log 2 + log ℓ_t) / log k_t → B_+ + 1 / ν`,
  4. Proved height condition `(1 + log k_t) / δ_t ≤ k_t^{1/2}` eventually,
  5. Proved concentration failure bound tending to `0` for some `β_- ∈ (3/4, 1)`. -/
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
  /-- General Law A — Hot upper bound on any dyadic quotient `A ≤ B` (`[P, §4.3]`, paper §2.1:
  normalized size of a quotient wire `B / A` cannot exceed its hot endpoint `lim log |B / A| / r`). -/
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
  /-- General Law B — Reference-packet hot quotient via box-side separation (`[P, §5.1]` pp. 24–25):
  whenever `Δ_seq t ⊆ W_Z t mod ℓ_t` for a rank-`e` direct summand `W_Z t` with subpower unimodular
  basis `(col t, proj t)`, every nonzero `W`-coordinate integral row `r_W : Fin e → ℤ` killing
  `Δ_seq t mod ℓ_t` has sup norm `> (ℓ_t)^c`, `ν (B_- + w / 2) < c / 2`, `w / 2 < B_+`,
  `s_t log 2 / log k_t → θ`, `s_t < a_t` eventually, AND `emb1` lies in a reference packet fixing
  BOTH `S₁ = embedDoubledModEll Δ_seq` and `J = embedDoubledModTwoPow W_Z` under `packetAction`,
  with `ColumnArrow` and `ColumnMarkerReading`, then the quotient residue `(S₁ ⊔ J) / S₁` achieves
  its full hot size `2 e θ`. -/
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
  /-- General Law C — Cold row-image vanishing (`[P, §4.3]`, `[MP, §5.1]`, Lemma 2.2):
  for ANY `A ≤ B` on `(Λ / N_t Λ)^2`, ANY integral row `row : Fin Y.n → ℤ`, and ANY `s : ℕ → ℕ`,
  if `RowArrow seq emb st` and `RowTargetCold seq emb st s` hold, and after transport by
  `packetAction seq t (emb t)` the row `row` has exact kernel `A'` on `B'` and maps `B'` into
  the `2^{s_t}`-torsion of the row target, then the quotient `B / A` injects via the row arrow
  into the cold `2^{s_t}`-part of the target, hence has normalized size `≤ 0`. -/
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

namespace PureSeedModel

/-- Transported normalized size of a subgroup sequence `S_t ≤ (Λ / N_t Λ)^2` on the mixed
quotient `Y = T_1 / T_0`, DEFINED from the pure seed's `seedTransportedSize` by pulling back
through `q_seed : T_1_Z → Λ` and subtracting the `T_0`-kernel (`lift ⊥`). -/
def transportedSize {Y : AffineCohomologySetup} (seed : PureSeedModel Y)
    (seq : TwoPrimeSequence Y) (emb : ∀ t, seq.Embedding t) (st : seed.FlagState seq emb)
    (S : ∀ t : ℕ, Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
      ((Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
        (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)))) : ℝ :=
  seed.seedTransportedSize seq emb st
    (fun t => liftSubgroupToSeed seed.T1_Z seed.q_seed (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (S t)) -
  seed.seedTransportedSize seq emb st
    (fun t => liftSubgroupToSeed seed.T1_Z seed.q_seed (2 ^ (seq.a t + seq.b t) * seq.ℓ t) ⊥)

end PureSeedModel

/-- Conclusion of Lemma 2.2 (`lem:affine-transport`):
joint selection of embeddings in both packets and flag states giving exact equality of both
mixed transported subgroup sizes, column and row arrows, column marker reading (with binary
cutoff `w / 2` and enlarged right endpoint `B_+ + 1 / ν`), proved enlarged upper endpoint limit
`(b_t log 2 + log ℓ_t) / log k_t → B_+ + 1 / ν`, and coldness of the row target under the
bounded `∃ c < 1, eventually ≤ c` condition. -/
structure AffineTransportConclusion (Y : AffineCohomologySetup) (seed : PureSeedModel Y)
    (seq : TwoPrimeSequence Y) : Prop where
  /-- Jointly chosen embeddings in both packets and corresponding flag states (same for `j = 0, 1`). -/
  exists_joint_selection :
    ∃ (emb1 : ∀ t, seq.Embedding t) (emb2 : ∀ t, seq.Embedding t)
      (st1 : seed.FlagState seq emb1) (st2 : seed.FlagState seq emb2),
      (∀ t, emb1 t ∈ seq.packet1 t) ∧ (∀ t, emb2 t ∈ seq.packet2 t) ∧
      (∀ j : Fin 2,
        seed.transportedSize seq emb1 st1 (fun t => seq.subgroups t j) =
        seed.transportedSize seq emb2 st2 (fun t => seq.subgroups t j)) ∧
      seed.ColumnArrow seq emb1 st1 ∧ seed.ColumnArrow seq emb2 st2 ∧
      seed.ColumnMarkerReading seq emb1 st1 ((Y.w : ℝ) / 2) (seq.B_plus + 1 / seq.ν) ∧
      seed.ColumnMarkerReading seq emb2 st2 ((Y.w : ℝ) / 2) (seq.B_plus + 1 / seq.ν) ∧
      seed.RowArrow seq emb1 st1 ∧ seed.RowArrow seq emb2 st2 ∧
      (∀ s : ℕ → ℕ,
        (∃ c : ℝ, c < 1 ∧ ∀ᶠ t in Filter.atTop,
          (s t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ) ≤ c) →
        seed.RowTargetCold seq emb1 st1 s ∧ seed.RowTargetCold seq emb2 st2 s)
  /-- Proved enlarged right endpoint limit `(b_t log 2 + log ℓ_t) / log k_t → B_+ + 1 / ν`. -/
  enlarged_endpoint_tendsto :
    Filter.Tendsto
      (fun t => ((seq.b t : ℝ) * Real.log 2 + Real.log (seq.ℓ t : ℝ)) / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds (seq.B_plus + 1 / seq.ν))

/-- Data and geometric/arithmetic container-descent inputs for Lemma 2.3 (`lem:affine-kernel`):
- ACTUAL mod-`ℓ` Galois action `rhoMod`;
- Characteristic-zero dyadic coefficient field `K2` (e.g. `ℚ_2`), ACTUAL `K2`-valued dyadic
  Galois action `rho2`, its integral mod-`2^k` reduction `rho2Mod`, and finite-extension
  persistence of the common kernel `P^⊥ ⊗ K2`;
- Minimal-dimension container descent (`minimal_container_descent`) producing the rank-`e`
  direct-summand sublattice `W_Z` containing `Δ mod ℓ`, subpower unimodular basis `(col, proj)`,
  `W`-coordinate row-norm lower bound `> ℓ^c`, and dyadic translate `(γ, t_val)` with
  `t_val = o(log ℓ)` hitting a column at valuation `≤ t_val`;
- Doubled wire sequence construction (`build_wire_sequence`) EXPLICITLY setting
  `seq.subgroups t 1 = embedDoubledModEll ... (Δ (φ t))`,
  `seq.subgroups t 0 = S_1 ⊔ embedDoubledModTwoPow ... (W_Z t)`,
  `s t = ⌊θ log_2 k_t⌋`, explicit `packet1` reference preservation (`packetAction` fixes `Δ` and
  `J`), and explicit `packet2` translated action (`packetAction` fixes `Δ` and carries `J` to
  `embedDoubledModTwoPowTranslated ... (rho2Mod (a + b) (γ t)) (W_Z t)`) — with ZERO final
  packet differences assumed! -/
structure OneRowKernelInputs (Y : AffineCohomologySetup) where
  /-- Pure-seed comparison model on `Y` (providing Lemma 2.2 and the 3 general wire-size laws). -/
  seed : PureSeedModel Y
  /-- Fixed integral row `λ` on `Λ = ℤ^n`. -/
  row : Fin Y.n → ℤ
  /-- Actual Galois group acting mod `ℓ` on `(ZMod ℓ)^n`. -/
  Gal : Type
  [instGroupGal : Group Gal]
  rhoMod : ∀ ℓ : ℕ, Gal →* ((Fin Y.n → ZMod ℓ) ≃ₗ[ZMod ℓ] (Fin Y.n → ZMod ℓ))
  /-- Characteristic-zero dyadic coefficient field `K2` (instantiated at `ℚ_2`, containing `ℚ`
  via `CharZero`), actual `K2`-linear dyadic Galois action `rho2` on `Y ⊗ K2`, and its integral
  mod-`2^k` reduction `rho2Mod` on `Λ / 2^k Λ`. -/
  K2 : Type
  [instFieldK2 : Field K2]
  [instCharZeroK2 : CharZero K2]
  Gal2 : Type
  [instGroupGal2 : Group Gal2]
  rho2 : Gal2 →* ((Fin Y.n → K2) ≃ₗ[K2] (Fin Y.n → K2))
  rho2Mod : ∀ k : ℕ, Gal2 →* ((Fin Y.n → ZMod (2 ^ k)) ≃ₗ[ZMod (2 ^ k)] (Fin Y.n → ZMod (2 ^ k)))
  /-- Persistence of the dyadic row span over every finite extension of `L` (modeled by any
  finite-index subgroup `H ≤ Gal2`, including the fixed comparison extension): the translates
  `{λ ∘ ρ_2(γ) : γ ∈ H}` cut out the exact same common kernel over `K2`. -/
  dyadic_span_persists : ∀ (H : Subgroup Gal2), 0 < H.index →
    ∀ v : Fin Y.n → K2,
      (∀ γ : H, ∑ i : Fin Y.n, (row i : K2) * (rho2 γ.1 v) i = 0) →
      ∀ γ : Gal2, ∑ i : Fin Y.n, (row i : K2) * (rho2 γ v) i = 0
  /-- Minimal-dimension container descent & low-valuation dyadic translate (`[paper, Lem. 2.3]`,
  `[P, Lem. 5.1]` pp. 24–26): along any violating sequence `(ℓ_t, Δ_t)`, passing to a strictly
  increasing subsequence `φ` yields a minimal container dimension `1 ≤ e ≤ Y.n`, row-norm
  exponent `c > 0`, rank-`e` direct-summand sublattices `W_Z t` containing `Δ (φ t)` mod `ℓ (φ t)`
  with subpower unimodular bases `(col t, proj t)`, `W`-coordinate row-norm lower bound
  `> (ℓ (φ t))^c` on nonzero rows `r_W : Fin e → ℤ` killing `Δ (φ t)`, and dyadic translates
  `γ t ∈ Gal2` achieving valuation `≤ t_val t = o(log ℓ (φ t))` on some column `col t j₀`. -/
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
  /-- Galois data-field packet & doubled wire construction (`[paper, Lem. 2.3]`):
  given the violating `(ℓ, Δ)` and container/translate data `(φ, e, c, W_Z, col, proj, γ)`,
  and any caps `B_minus, B_plus ≥ seed.B_threshold` (`0 < B_minus`, `w / 2 < B_plus`),
  `ν > 0` (`ν (B_- + w / 2) < c / 2`), and `θ ∈ (0, 1 / (4 n^2))` (`θ < B_minus`),
  constructs the `TwoPrimeSequence Y` with `seq.ℓ = ℓ ∘ φ`, `s t = ⌊θ log_2 k_t⌋`,
  EXPLICIT `seq.subgroups t 1 = S₁ t = embedDoubledModEll ... (Δ (φ t))`,
  EXPLICIT `seq.subgroups t 0 = S₁ t ⊔ J t`,
  EXPLICIT `packet1` reference preservation (`packetAction` fixes both `S₁` and `J`), AND
  EXPLICIT `packet2` translated action (`packetAction` fixes `S₁` and carries `J` to
  `embedDoubledModTwoPowTranslated ... (rho2Mod (a + b) (γ t)) (W_Z t)`). -/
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

namespace OneRowKernelInputs

/-- Rational subspace `P^⊥ ⊆ Y` DEFINED as the exact common kernel of the `K2`-valued dyadic
translates `λ ρ_2(γ)` (`γ ∈ Gal2`) evaluated on `ℚ^n ↪ K2^n`. -/
def P_perp {Y : AffineCohomologySetup} (h : OneRowKernelInputs Y) : Submodule ℚ (Fin Y.n → ℚ) where
  carrier := {v | ∀ γ : h.Gal2,
    ∑ i : Fin Y.n, (h.row i : h.K2) * (h.rho2 γ (fun j => (v j : h.K2))) i = 0}
  add_mem' {a b} ha hb γ := by
    have hcast : (fun j => ((a + b) j : h.K2)) =
        (fun j => (a j : h.K2)) + (fun j => (b j : h.K2)) := by ext j; simp
    change ∑ i, (h.row i : h.K2) * (h.rho2 γ (fun j => ((a + b) j : h.K2))) i = 0
    rw [hcast, map_add]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [ha γ, hb γ, add_zero]
  zero_mem' γ := by
    have hcast : (fun j : Fin Y.n => ((0 : Fin Y.n → ℚ) j : h.K2)) = 0 := by ext j; simp
    change ∑ i, (h.row i : h.K2) * (h.rho2 γ (fun j => ((0 : Fin Y.n → ℚ) j : h.K2))) i = 0
    rw [hcast]; simp
  smul_mem' c {x} hx γ := by
    have hcast : (fun j => ((c • x) j : h.K2)) = (c : h.K2) • (fun j => (x j : h.K2)) := by
      ext j; simp
    change ∑ i, (h.row i : h.K2) * (h.rho2 γ (fun j => ((c • x) j : h.K2))) i = 0
    rw [hcast, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hfac : (∑ i : Fin Y.n, (h.row i : h.K2) * ((c : h.K2) * (h.rho2 γ (fun j => (x j : h.K2))) i)) =
        (c : h.K2) * ∑ i : Fin Y.n, (h.row i : h.K2) * (h.rho2 γ (fun j => (x j : h.K2))) i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfac, hx γ, mul_zero]

/-- Saturated integral lattice `Λ ∩ P^⊥ ⊆ ℤ^n`, DEFINED directly by vanishing of the `K2`-valued
dyadic orbit on the cast `(u j : K2)`. -/
def P_perp_Z {Y : AffineCohomologySetup} (h : OneRowKernelInputs Y) : Submodule ℤ (Fin Y.n → ℤ) where
  carrier := {u | ∀ γ : h.Gal2,
    ∑ i : Fin Y.n, (h.row i : h.K2) * (h.rho2 γ (fun j => (u j : h.K2))) i = 0}
  add_mem' {a b} ha hb γ := by
    have hcast : (fun j => ((a + b) j : h.K2)) =
        (fun j => (a j : h.K2)) + (fun j => (b j : h.K2)) := by ext j; simp
    change ∑ i, (h.row i : h.K2) * (h.rho2 γ (fun j => ((a + b) j : h.K2))) i = 0
    rw [hcast, map_add]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [ha γ, hb γ, add_zero]
  zero_mem' γ := by
    have hcast : (fun j : Fin Y.n => ((0 : Fin Y.n → ℤ) j : h.K2)) = 0 := by ext j; simp
    change ∑ i, (h.row i : h.K2) * (h.rho2 γ (fun j => ((0 : Fin Y.n → ℤ) j : h.K2))) i = 0
    rw [hcast]; simp
  smul_mem' c {x} hx γ := by
    have hcast : (fun j => ((c • x) j : h.K2)) = (c : h.K2) • (fun j => (x j : h.K2)) := by
      ext j; simp
    change ∑ i, (h.row i : h.K2) * (h.rho2 γ (fun j => ((c • x) j : h.K2))) i = 0
    rw [hcast, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hfac : (∑ i : Fin Y.n, (h.row i : h.K2) * ((c : h.K2) * (h.rho2 γ (fun j => (x j : h.K2))) i)) =
        (c : h.K2) * ∑ i : Fin Y.n, (h.row i : h.K2) * (h.rho2 γ (fun j => (x j : h.K2))) i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfac, hx γ, mul_zero]

end OneRowKernelInputs

/-- Helper submodule `Δ_ℓ = (ψ mod ℓ)⁻¹(I_ℓ) ⊆ (ZMod ℓ)^{n_Y}` used in Proposition 2.1. -/
def pullbackResidualSubmodule {n D nY : ℕ} (ℓ : ℕ)
    (subA : Submodule ℤ (Fin nY → ℤ))
    (psi : subA →ₗ[ℤ] PolyDegLe ℤ n D)
    (redImage : Set (Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ))) :
    Submodule (ZMod ℓ) (Fin nY → ZMod ℓ) where
  carrier := {w | ∃ v : subA,
    (∀ i, (v.1 i : ZMod ℓ) = w i) ∧
    reducePolyDegLe ℓ n D (psi v) ∈ residualEqSubmodule ℓ n D redImage}
  add_mem' := by
    rintro _ _ ⟨v₁, hv₁, hI₁⟩ ⟨v₂, hv₂, hI₂⟩
    refine ⟨v₁ + v₂, fun i => ?_, ?_⟩
    · change ((v₁.1 i + v₂.1 i : ℤ) : ZMod ℓ) = _
      rw [Int.cast_add, hv₁ i, hv₂ i]; rfl
    · rw [map_add, map_add]
      exact (residualEqSubmodule ℓ n D redImage).add_mem hI₁ hI₂
  zero_mem' := ⟨0, fun i => by simp, by simp⟩
  smul_mem' := by
    rintro c _ ⟨v, hv, hI⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    refine ⟨k • v, fun i => ?_, ?_⟩
    · change ((k * v.1 i : ℤ) : ZMod ℓ) = _
      rw [Int.cast_mul, hv i]; rfl
    · rw [map_zsmul, map_zsmul]
      exact (residualEqSubmodule ℓ n D redImage).toAddSubgroup.zsmul_mem hI k

/-- Cited external inputs for Proposition 2.1 (`prop:residual`) at fixed degree `D`:
- `[LL, Lemma 4.1]` + Künneth `(6q, 4q)` equalization producing a smooth affine `6q`-fold `B`
  (`(mkAffine q hq).m = 6 * q`) with saturated `A_Z ⊆ Λ_Y` and cleared `ψ : A_Z → P_D(ℤ)`;
- `[B, §4.1 & Lemma 4.1]` specialization preserving dyadic closure and keeping specialized images
  inside generic images;
- Local integral ring `R_loc ℓ` (e.g. `ℤ_ℓ`) with injective embedding `toFrac : R_loc ℓ →+* K_loc ℓ`
  (e.g. `ℚ_ℓ`) and residue homomorphism `toRes : R_loc ℓ →+* ZMod ℓ`, lifting every reduced pair
  `q ∈ redImage ℓ` to an integral pair in `G(K_loc ℓ)` (so `I_D(G) mod ℓ ⊆ I_ℓ` is **PROVED** in
  Lean via base change + injectivity of `toFrac` + reduction via `toRes`, with ZERO rational
  approximation assumed!);
- `K2`-valued dyadic row evaluation at `2` up to a nonzero cyclotomic scalar `χ_2(γ)^{-4q} ∈ K2ˣ`
  PLUS Zariski density of the `K2`-valued `g_2` orbit (so `C ∩ A ⊆ ψ⁻¹(I_D(G))` is **PROVED** in
  Lean!). -/
structure ResidualDegreeInputs (n D : ℕ)
    (Gpts : Set (Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ))
    (redImage : ∀ ℓ : ℕ, Set (Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ))) where
  /-- Group closure of `redImage ℓ` (contains `(1, 1)` and closed under right multiplication). -/
  redImage_one : ∀ ℓ : ℕ, Nat.Prime ℓ →
    ((1 : Matrix (Fin n) (Fin n) (ZMod ℓ)), (1 : Matrix (Fin n) (Fin n) (ZMod ℓ))) ∈ redImage ℓ
  redImage_mul : ∀ ℓ : ℕ, Nat.Prime ℓ →
    ∀ p q : Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ),
      p ∈ redImage ℓ → q ∈ redImage ℓ → (p.1 * q.1, q.2 * p.2) ∈ redImage ℓ
  /-- Local integral ring `R_loc ℓ` (e.g. `ℤ_ℓ`) and characteristic-zero local field `K_loc ℓ`
  (e.g. `ℚ_ℓ`), with injective embedding `toFrac ℓ` and residue homomorphism `toRes ℓ`. -/
  R_loc : ℕ → Type
  [instCommRingRloc : ∀ ℓ, CommRing (R_loc ℓ)]
  K_loc : ℕ → Type
  [instFieldKloc : ∀ ℓ, Field (K_loc ℓ)]
  [instCharZeroKloc : ∀ ℓ, CharZero (K_loc ℓ)]
  toFrac : ∀ ℓ : ℕ, R_loc ℓ →+* K_loc ℓ
  toFrac_injective : ∀ ℓ : ℕ, Function.Injective (toFrac ℓ)
  toRes : ∀ ℓ : ℕ, R_loc ℓ →+* ZMod ℓ
  /-- Local points `G(K_loc ℓ)` (e.g. `G(ℚ_ℓ)`). -/
  G_loc_pts : ∀ ℓ : ℕ, Set (Matrix (Fin n) (Fin n) (K_loc ℓ) × Matrix (Fin n) (Fin n) (K_loc ℓ))
  /-- Base change / Zariski density of `G(ℚ)` in `G_{K_loc ℓ}`: any integral equation
  `fZ ∈ I_D(G)` (vanishing on `G(ℚ)`) vanishes on `G(K_loc ℓ)`. -/
  integralEq_vanish_loc : ∀ (ℓ : ℕ), Nat.Prime ℓ →
    ∀ fZ : PolyDegLe ℤ n D, fZ ∈ integralEqSubmodule n D Gpts →
      ∀ p ∈ G_loc_pts ℓ,
        evalMatrixPair p.1 p.2 (MvPolynomial.map (Int.castRingHom (K_loc ℓ)) fZ.1) = 0
  /-- Every reduced matrix pair `q ∈ redImage ℓ` lifts to an integral `R_loc ℓ`-matrix pair
  `(gR, gInvR)` whose `toFrac ℓ`-image lies in `G_loc_pts ℓ` and whose `toRes ℓ`-reduction is `q`. -/
  redImage_local_lift : ∀ (ℓ : ℕ), Nat.Prime ℓ →
    ∀ q ∈ redImage ℓ,
      ∃ (gR gInvR : Matrix (Fin n) (Fin n) (R_loc ℓ)),
        (gR.map (toFrac ℓ), gInvR.map (toFrac ℓ)) ∈ G_loc_pts ℓ ∧
        gR.map (toRes ℓ) = q.1 ∧
        gInvR.map (toRes ℓ) = q.2
  /-- Finitely many initial smooth affine degrees and twists `(m_i, j_i)` from `[LL, Lemma 4.1]`. -/
  numSummands : ℕ
  initDeg : Fin numSummands → ℕ
  initTwist : Fin numSummands → ℤ
  /-- Equalized smooth affine `6q`-fold `B` over the specialized number-field fiber for any
  valid `(m, j) = (6q, 4q)` produced by `kunneth_residual_equalization`. -/
  mkAffine : ∀ (q : ℕ),
    (∀ i : Fin numSummands,
      0 ≤ 2 * (4 * (q : ℤ) - initTwist i) - (6 * (q : ℤ) - (initDeg i : ℤ)) ∧
      0 ≤ (6 * (q : ℤ) - (initDeg i : ℤ)) - (4 * (q : ℤ) - initTwist i)) →
    AffineCohomologySetup
  mkAffine_dim : ∀ (q : ℕ) (hq : _), (mkAffine q hq).m = 6 * q
  /-- One-row kernel inputs on the specialized affine fiber for any valid `q`. -/
  mkRowInputs : ∀ (q : ℕ)
    (hq : ∀ i : Fin numSummands,
      0 ≤ 2 * (4 * (q : ℤ) - initTwist i) - (6 * (q : ℤ) - (initDeg i : ℤ)) ∧
      0 ≤ (6 * (q : ℤ) - (initDeg i : ℤ)) - (4 * (q : ℤ) - initTwist i)),
    OneRowKernelInputs (mkAffine q hq)
  /-- Saturated sublattice `A_Z ⊆ ℤ^{n_Y}` and cleared `ℤ`-linear map `ψ : A_Z → P_D(ℤ)`. -/
  sublatticeA : ∀ (q : ℕ) (hq : _), Submodule ℤ (Fin (mkAffine q hq).n → ℤ)
  sublatticeA_saturated : ∀ (q : ℕ) (hq : _) (k : ℕ), 0 < k →
    ∀ v : Fin (mkAffine q hq).n → ℤ, k • v ∈ sublatticeA q hq → v ∈ sublatticeA q hq
  psi : ∀ (q : ℕ) (hq : _), sublatticeA q hq →ₗ[ℤ] PolyDegLe ℤ n D
  /-- Positive integer annihilating `coker(ψ)` (finite cokernel of cleared presentation). -/
  cokerBound : ∀ (q : ℕ),
    (∀ i : Fin numSummands,
      0 ≤ 2 * (4 * (q : ℤ) - initTwist i) - (6 * (q : ℤ) - (initDeg i : ℤ)) ∧
      0 ≤ (6 * (q : ℤ) - (initDeg i : ℤ)) - (4 * (q : ℤ) - initTwist i)) → ℕ
  cokerBound_pos : ∀ (q : ℕ) (hq : _), 0 < cokerBound q hq
  psi_coker_annih : ∀ (q : ℕ) (hq : _) (f : PolyDegLe ℤ n D),
    (cokerBound q hq : ℤ) • f ∈ LinearMap.range (psi q hq)
  /-- `λ` extends `v ↦ ψ(v)(1, 1)` from `A_Z` to `Λ_Y`. -/
  row_extends_eval : ∀ (q : ℕ) (hq : _) (v : sublatticeA q hq),
    ∑ i : Fin (mkAffine q hq).n, (mkRowInputs q hq).row i * v.1 i =
      evalIdentity n (psi q hq v).1
  /-- Mod-`ℓ` equivariance of `ψ` on `A_Z / ℓ A_Z` under `rhoMod` (`[B, §4.1]` inclusion). -/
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
  /-- Actual `K2`-valued dyadic translated row evaluation at `2`
  (`ψ ρ_2(γ) = χ_2(γ)^{-4q} r(g_2(γ)) ψ`) evaluated at `(1, 1)`, PLUS Zariski density of the
  `K2`-valued `g_2` orbit in `G_{K2}` (`Prop 1.2` + `[B, Lem 4.1]`):
  `C ∩ A ⊆ ψ⁻¹(I_D(G))` is **PROVED** in Lean from these two genuine facts! -/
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

end MixedMumfordTate
