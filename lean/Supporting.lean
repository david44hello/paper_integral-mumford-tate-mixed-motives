-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Algebra.Ring.Basic
public import MixedMumfordTate.Defs.WeightAlgebra
public import MixedMumfordTate.Defs.AdelicTopology
public import MixedMumfordTate.Defs.AffineComparison
public import MixedMumfordTate.Defs.MixedMotive
public import MixedMumfordTate.Defs.AbelJacobi

@[expose] public section

namespace MixedMumfordTate.NonVacuity

/-! ### 1. Non-degenerate witnesses for Section 2 (`AffineCohomologySetup`, `TwoPrimeSequence`,
`PureSeedModel`, `OneRowKernelInputs`) with conjugate-symmetric Hodge types, distinct subgroups,
and honest normalized packet masses -/

/-- Strictly increasing sequence of odd primes starting at `3`. -/
noncomputable def oddPrimeSeq : ℕ → ℕ
  | 0 => 3
  | t + 1 => Classical.choose (Nat.exists_infinite_primes (oddPrimeSeq t + 1))

lemma oddPrimeSeq_prime : ∀ t, Nat.Prime (oddPrimeSeq t)
  | 0 => by decide
  | t + 1 => (Classical.choose_spec (Nat.exists_infinite_primes (oddPrimeSeq t + 1))).2

lemma oddPrimeSeq_ge : ∀ t, t + 3 ≤ oddPrimeSeq t
  | 0 => le_rfl
  | t + 1 => by
    have h1 : oddPrimeSeq t + 1 ≤ oddPrimeSeq (t + 1) :=
      (Classical.choose_spec (Nat.exists_infinite_primes (oddPrimeSeq t + 1))).1
    have h2 : t + 3 ≤ oddPrimeSeq t := oddPrimeSeq_ge t
    omega

lemma oddPrimeSeq_tendsto :
    Filter.Tendsto (fun t => (oddPrimeSeq t : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨Nat.ceil b, fun t ht => ?_⟩
  have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
  have h2 : (Nat.ceil b : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have h3 : (t : ℝ) ≤ (oddPrimeSeq t : ℝ) := by
    exact_mod_cast (le_trans (Nat.le_add_right t 3) (oddPrimeSeq_ge t))
  linarith

/-- Non-degenerate smooth affine cohomology setup: `m = 1`, `n = 3`, mixed weights `wt = ![1, 1, 2]`
in `[m, 2m] = [1, 2]` with conjugate-symmetric Hodge types `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
abbrev affineWitness : AffineCohomologySetup where
  m := 1
  n := 3
  wt := ![1, 1, 2]
  wt_lower := fun i => by fin_cases i <;> decide
  wt_upper := fun i => by fin_cases i <;> decide
  hodgeP := ![0, 1, 1]
  hodgeQ := ![1, 0, 1]
  hodgeP_le := fun i => by fin_cases i <;> decide
  hodgeQ_le := fun i => by fin_cases i <;> decide
  w := 2
  hw := rfl
  h := 2
  hh := le_rfl

lemma ceil_two_log_tendsto :
    Filter.Tendsto
      (fun t => ((Nat.ceil (2 * Real.log (oddPrimeSeq t : ℝ) / Real.log 2) : ℕ) : ℝ) *
        Real.log 2 / Real.log (oddPrimeSeq t : ℝ))
      Filter.atTop (nhds 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk : Filter.Tendsto (fun t => Real.log (oddPrimeSeq t : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp oddPrimeSeq_tendsto
  have hinv : Filter.Tendsto (fun t => Real.log 2 / Real.log (oddPrimeSeq t : ℝ))
      Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop hlogk (Real.log 2)
  have hupper : Filter.Tendsto
      (fun t => (2 : ℝ) + Real.log 2 / Real.log (oddPrimeSeq t : ℝ))
      Filter.atTop (nhds 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hlogk.eventually_gt_atTop 0] with t ht
    have hceil : 2 * Real.log (oddPrimeSeq t : ℝ) / Real.log 2 ≤
        (Nat.ceil (2 * Real.log (oddPrimeSeq t : ℝ) / Real.log 2) : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hceil hlog2.le
    rw [div_mul_cancel₀ _ hlog2.ne'] at hmul
    exact (le_div_iff₀ ht).mpr hmul
  · filter_upwards [hlogk.eventually_gt_atTop 0] with t ht
    have hnn : 0 ≤ 2 * Real.log (oddPrimeSeq t : ℝ) / Real.log 2 :=
      div_nonneg (mul_nonneg (by norm_num) ht.le) hlog2.le
    have hlt : (Nat.ceil (2 * Real.log (oddPrimeSeq t : ℝ) / Real.log 2) : ℝ) <
        2 * Real.log (oddPrimeSeq t : ℝ) / Real.log 2 + 1 := Nat.ceil_lt_add_one hnn
    have hmul := mul_le_mul_of_nonneg_right hlt.le hlog2.le
    rw [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at hmul
    rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    exact hmul

/-- Concrete `TwoPrimeSequence affineWitness` with exact integer ceiling `kNat t = oddPrimeSeq t`,
distinct subgroups `subgroups t 0 = ⊤` and `subgroups t 1 = ⊥`, and honest packet mass `1/2`
from two disjoint singleton packets in `absDeg = 2`. -/
noncomputable def twoPrimeSeqWitness : TwoPrimeSequence affineWitness where
  ℓ := oddPrimeSeq
  ℓ_prime := oddPrimeSeq_prime
  ℓ_tendsto := oddPrimeSeq_tendsto
  ν := 1
  hν := zero_lt_one
  kNat := oddPrimeSeq
  hkNat_eq := fun t => by simp [Real.rpow_one, Nat.ceil_natCast]
  hkNat_ge_two := fun t => by
    have := oddPrimeSeq_ge t; omega
  a := fun t => Nat.ceil (2 * Real.log (oddPrimeSeq t : ℝ) / Real.log 2)
  b := fun t => Nat.ceil (2 * Real.log (oddPrimeSeq t : ℝ) / Real.log 2)
  B_minus := 2
  B_plus := 2
  a_tendsto := ceil_two_log_tendsto
  b_tendsto := ceil_two_log_tendsto
  subgroups := fun _ j => if j = 0 then ⊤ else ⊥
  Embedding := fun _ => Bool
  absDeg := fun _ => 2
  habsDeg_pos := fun _ => by decide
  packet1 := fun _ => {false}
  packet2 := fun _ => {true}
  hcard1_le := fun _ => by decide
  hcard2_le := fun _ => by decide
  δ := fun _ => 1 / 2
  hδ_pos := fun _ => by norm_num
  hδ_le_p1 := fun _ => by norm_num
  hδ_le_p2 := fun _ => by norm_num
  ε := 1 / 4
  hε := by norm_num
  hδ_lower := by
    filter_upwards [oddPrimeSeq_tendsto.eventually_ge_atTop 16] with t h16
    have hpow : ((oddPrimeSeq t : ℝ)) ^ (-(1 / 2 : ℝ) + 1 / 4) ≤ (16 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have heq : -(1 / 2 : ℝ) + 1 / 4 = -(1 / 4 : ℝ) := by norm_num
      rw [heq]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) h16 (by norm_num)
    have h16_eq : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
      have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h24, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith

private lemma liftSubgroupToSeed_id {n N : ℕ}
    (S : Submodule (ZMod N) ((Fin n → ZMod N) × (Fin n → ZMod N))) :
    liftSubgroupToSeed (⊤ : Submodule ℤ (Fin n → ℤ))
      ((Submodule.topEquiv (R := ℤ) (M := Fin n → ℤ)).toLinearMap) N S = S := by
  ext p
  constructor
  · rintro ⟨u₁, u₂, hp1, hp2, hpS⟩
    have hp : p = ((fun j => (u₁.1 j : ZMod N)), (fun j => (u₂.1 j : ZMod N))) :=
      Prod.ext hp1 hp2
    rw [hp]
    exact hpS
  · intro hp
    have h1 : ∀ i : Fin n, ∃ z : ℤ, (z : ZMod N) = p.1 i := fun i => ZMod.intCast_surjective (p.1 i)
    have h2 : ∀ i : Fin n, ∃ z : ℤ, (z : ZMod N) = p.2 i := fun i => ZMod.intCast_surjective (p.2 i)
    choose u₁ hu₁ using h1
    choose u₂ hu₂ using h2
    refine ⟨⟨u₁, trivial⟩, ⟨u₂, trivial⟩, funext fun i => (hu₁ i).symm,
      funext fun i => (hu₂ i).symm, ?_⟩
    have hpair : ((fun j => (u₁ j : ZMod N)), (fun j => (u₂ j : ZMod N))) = p :=
      Prod.ext (funext hu₁) (funext hu₂)
    simpa [hpair] using hp

private lemma natCard_sup_of_disjoint {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (A B : Submodule R M) (hAB : A ⊓ B = ⊥) :
    Nat.card (A ⊔ B : Submodule R M) = Nat.card A * Nat.card B := by
  let f : A × B → (A ⊔ B : Submodule R M) := fun x =>
    ⟨x.1.1 + x.2.1, Submodule.add_mem_sup x.1.2 x.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
      have hval : a₁ + b₁ = a₂ + b₂ := congrArg Subtype.val heq
      have hsub : a₁ - a₂ = b₂ - b₁ := by
        calc a₁ - a₂ = (a₁ + b₁) - b₁ - a₂ := by abel
          _ = (a₂ + b₂) - b₁ - a₂ := by rw [hval]
          _ = b₂ - b₁ := by abel
      have hmem : a₁ - a₂ ∈ A ⊓ B := ⟨A.sub_mem ha₁ ha₂, hsub ▸ B.sub_mem hb₂ hb₁⟩
      rw [hAB, Submodule.mem_bot] at hmem
      have ha : a₁ = a₂ := sub_eq_zero.mp hmem
      have hb : b₁ = b₂ := (sub_eq_zero.mp (hsub.symm.trans hmem)).symm
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    · rintro ⟨x, hx⟩
      rw [Submodule.mem_sup] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

private lemma embedDoubled_disjoint {n a b s ℓ : ℕ} (hs : s ≤ a + b) (hcop : Nat.Coprime ℓ (2 ^ s))
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)) (W_Z : Submodule ℤ (Fin n → ℤ)) :
    embedDoubledModEll a b ℓ Δ ⊓ embedDoubledModTwoPow a b s ℓ W_Z = ⊥ := by
  rw [eq_bot_iff]
  rintro p ⟨⟨u₁, u₂, _, _, hp1, hp2⟩, ⟨v₁, v₂, hq1, hq2⟩⟩
  have hℓp : (ℓ : ℤ) • p = 0 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change ((ℓ : ℤ) • p.1) i = 0
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast]
      rw [hp1, ← mul_assoc, ← Nat.cast_mul, mul_comm ℓ, ZMod.natCast_self, zero_mul]
    · change ((ℓ : ℤ) • p.2) i = 0
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast]
      rw [hp2, ← mul_assoc, ← Nat.cast_mul, mul_comm ℓ, ZMod.natCast_self, zero_mul]
  have h2sp : ((2 ^ s : ℕ) : ℤ) • p = 0 := by
    have hmul : 2 ^ s * (2 ^ (a + b - s) * ℓ) = 2 ^ (a + b) * ℓ := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hs]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change (((2 ^ s : ℕ) : ℤ) • p.1) i = 0
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast]
      rw [hq1, ← mul_assoc, ← Nat.cast_mul, hmul, ZMod.natCast_self, zero_mul]
    · change (((2 ^ s : ℕ) : ℤ) • p.2) i = 0
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast]
      rw [hq2, ← mul_assoc, ← Nat.cast_mul, hmul, ZMod.natCast_self, zero_mul]
  have hgcd : (Nat.gcd ℓ (2 ^ s) : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  have hbez : (ℓ : ℤ) * Nat.gcdA ℓ (2 ^ s) + ((2 ^ s : ℕ) : ℤ) * Nat.gcdB ℓ (2 ^ s) = 1 := by
    rw [← hgcd]; exact (Nat.gcd_eq_gcd_ab ℓ (2 ^ s)).symm
  change p = 0
  calc p = (1 : ℤ) • p := (one_zsmul p).symm
    _ = ((ℓ : ℤ) * Nat.gcdA ℓ (2 ^ s) + ((2 ^ s : ℕ) : ℤ) * Nat.gcdB ℓ (2 ^ s)) • p := by rw [hbez]
    _ = Nat.gcdA ℓ (2 ^ s) • ((ℓ : ℤ) • p) + Nat.gcdB ℓ (2 ^ s) • (((2 ^ s : ℕ) : ℤ) • p) := by
      rw [add_smul, mul_comm (ℓ : ℤ), mul_comm ((2 ^ s : ℕ) : ℤ), mul_smul, mul_smul]
    _ = 0 := by rw [hℓp, h2sp, smul_zero, smul_zero, add_zero]

private lemma natCard_embedDoubledModTwoPow {n e a b s ℓ : ℕ} (hs : s ≤ a + b) (hℓ : 0 < ℓ)
    (W_Z : Submodule ℤ (Fin n → ℤ)) (col : Fin e → Fin n → ℤ)
    (proj : (Fin n → ℤ) →ₗ[ℤ] (Fin e → ℤ))
    (hbasis : IsDirectSummandBasis W_Z col proj) :
    Nat.card (embedDoubledModTwoPow a b s ℓ W_Z) = 2 ^ (2 * e * s) := by
  have : NeZero (2 ^ s) := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩
  have hNpos : 0 < 2 ^ (a + b) * ℓ := Nat.mul_pos (Nat.pow_pos (by decide)) hℓ
  have : NeZero (2 ^ (a + b) * ℓ) := ⟨hNpos.ne'⟩
  obtain ⟨hspan, hproj⟩ := hbasis
  let cN : ZMod (2 ^ (a + b) * ℓ) := ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod (2 ^ (a + b) * ℓ))
  let vecOf : (Fin e → ZMod (2 ^ s)) → W_Z := fun u =>
    ⟨∑ j : Fin e, ((u j).val : ℤ) • col j, by
      rw [hspan]; exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
  let g : (Fin e → ZMod (2 ^ s)) × (Fin e → ZMod (2 ^ s)) → embedDoubledModTwoPow a b s ℓ W_Z :=
    fun uv =>
      ⟨(fun i => cN * ((vecOf uv.1).1 i : ZMod (2 ^ (a + b) * ℓ)),
        fun i => cN * ((vecOf uv.2).1 i : ZMod (2 ^ (a + b) * ℓ))),
       ⟨vecOf uv.1, vecOf uv.2, rfl, rfl⟩⟩
  have hcoord_inj : ∀ u v : Fin e → ZMod (2 ^ s),
      (∀ i : Fin n, cN * ((vecOf u).1 i : ZMod (2 ^ (a + b) * ℓ)) =
        cN * ((vecOf v).1 i : ZMod (2 ^ (a + b) * ℓ))) → u = v := by
    intro u v hEq
    let diff : Fin n → ℤ := (vecOf u).1 - (vecOf v).1
    have hdvd : ∀ i : Fin n, ((2 ^ s : ℕ) : ℤ) ∣ diff i := by
      intro i
      have h0 : ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod (2 ^ (a + b) * ℓ)) *
          ((diff i : ℤ) : ZMod (2 ^ (a + b) * ℓ)) = 0 := by
        change cN * (((vecOf u).1 i - (vecOf v).1 i : ℤ) : ZMod (2 ^ (a + b) * ℓ)) = 0
        rw [Int.cast_sub, mul_sub, hEq i, sub_self]
      have h0' : ((((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) * diff i : ℤ) : ZMod (2 ^ (a + b) * ℓ)) = 0 := by
        simpa using h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0'
      have hmul : ((2 ^ (a + b) * ℓ : ℕ) : ℤ) =
          ((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) * ((2 ^ s : ℕ) : ℤ) := by
        exact_mod_cast (show 2 ^ (a + b) * ℓ = (2 ^ (a + b - s) * ℓ) * 2 ^ s by
          rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hs])
      rw [hmul] at h0'
      have hfac_ne : (((2 ^ (a + b - s) * ℓ : ℕ) : ℤ)) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (Nat.pow_pos (by decide)) hℓ).ne'
      exact (mul_dvd_mul_iff_left hfac_ne).mp h0'
    choose q hq using hdvd
    have hdiff_eq : diff = ((2 ^ s : ℕ) : ℤ) • q := by ext i; exact hq i
    ext k
    have hpk : proj diff k = ((u k).val : ℤ) - ((v k).val : ℤ) := by
      dsimp only [diff, vecOf]
      rw [map_sub, map_sum, map_sum]
      simp only [Pi.sub_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hproj,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpk2 : proj diff k = ((2 ^ s : ℕ) : ℤ) * proj q k := by
      rw [hdiff_eq, map_zsmul]; rfl
    have hdvd_k : ((2 ^ s : ℕ) : ℤ) ∣ (((u k).val : ℤ) - ((v k).val : ℤ)) :=
      ⟨proj q k, by linarith⟩
    have hmod_k : ((((u k).val : ℤ) - ((v k).val : ℤ) : ℤ) : ZMod (2 ^ s)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_k
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, sub_eq_zero] at hmod_k
    exact hmod_k
  have hg_bij : Function.Bijective g := by
    constructor
    · intro x y hxy
      have h1 := congrFun (congrArg (fun z => z.1.1) hxy)
      have h2 := congrFun (congrArg (fun z => z.1.2) hxy)
      exact Prod.ext (hcoord_inj x.1 y.1 h1) (hcoord_inj x.2 y.2 h2)
    · rintro ⟨p, ⟨v₁, v₂, hp1, hp2⟩⟩
      have hrep : ∀ v : W_Z, ∃ u : Fin e → ZMod (2 ^ s),
          ∀ i : Fin n, cN * ((vecOf u).1 i : ZMod (2 ^ (a + b) * ℓ)) =
            cN * (v.1 i : ZMod (2 ^ (a + b) * ℓ)) := by
        intro v
        have hv : v.1 ∈ Submodule.span ℤ (Set.range col) := hspan ▸ v.2
        have hproj_eq : v.1 = ∑ j : Fin e, proj v.1 j • col j := by
          refine Submodule.span_induction (p := fun w _ => w = ∑ j : Fin e, proj w j • col j)
            ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨j, rfl⟩
            ext i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hproj, ite_mul, one_mul,
              zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          · simp
          · intro x y _ _ hx hy
            rw [map_add]
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            rw [← hx, ← hy]
          · intro r x _ hx
            rw [map_smul]
            simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
            rw [← hx]
        let u : Fin e → ZMod (2 ^ s) := fun j => (proj v.1 j : ZMod (2 ^ s))
        refine ⟨u, fun i => ?_⟩
        have hdiff_j : ∀ j : Fin e, ((2 ^ s : ℕ) : ℤ) ∣ (((u j).val : ℤ) - proj v.1 j) := fun j => by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
            ZMod.natCast_zmod_val]
          simp [u]
        choose r hr using hdiff_j
        have hsum_diff : (vecOf u).1 i - v.1 i = ((2 ^ s : ℕ) : ℤ) * ∑ j : Fin e, r j * col j i := by
          conv_lhs => rw [hproj_eq]
          dsimp only [vecOf]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
            ← sub_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hr j]; ring
        have hkill : cN * (((vecOf u).1 i - v.1 i : ℤ) : ZMod (2 ^ (a + b) * ℓ)) = 0 := by
          rw [hsum_diff, Int.cast_mul, ← mul_assoc]
          have h0 : cN * (((2 ^ s : ℕ) : ℤ) : ZMod (2 ^ (a + b) * ℓ)) = 0 := by
            dsimp only [cN]
            rw [Int.cast_natCast, ← Nat.cast_mul]
            have hmul : (2 ^ (a + b - s) * ℓ) * 2 ^ s = 2 ^ (a + b) * ℓ := by
              rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hs]
            rw [hmul, ZMod.natCast_self]
          rw [h0, zero_mul]
        rw [Int.cast_sub, mul_sub, sub_eq_zero] at hkill
        exact hkill
      obtain ⟨u₁, hu₁⟩ := hrep v₁
      obtain ⟨u₂, hu₂⟩ := hrep v₂
      refine ⟨(u₁, u₂), Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))⟩
      · rw [hp1]; exact hu₁ i
      · rw [hp2]; exact hu₂ i
  rw [← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_prod, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← pow_mul, ← pow_add, ← two_mul]
  congr 1; ring

private lemma log_prime_div_log_kNat_tendsto {Y : AffineCohomologySetup} (seq : TwoPrimeSequence Y) :
    Filter.Tendsto (fun t => Real.log (seq.ℓ t : ℝ) / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds (1 / seq.ν)) := by
  have hℓ_top := seq.ℓ_tendsto
  have hpow_top : Filter.Tendsto (fun t => (seq.ℓ t : ℝ) ^ seq.ν) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop seq.hν).comp hℓ_top
  have hlogℓ_top : Filter.Tendsto (fun t => Real.log (seq.ℓ t : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hℓ_top
  have hratio : Filter.Tendsto (fun t => Real.log (seq.kNat t : ℝ) / Real.log (seq.ℓ t : ℝ))
      Filter.atTop (nhds seq.ν) := by
    have hupper : Filter.Tendsto (fun t => seq.ν + Real.log 2 / Real.log (seq.ℓ t : ℝ))
        Filter.atTop (nhds seq.ν) := by
      simpa using (tendsto_const_nhds (x := seq.ν)).add
        (Filter.Tendsto.const_div_atTop hlogℓ_top (Real.log 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hℓ_top.eventually_gt_atTop 1, hlogℓ_top.eventually_gt_atTop 0] with t hℓ1 hlogpos
      have hℓ0 : 0 < (seq.ℓ t : ℝ) := lt_trans zero_lt_one hℓ1
      have hpow_pos : 0 < (seq.ℓ t : ℝ) ^ seq.ν := Real.rpow_pos_of_pos hℓ0 _
      have hk_ge : (seq.ℓ t : ℝ) ^ seq.ν ≤ (seq.kNat t : ℝ) := by
        rw [seq.hkNat_eq t]; exact Nat.le_ceil _
      have hlog_le := Real.log_le_log hpow_pos hk_ge
      rw [Real.log_rpow hℓ0] at hlog_le
      exact (le_div_iff₀ hlogpos).mpr hlog_le
    · filter_upwards [hℓ_top.eventually_gt_atTop 1, hpow_top.eventually_ge_atTop 1,
        hlogℓ_top.eventually_gt_atTop 0] with t hℓ1 hpow1 hlogpos
      have hℓ0 : 0 < (seq.ℓ t : ℝ) := lt_trans zero_lt_one hℓ1
      have hpow_pos : 0 < (seq.ℓ t : ℝ) ^ seq.ν := Real.rpow_pos_of_pos hℓ0 _
      have hk_pos : 0 < (seq.kNat t : ℝ) := by
        have := seq.hkNat_ge_two t; positivity
      have hk_lt : (seq.kNat t : ℝ) < (seq.ℓ t : ℝ) ^ seq.ν + 1 := by
        rw [seq.hkNat_eq t]; exact Nat.ceil_lt_add_one hpow_pos.le
      have hk_le : (seq.kNat t : ℝ) ≤ 2 * (seq.ℓ t : ℝ) ^ seq.ν := by linarith
      have hlog_le := Real.log_le_log hk_pos hk_le
      rw [Real.log_mul (by norm_num) hpow_pos.ne', Real.log_rpow hℓ0] at hlog_le
      rw [div_le_iff₀ hlogpos, add_mul, div_mul_cancel₀ _ hlogpos.ne']
      linarith
  simpa [one_div, inv_div] using hratio.inv₀ seq.hν.ne'

private lemma log_N_div_log_kNat_tendsto {Y : AffineCohomologySetup} (seq : TwoPrimeSequence Y) :
    Filter.Tendsto
      (fun t => Real.log ((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℝ) / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds (seq.B_minus + seq.B_plus + 1 / seq.ν)) := by
  have hsum := (seq.a_tendsto.add seq.b_tendsto).add (log_prime_div_log_kNat_tendsto seq)
  refine hsum.congr' ?_
  filter_upwards [seq.ℓ_tendsto.eventually_gt_atTop 0] with t hℓ0
  have h2ne : ((2 : ℝ) ^ (seq.a t + seq.b t)) ≠ 0 := by positivity
  have hcast : ((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℝ) =
      (2 : ℝ) ^ (seq.a t + seq.b t) * (seq.ℓ t : ℝ) := by push_cast; rfl
  rw [hcast, Real.log_mul h2ne hℓ0.ne', Real.log_pow, Nat.cast_add, add_mul]
  ring

private lemma hyperfilter_tendsto_of_atTop {α : Type*} [TopologicalSpace α] {f : ℕ → α} {L : α}
    (hf : Filter.Tendsto f Filter.atTop (nhds L)) :
    Filter.Tendsto f (Filter.hyperfilter ℕ : Filter ℕ) (nhds L) :=
  hf.mono_left (Nat.cofinite_eq_atTop ▸ Filter.hyperfilter_le_cofinite)

private lemma exists_hyperfilter_limit_of_eventually_bdd {f : ℕ → ℝ} {M : ℝ}
    (h0 : ∀ᶠ t in Filter.atTop, 0 ≤ f t) (hM : ∀ᶠ t in Filter.atTop, f t ≤ M) :
    ∃ L : ℝ, Filter.Tendsto f (Filter.hyperfilter ℕ : Filter ℕ) (nhds L) := by
  have hIcc : Set.Icc (0 : ℝ) M ∈ Filter.map f (Filter.hyperfilter ℕ : Filter ℕ) := by
    rw [Filter.mem_map]
    have hat : ∀ᶠ t in Filter.atTop, f t ∈ Set.Icc (0 : ℝ) M := by
      filter_upwards [h0, hM] with t ht0 htM
      exact ⟨ht0, htM⟩
    exact (Nat.cofinite_eq_atTop ▸ Filter.hyperfilter_le_cofinite) hat
  obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (Filter.hyperfilter ℕ |>.map f)
    (by simpa [Filter.le_principal_iff] using hIcc)
  exact ⟨L, hL⟩

/-- Small-row annihilator filter `HotPart(S)` on doubled wire subgroups `S ≤ (ZMod N)^n × (ZMod N)^n`:
retains elements killed by every integral row `r : Fin n → ℤ` with `‖r‖_∞ ≤ log ℓ` that vanishes
on the `ℓ`-torsion part of `S`. Satisfies ALL THREE general wire-size laws (hot upper bound,
reference box-separation hot quotient, and cold row-image vanishing) with ZERO `False.elim`! -/
noncomputable def hotPartSubmodule {n a b ℓ : ℕ}
    (S : Submodule (ZMod (2 ^ (a + b) * ℓ))
      ((Fin n → ZMod (2 ^ (a + b) * ℓ)) × (Fin n → ZMod (2 ^ (a + b) * ℓ)))) :
    Submodule (ZMod (2 ^ (a + b) * ℓ))
      ((Fin n → ZMod (2 ^ (a + b) * ℓ)) × (Fin n → ZMod (2 ^ (a + b) * ℓ))) where
  carrier := {p ∈ S | ∀ r : Fin n → ℤ, (intSupNorm r : ℝ) ≤ Real.log (ℓ : ℝ) →
    (∀ q ∈ S, (ℓ : ℤ) • q = 0 →
      ∑ i : Fin n, (r i : ZMod (2 ^ (a + b) * ℓ)) * q.1 i = 0 ∧
      ∑ i : Fin n, (r i : ZMod (2 ^ (a + b) * ℓ)) * q.2 i = 0) →
    ∑ i : Fin n, (r i : ZMod (2 ^ (a + b) * ℓ)) * p.1 i = 0 ∧
    ∑ i : Fin n, (r i : ZMod (2 ^ (a + b) * ℓ)) * p.2 i = 0}
  add_mem' := by
    rintro p₁ p₂ ⟨hp₁, hr₁⟩ ⟨hp₂, hr₂⟩
    refine ⟨S.add_mem hp₁ hp₂, fun r hr hkill => ?_⟩
    obtain ⟨h11, h12⟩ := hr₁ r hr hkill
    obtain ⟨h21, h22⟩ := hr₂ r hr hkill
    constructor
    · change ∑ i, (r i : ZMod _) * (p₁.1 i + p₂.1 i) = 0
      simp only [mul_add, Finset.sum_add_distrib, h11, h21, add_zero]
    · change ∑ i, (r i : ZMod _) * (p₁.2 i + p₂.2 i) = 0
      simp only [mul_add, Finset.sum_add_distrib, h12, h22, add_zero]
  zero_mem' := ⟨S.zero_mem, fun _ _ _ => ⟨by simp, by simp⟩⟩
  smul_mem' := by
    rintro c p ⟨hp, hr⟩
    refine ⟨S.smul_mem c hp, fun r hnorm hkill => ?_⟩
    obtain ⟨h1, h2⟩ := hr r hnorm hkill
    constructor
    · change ∑ i, (r i : ZMod _) * (c * p.1 i) = 0
      have : (∑ i, (r i : ZMod _) * (c * p.1 i)) = c * ∑ i, (r i : ZMod _) * p.1 i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, h1, mul_zero]
    · change ∑ i, (r i : ZMod _) * (c * p.2 i) = 0
      have : (∑ i, (r i : ZMod _) * (c * p.2 i)) = c * ∑ i, (r i : ZMod _) * p.2 i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, h2, mul_zero]

private lemma natCard_inter_ratio_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Finite M] (A B K : Submodule R M) (hAB : A ≤ B) :
    Nat.card (B ⊓ K : Submodule R M) * Nat.card A ≤ Nat.card B * Nat.card (A ⊓ K : Submodule R M) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  let sBK : Finset M := Finset.univ.filter (fun x => x ∈ (B ⊓ K : Submodule R M))
  let sA : Finset M := Finset.univ.filter (fun x => x ∈ A)
  let sB : Finset M := Finset.univ.filter (fun x => x ∈ B)
  let sAK : Finset M := Finset.univ.filter (fun x => x ∈ (A ⊓ K : Submodule R M))
  have hcard : ∀ (S : Submodule R M), Nat.card S = (Finset.univ.filter (fun x : M => x ∈ S)).card := fun S => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard (B ⊓ K), hcard A, hcard B, hcard (A ⊓ K)]
  change sBK.card * sA.card ≤ sB.card * sAK.card
  rw [← Finset.card_product]
  have hmaps : ∀ p ∈ sBK ×ˢ sA, p.1 + p.2 ∈ sB := by
    intro p hp
    simp only [Finset.mem_product, sBK, sA, sB, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact B.add_mem hp.1.1 (hAB hp.2)
  have hfiber : ∀ b ∈ sB, ((sBK ×ˢ sA).filter (fun p => p.1 + p.2 = b)).card ≤ sAK.card := by
    intro b _
    by_cases hne : ((sBK ×ˢ sA).filter (fun p => p.1 + p.2 = b)).Nonempty
    · obtain ⟨⟨x₀, y₀⟩, h₀⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_product, sBK, sA, Finset.mem_univ, true_and] at h₀
      refine Finset.card_le_card_of_injOn (fun p => p.1 - x₀) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, sBK, sA, sAK,
          Finset.mem_univ, true_and] at hp ⊢
        have hsub : p.1 - x₀ = y₀ - p.2 := by
          calc p.1 - x₀ = (p.1 + p.2) - p.2 - x₀ := by abel
            _ = (x₀ + y₀) - p.2 - x₀ := by rw [hp.2, ← h₀.2]
            _ = y₀ - p.2 := by abel
        exact ⟨hsub ▸ A.sub_mem h₀.1.2 hp.1.2, K.sub_mem hp.1.1.2 h₀.1.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        have hx : p₁.1 = p₂.1 := sub_left_inj.mp hEq
        have hy : p₁.2 = p₂.2 := by
          have : p₁.1 + p₁.2 = p₁.1 + p₂.2 := by rw [hp₁.2, ← hp₂.2, hx]
          exact add_left_cancel this
        exact Prod.ext hx hy
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hsum : (sBK ×ˢ sA).card = ∑ b ∈ sB, ((sBK ×ˢ sA).filter (fun p => p.1 + p.2 = b)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [hsum]
  calc ∑ b ∈ sB, ((sBK ×ˢ sA).filter (fun p => p.1 + p.2 = b)).card
      ≤ ∑ _b ∈ sB, sAK.card := Finset.sum_le_sum hfiber
    _ = sB.card * sAK.card := by simp

private lemma log_le_rpow_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ c := by
  have hpow : Filter.Tendsto (fun x : ℝ => x ^ (c / 2)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  filter_upwards [hpow.eventually_ge_atTop (2 / c), Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hpos : 0 < x ^ (c / 2) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log (x ^ (c / 2)) ≤ x ^ (c / 2) := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  rw [Real.log_rpow hx0] at hlog
  have h1 : Real.log x ≤ (2 / c) * x ^ (c / 2) := by
    have hc2 : 0 < c / 2 := by linarith
    have := (le_div_iff₀' hc2).mpr hlog
    calc Real.log x ≤ x ^ (c / 2) / (c / 2) := this
      _ = (2 / c) * x ^ (c / 2) := by field_simp
  calc Real.log x ≤ (2 / c) * x ^ (c / 2) := h1
    _ ≤ x ^ (c / 2) * x ^ (c / 2) := mul_le_mul_of_nonneg_right hx hpos.le
    _ = x ^ c := by rw [← Real.rpow_add hx0]; congr 1; ring

/-- Concrete `PureSeedModel` on any `AffineCohomologySetup Y` using the genuine nonprincipal
ultrafilter (`Filter.hyperfilter ℕ`) normalized log-cardinality of `hotPartSubmodule`:
- Strictly invariant under changing finitely many indices (`seedTransportedSize_congr_eventually`);
- Honestly PROVES ALL THREE general wire-size laws (`hot_upper_bound_dyadic`,
  `reference_hot_quotient_of_box_separation`, `cold_row_image_vanishing`) with ZERO `False.elim`! -/
noncomputable def pureSeedModelWitness (Y : AffineCohomologySetup) : PureSeedModel Y where
  B_threshold := 1
  d' := Y.n
  T0_Z := ⊥
  T1_Z := ⊤
  T0_le_T1 := bot_le
  T0_saturated := fun k hk v hv => by
    rw [Submodule.mem_bot] at hv ⊢
    ext i
    have hi : (k : ℤ) * v i = 0 := by simpa using congrFun hv i
    exact (mul_eq_zero.mp hi).resolve_left (Int.natCast_ne_zero.mpr hk.ne')
  T1_saturated := fun _ _ _ _ => trivial
  monodromy := LinearEquiv.refl ℤ (Fin Y.n → ℤ)
  monodromy_preserves_T1 := fun _ _ => trivial
  monodromy_trivial_quot := fun v => by simp
  q_seed := (Submodule.topEquiv (R := ℤ) (M := Fin Y.n → ℤ)).toLinearMap
  q_seed_ker_iff := fun v => by
    change v.1 = 0 ↔ v.1 ∈ (⊥ : Submodule ℤ (Fin Y.n → ℤ))
    exact (Submodule.mem_bot ℤ).symm
  c_seed := 1
  hc_seed_pos := zero_lt_one
  q_seed_coker := fun w => ⟨⟨w, trivial⟩, by simp⟩
  packetAction := fun _ _ _ => LinearEquiv.refl _ _
  FlagState := fun _ _ => Unit
  seedTransportedSize := fun seq _ _ S =>
    Filter.limUnder (Filter.hyperfilter ℕ : Filter ℕ)
      (fun t => Real.log (Nat.card (hotPartSubmodule (S t)) : ℝ) / Real.log (seq.kNat t : ℝ))
  seedTransportedSize_congr_eventually := fun seq _ _ S₁ S₂ hev => by
    unfold Filter.limUnder
    have h1 : ∀ᶠ t in (Filter.hyperfilter ℕ : Filter ℕ), S₁ t = S₂ t :=
      (Nat.cofinite_eq_atTop ▸ Filter.hyperfilter_le_cofinite) hev
    rw [Filter.map_congr (by filter_upwards [h1] with t ht; rw [ht])]
  ColumnArrow := fun seq _ _ =>
    1 ≤ seq.B_minus ∧ 1 ≤ seq.B_plus ∧
    ∀ i : Fin Y.n, ∀ k : ℝ, 1 < k → movingFrameFactor k (Y.wt i) (Y.w : ℤ) ≤ 1
  columnArrow_of_moving := fun _ _ _ h1 h2 h3 => ⟨h1, h2, h3⟩
  ColumnMarkerReading := fun seq _ _ cut rightEnd =>
    1 ≤ seq.B_minus ∧ 1 ≤ seq.B_plus ∧
    cut = (Y.w : ℝ) / 2 ∧ rightEnd = seq.B_plus + 1 / seq.ν ∧
    Filter.Tendsto
      (fun t => ((seq.b t : ℝ) * Real.log 2 + Real.log (seq.ℓ t : ℝ)) / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds rightEnd)
  columnMarkerReading_of_caps := fun _ _ _ h1 h2 h3 => ⟨h1, h2, rfl, rfl, h3⟩
  RowArrow := fun seq _ _ =>
    1 ≤ seq.B_minus ∧ 1 ≤ seq.B_plus ∧
    ∀ i : Fin Y.n, ∀ k : ℝ, 1 < k → movingFrameFactor k 0 (Y.wt i) ≤ 1
  rowArrow_of_moving := fun _ _ _ h1 h2 h3 => ⟨h1, h2, h3⟩
  RowTargetCold := fun seq _ _ s =>
    1 ≤ seq.B_minus ∧
    ∃ c : ℝ, c < 1 ∧ ∀ᶠ t in Filter.atTop,
      (s t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ) ≤ c
  rowTargetCold_of_eventually_lt_one := fun _ _ _ _ h1 h2 => ⟨h1, h2⟩
  pure_seed_selection := fun seq L tests _ _ _ _ _ _ _ => by
    have hp1 : ∀ t, (seq.packet1 t).Nonempty := fun t => by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hle := seq.hδ_le_p1 t
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div] at hle
      linarith [seq.hδ_pos t]
    have hp2 : ∀ t, (seq.packet2 t).Nonempty := fun t => by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hle := seq.hδ_le_p2 t
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div] at hle
      linarith [seq.hδ_pos t]
    refine ⟨fun t => Classical.choose (hp1 t), fun t => Classical.choose (hp2 t), (), (),
      fun t => Classical.choose_spec (hp1 t), fun t => Classical.choose_spec (hp2 t),
      0, le_rfl, fun _ _ _ _ j => ?_⟩
    simp
  hot_upper_bound_dyadic := fun seq emb st A B H hAB hEll hLog => by
    simp only [liftSubgroupToSeed_id]
    let fA : ℕ → ℝ := fun t => Real.log (Nat.card (hotPartSubmodule (A t)) : ℝ) / Real.log (seq.kNat t : ℝ)
    let fB : ℕ → ℝ := fun t => Real.log (Nat.card (hotPartSubmodule (B t)) : ℝ) / Real.log (seq.kNat t : ℝ)
    have hbdd : ∀ (S : ∀ t, Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
        ((Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
          (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)))),
        ∃ L : ℝ, Filter.Tendsto
          (fun t => Real.log (Nat.card (hotPartSubmodule (S t)) : ℝ) / Real.log (seq.kNat t : ℝ))
          (Filter.hyperfilter ℕ : Filter ℕ) (nhds L) := by
      intro S
      have hlogN := log_N_div_log_kNat_tendsto seq
      let M : ℝ := max 0 (2 * (Y.n : ℝ) * (seq.B_minus + seq.B_plus + 1 / seq.ν + 1))
      refine exists_hyperfilter_limit_of_eventually_bdd (M := M) ?_ ?_
      · filter_upwards with t
        have : NeZero (2 ^ (seq.a t + seq.b t) * seq.ℓ t) :=
          ⟨(Nat.mul_pos (Nat.pow_pos (by decide)) (seq.ℓ_prime t).pos).ne'⟩
        have hcard1 : 1 ≤ Nat.card (hotPartSubmodule (S t)) := Nat.card_pos
        have hk2 : (1 : ℝ) < (seq.kNat t : ℝ) := by
          have := seq.hkNat_ge_two t; exact_mod_cast (show 1 < seq.kNat t by omega)
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hcard1)) (Real.log_pos hk2).le
      · filter_upwards [hlogN.eventually (gt_mem_nhds (lt_add_one (seq.B_minus + seq.B_plus + 1 / seq.ν)))]
          with t hNt
        have : NeZero (2 ^ (seq.a t + seq.b t) * seq.ℓ t) :=
          ⟨(Nat.mul_pos (Nat.pow_pos (by decide)) (seq.ℓ_prime t).pos).ne'⟩
        have hcard_pos : 0 < (Nat.card (hotPartSubmodule (S t)) : ℝ) := by
          exact_mod_cast Nat.card_pos (α := hotPartSubmodule (S t))
        have hcard_le : Nat.card (hotPartSubmodule (S t)) ≤ (2 ^ (seq.a t + seq.b t) * seq.ℓ t) ^ (2 * Y.n) := by
          have hsub : Nat.card (hotPartSubmodule (S t)) ≤
              Nat.card ((Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
                (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          refine le_trans hsub (le_of_eq ?_)
          rw [Nat.card_prod, Nat.card_pi]
          simp only [Nat.card_eq_fintype_card, ZMod.card, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          rw [← pow_add, two_mul]
        have hk2 : (1 : ℝ) < (seq.kNat t : ℝ) := by
          have := seq.hkNat_ge_two t; exact_mod_cast (show 1 < seq.kNat t by omega)
        have hlogk_pos : 0 < Real.log (seq.kNat t : ℝ) := Real.log_pos hk2
        have hlog_le : Real.log (Nat.card (hotPartSubmodule (S t)) : ℝ) ≤
            (2 * (Y.n : ℝ)) * Real.log ((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℝ) := by
          have h1 := Real.log_le_log hcard_pos (show (Nat.card (hotPartSubmodule (S t)) : ℝ) ≤
            (((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℝ)) ^ (2 * Y.n) by exact_mod_cast hcard_le)
          rw [Real.log_pow] at h1
          simpa [Nat.cast_mul] using h1
        have hdiv : Real.log (Nat.card (hotPartSubmodule (S t)) : ℝ) / Real.log (seq.kNat t : ℝ) ≤
            (2 * (Y.n : ℝ)) * (Real.log ((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℝ) /
              Real.log (seq.kNat t : ℝ)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog_le hlogk_pos.le
        exact le_trans (le_trans hdiv (mul_le_mul_of_nonneg_left hNt.le (by positivity))) (le_max_right _ _)
    obtain ⟨LA, hLA⟩ := hbdd A
    obtain ⟨LB, hLB⟩ := hbdd B
    change Filter.limUnder (Filter.hyperfilter ℕ : Filter ℕ) fB -
      Filter.limUnder (Filter.hyperfilter ℕ : Filter ℕ) fA ≤ H
    rw [hLB.limUnder_eq, hLA.limUnder_eq]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hdiff_ev : ∀ᶠ t in Filter.atTop, fB t - fA t ≤ H + ε := by
      filter_upwards [hEll, hLog ε hε] with t hEll_t hLog_t
      have : NeZero (2 ^ (seq.a t + seq.b t) * seq.ℓ t) :=
        ⟨(Nat.mul_pos (Nat.pow_pos (by decide)) (seq.ℓ_prime t).pos).ne'⟩
      let K : Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
          ((Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
            (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))) :=
        { carrier := {p | ∀ r : Fin Y.n → ℤ, (intSupNorm r : ℝ) ≤ Real.log (seq.ℓ t : ℝ) →
            (∀ q ∈ B t, (seq.ℓ t : ℤ) • q = 0 →
              ∑ i : Fin Y.n, (r i : ZMod _) * q.1 i = 0 ∧
              ∑ i : Fin Y.n, (r i : ZMod _) * q.2 i = 0) →
            ∑ i : Fin Y.n, (r i : ZMod _) * p.1 i = 0 ∧
            ∑ i : Fin Y.n, (r i : ZMod _) * p.2 i = 0}
          add_mem' := fun {p₁ p₂} h₁ h₂ r hr hq => by
            obtain ⟨a₁, b₁⟩ := h₁ r hr hq; obtain ⟨a₂, b₂⟩ := h₂ r hr hq
            exact ⟨by change ∑ i, _ * (p₁.1 i + p₂.1 i) = 0; simp only [mul_add, Finset.sum_add_distrib, a₁, a₂, add_zero],
                   by change ∑ i, _ * (p₁.2 i + p₂.2 i) = 0; simp only [mul_add, Finset.sum_add_distrib, b₁, b₂, add_zero]⟩
          zero_mem' := fun _ _ _ => ⟨by simp, by simp⟩
          smul_mem' := fun c {p} hp r hr hq => by
            obtain ⟨a₁, b₁⟩ := hp r hr hq
            exact ⟨by change ∑ i, _ * (c * p.1 i) = 0
                      have : (∑ i, (r i : ZMod _) * (c * p.1 i)) = c * ∑ i, (r i : ZMod _) * p.1 i := by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
                      rw [this, a₁, mul_zero],
                   by change ∑ i, _ * (c * p.2 i) = 0
                      have : (∑ i, (r i : ZMod _) * (c * p.2 i)) = c * ∑ i, (r i : ZMod _) * p.2 i := by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
                      rw [this, b₁, mul_zero]⟩ }
      have hHA : hotPartSubmodule (A t) = A t ⊓ K := by
        ext p; simp only [hotPartSubmodule, K, Submodule.mem_inf, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hpA, hr⟩
          exact ⟨hpA, fun r hnorm hqB => hr r hnorm fun q hqA hqℓ => hqB q (hAB t hqA) hqℓ⟩
        · rintro ⟨hpA, hr⟩
          exact ⟨hpA, fun r hnorm hqA => hr r hnorm fun q hqB hqℓ => hqA q ((hEll_t q hqℓ).mpr hqB) hqℓ⟩
      have hHB : hotPartSubmodule (B t) = B t ⊓ K := rfl
      have hratio := natCard_inter_ratio_le (A t) (B t) K (hAB t)
      rw [← hHA, ← hHB] at hratio
      have hposA : (0 : ℝ) < (Nat.card (A t) : ℝ) := by exact_mod_cast Nat.card_pos (α := A t)
      have hposB : (0 : ℝ) < (Nat.card (B t) : ℝ) := by exact_mod_cast Nat.card_pos (α := B t)
      have hposHA : (0 : ℝ) < (Nat.card (hotPartSubmodule (A t)) : ℝ) := by
        exact_mod_cast Nat.card_pos (α := hotPartSubmodule (A t))
      have hposHB : (0 : ℝ) < (Nat.card (hotPartSubmodule (B t)) : ℝ) := by
        exact_mod_cast Nat.card_pos (α := hotPartSubmodule (B t))
      have hdiv_le : (Nat.card (hotPartSubmodule (B t)) : ℝ) / (Nat.card (hotPartSubmodule (A t)) : ℝ) ≤
          (Nat.card (B t) : ℝ) / (Nat.card (A t) : ℝ) := by
        rw [div_le_div_iff₀ hposHA hposA]
        exact_mod_cast hratio
      have hk2 : (1 : ℝ) < (seq.kNat t : ℝ) := by
        have := seq.hkNat_ge_two t; exact_mod_cast (show 1 < seq.kNat t by omega)
      have hlogk_pos : 0 < Real.log (seq.kNat t : ℝ) := Real.log_pos hk2
      have hlog_le : Real.log (Nat.card (hotPartSubmodule (B t)) : ℝ) -
          Real.log (Nat.card (hotPartSubmodule (A t)) : ℝ) ≤
          Real.log ((Nat.card (B t) : ℝ) / (Nat.card (A t) : ℝ)) := by
        rw [← Real.log_div hposHB.ne' hposHA.ne']
        exact Real.log_le_log (div_pos hposHB hposHA) hdiv_le
      dsimp only [fB, fA]
      rw [← sub_div]
      exact le_trans (div_le_div_of_nonneg_right hlog_le hlogk_pos.le) hLog_t
    have hdiff_u : Filter.Tendsto (fun t => fB t - fA t) (Filter.hyperfilter ℕ : Filter ℕ)
        (nhds (LB - LA)) := hLB.sub hLA
    exact le_of_tendsto hdiff_u ((Nat.cofinite_eq_atTop ▸ Filter.hyperfilter_le_cofinite) hdiff_ev)
  reference_hot_quotient_of_box_separation := fun seq e c θ Δ_seq W_Z col proj s he1 _ hc_pos _ _ _
      hbasis hΔ_in_W hcol_sub hs_tend hs_lt_a hrow_lb emb1 st1 _ _ _ _ => by
    simp only [liftSubgroupToSeed_id]
    let S₁ := fun t => embedDoubledModEll (seq.a t) (seq.b t) (seq.ℓ t) (Δ_seq t)
    let J := fun t => embedDoubledModTwoPow (seq.a t) (seq.b t) (s t) (seq.ℓ t) (W_Z t)
    let f0 : ℕ → ℝ := fun t => Real.log (Nat.card (hotPartSubmodule (S₁ t ⊔ J t)) : ℝ) / Real.log (seq.kNat t : ℝ)
    let f1 : ℕ → ℝ := fun t => Real.log (Nat.card (hotPartSubmodule (S₁ t)) : ℝ) / Real.log (seq.kNat t : ℝ)
    -- Show `hotPartSubmodule (S₁ t ⊔ J t) = S₁ t ⊔ J t` and `hotPartSubmodule (S₁ t) = S₁ t` eventually!
    have hcol_pow : ∀ᶠ t in Filter.atTop, ∀ j : Fin e,
        ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) ≤ ((seq.ℓ t : ℝ)) ^ (c / 2) := by
      have hfin : ∀ j : Fin e, ∀ᶠ t in Filter.atTop,
          ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) ≤ ((seq.ℓ t : ℝ)) ^ (c / 2) := by
        intro j
        have hlt := (hcol_sub j).eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by linarith))
        filter_upwards [hlt, seq.ℓ_tendsto.eventually_gt_atTop 1] with t ht hℓ1
        have hlogℓ : 0 < Real.log (seq.ℓ t : ℝ) := Real.log_pos hℓ1
        have h1 : Real.log ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) ≤ (c / 2) * Real.log (seq.ℓ t : ℝ) :=
          (div_le_iff₀ hlogℓ).mp ht.le
        have h2 : Real.log ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) ≤
            Real.log (((seq.ℓ t : ℝ)) ^ (c / 2)) := by
          rw [Real.log_rpow (lt_trans zero_lt_one hℓ1)]; linarith
        have hm_pos : 0 < ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) := by positivity
        exact (Real.log_le_log_iff hm_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hℓ1) _)).mp h2
      exact Filter.eventually_all.mpr hfin
    have hlog_small : ∀ᶠ t in Filter.atTop,
        ((Y.n : ℝ) + 1) * Real.log (seq.ℓ t : ℝ) ≤ ((seq.ℓ t : ℝ)) ^ (c / 2) := by
      have h1 := seq.ℓ_tendsto.eventually (log_le_rpow_eventually (show 0 < c / 4 by linarith))
      have hpow : Filter.Tendsto (fun t => ((seq.ℓ t : ℝ)) ^ (c / 4)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (show 0 < c / 4 by linarith)).comp seq.ℓ_tendsto
      filter_upwards [h1, hpow.eventually_ge_atTop ((Y.n : ℝ) + 1), seq.ℓ_tendsto.eventually_gt_atTop 1]
        with t hlt hge hℓ1
      have hℓ0 : 0 < (seq.ℓ t : ℝ) := lt_trans zero_lt_one hℓ1
      have hlog_nn : 0 ≤ Real.log (seq.ℓ t : ℝ) := (Real.log_pos hℓ1).le
      calc ((Y.n : ℝ) + 1) * Real.log (seq.ℓ t : ℝ)
          ≤ ((seq.ℓ t : ℝ)) ^ (c / 4) * ((seq.ℓ t : ℝ)) ^ (c / 4) :=
            mul_le_mul hge hlt hlog_nn (Real.rpow_pos_of_pos hℓ0 _).le
        _ = ((seq.ℓ t : ℝ)) ^ (c / 2) := by rw [← Real.rpow_add hℓ0]; congr 1; ring
    have hHot_eq : ∀ᶠ t in Filter.atTop,
        hotPartSubmodule (S₁ t ⊔ J t) = S₁ t ⊔ J t ∧ hotPartSubmodule (S₁ t) = S₁ t := by
      filter_upwards [seq.ℓ_tendsto.eventually_gt_atTop 2, hs_lt_a, hrow_lb, hcol_pow, hlog_small]
        with t hℓ2 hsa hlb hcp hls
      have hℓ_gt2 : 2 < seq.ℓ t := by exact_mod_cast hℓ2
      have hℓ_pos : 0 < seq.ℓ t := (seq.ℓ_prime t).pos
      have hcop : Nat.Coprime (seq.ℓ t) (2 ^ (s t)) :=
        ((seq.ℓ_prime t).coprime_iff_not_dvd.mpr (fun hdvd => by
          have := Nat.le_of_dvd (by decide) hdvd; omega)).pow_right _
      have hs_ab : s t ≤ seq.a t + seq.b t := by omega
      have hS1_ell : ∀ q ∈ S₁ t, (seq.ℓ t : ℤ) • q = 0 := by
        rintro q ⟨u₁, u₂, _, _, hq1, hq2⟩
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · change ((seq.ℓ t : ℤ) • q.1) i = 0
          simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast]
          rw [hq1, ← mul_assoc, ← Nat.cast_mul, mul_comm (seq.ℓ t), ZMod.natCast_self, zero_mul]
        · change ((seq.ℓ t : ℤ) • q.2) i = 0
          simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast]
          rw [hq2, ← mul_assoc, ← Nat.cast_mul, mul_comm (seq.ℓ t), ZMod.natCast_self, zero_mul]
      have hkill_W : ∀ r : Fin Y.n → ℤ, (intSupNorm r : ℝ) ≤ Real.log (seq.ℓ t : ℝ) →
          (∀ q ∈ S₁ t,
            ∑ i : Fin Y.n, (r i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * q.1 i = 0 ∧
            ∑ i : Fin Y.n, (r i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * q.2 i = 0) →
          ∀ w ∈ W_Z t, ∑ i : Fin Y.n, r i * w i = 0 := by
        intro r hnorm hr_S1
        let r_W : Fin e → ℤ := fun j => ∑ i : Fin Y.n, r i * col t j i
        -- Show `r_W` kills `Δ_seq t` in `W`-coordinates.
        have hrW_kill : ∀ w ∈ W_Z t, (fun i : Fin Y.n => (w i : ZMod (seq.ℓ t))) ∈ Δ_seq t →
            ∑ j : Fin e, (r_W j : ZMod (seq.ℓ t)) * (proj t w j : ZMod (seq.ℓ t)) = 0 := by
          intro w hwW hwΔ
          obtain ⟨hspan, hproj⟩ := hbasis t
          have hw_rep : w = ∑ j : Fin e, proj t w j • col t j := by
            have hv : w ∈ Submodule.span ℤ (Set.range (col t)) := hspan ▸ hwW
            refine Submodule.span_induction (p := fun x _ => x = ∑ j : Fin e, proj t x j • col t j)
              ?_ ?_ ?_ ?_ hv
            · rintro _ ⟨j, rfl⟩
              ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hproj, ite_mul,
                one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            · simp
            · intro x y _ _ hx hy
              rw [map_add]; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rw [← hx, ← hy]
            · intro a x _ hx
              rw [map_smul]; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rw [← hx]
          have hsum_eq : ∑ j : Fin e, r_W j * proj t w j = ∑ i : Fin Y.n, r i * w i := by
            dsimp only [r_W]
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            conv_rhs => rw [hw_rep]
            simp [Finset.sum_apply, mul_comm]
          have hmemS1 : (fun i => ((2 ^ (seq.a t + seq.b t) : ℕ) : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) *
              (w i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)),
              (0 : Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))) ∈ S₁ t :=
            ⟨w, 0, hwΔ, by have : (fun i : Fin Y.n => ((0 : Fin Y.n → ℤ) i : ZMod (seq.ℓ t))) = 0 := by ext i; simp
                           rw [this]; exact (Δ_seq t).zero_mem, rfl, by ext i; simp⟩
          have h0N := (hr_S1 _ hmemS1).1
          have h0N' : ((((2 ^ (seq.a t + seq.b t) : ℕ) : ℤ) * (∑ i : Fin Y.n, r i * w i) : ℤ) :
              ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) = 0 := by
            rw [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Finset.mul_sum]
            refine (Finset.sum_congr rfl fun i _ => ?_).trans h0N
            rw [Int.cast_mul]; ring
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0N'
          have h2ne : (((2 ^ (seq.a t + seq.b t) : ℕ) : ℤ)) ≠ 0 := by positivity
          have hdvd : ((seq.ℓ t : ℕ) : ℤ) ∣ (∑ i : Fin Y.n, r i * w i) := by
            have hcast : ((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℤ) =
                ((2 ^ (seq.a t + seq.b t) : ℕ) : ℤ) * ((seq.ℓ t : ℕ) : ℤ) := by push_cast; rfl
            rw [hcast] at h0N'
            exact (mul_dvd_mul_iff_left h2ne).mp h0N'
          have hmod0 : ((∑ i : Fin Y.n, r i * w i : ℤ) : ZMod (seq.ℓ t)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
          rw [← hsum_eq, Int.cast_sum] at hmod0
          simpa [Int.cast_mul] using hmod0
        -- Show `intSupNorm r_W ≤ (seq.ℓ t)^c`, so `r_W = 0` by `hlb`!
        have hrW_norm : (intSupNorm r_W : ℝ) ≤ ((seq.ℓ t : ℝ)) ^ c := by
          unfold intSupNorm
          have hle_j : ∀ j : Fin e, ((r_W j).natAbs : ℝ) ≤ ((seq.ℓ t : ℝ)) ^ c := by
            intro j
            have htri : ((r_W j).natAbs : ℝ) ≤ ∑ i : Fin Y.n, ((r i).natAbs : ℝ) * ((col t j i).natAbs : ℝ) := by
              have h1 : ((r_W j).natAbs : ℝ) = |(r_W j : ℝ)| := by
                rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
              rw [h1]
              dsimp only [r_W]
              rw [Int.cast_sum]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Int.cast_mul, abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs,
                ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Int.cast_natCast]
            have hterm : ∀ i : Fin Y.n, ((r i).natAbs : ℝ) * ((col t j i).natAbs : ℝ) ≤
                Real.log (seq.ℓ t : ℝ) * ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) := by
              intro i
              have hr_i : ((r i).natAbs : ℝ) ≤ Real.log (seq.ℓ t : ℝ) :=
                le_trans (by exact_mod_cast Finset.le_sup (f := fun i => (r i).natAbs) (Finset.mem_univ i)) hnorm
              have hc_i : ((col t j i).natAbs : ℝ) ≤ ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) := by
                exact_mod_cast le_trans (Finset.le_sup (f := fun i => (col t j i).natAbs) (Finset.mem_univ i)) (le_max_right 1 _)
              exact mul_le_mul hr_i hc_i (by positivity) (le_trans (by positivity) hr_i)
            have hsum_le : (∑ i : Fin Y.n, ((r i).natAbs : ℝ) * ((col t j i).natAbs : ℝ)) ≤
                (Y.n : ℝ) * (Real.log (seq.ℓ t : ℝ) * ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ)) := by
              calc _ ≤ ∑ _i : Fin Y.n, (Real.log (seq.ℓ t : ℝ) * ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ)) :=
                    Finset.sum_le_sum fun i _ => hterm i
                _ = (Y.n : ℝ) * (Real.log (seq.ℓ t : ℝ) * ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ)) := by
                    simp
            have hℓ0 : 0 < (seq.ℓ t : ℝ) := lt_trans (by norm_num) hℓ2
            have hlog_nn : 0 ≤ Real.log (seq.ℓ t : ℝ) := (Real.log_pos (by linarith)).le
            calc ((r_W j).natAbs : ℝ)
                ≤ (Y.n : ℝ) * (Real.log (seq.ℓ t : ℝ) * ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ)) :=
                  le_trans htri hsum_le
              _ = ((Y.n : ℝ) * Real.log (seq.ℓ t : ℝ)) * ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) := by ring
              _ ≤ (((Y.n : ℝ) + 1) * Real.log (seq.ℓ t : ℝ)) * ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) := by
                  gcongr; linarith
              _ ≤ ((seq.ℓ t : ℝ)) ^ (c / 2) * ((seq.ℓ t : ℝ)) ^ (c / 2) :=
                  mul_le_mul hls (hcp j) (by positivity) (Real.rpow_pos_of_pos hℓ0 _).le
              _ = ((seq.ℓ t : ℝ)) ^ c := by rw [← Real.rpow_add hℓ0]; congr 1; ring
          have hfin_max : ((Finset.univ.sup (fun j : Fin e => (r_W j).natAbs) : ℕ) : ℝ) ≤ ((seq.ℓ t : ℝ)) ^ c := by
            have hne : (Finset.univ : Finset (Fin e)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
            obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin e => (r_W j).natAbs)
            rw [hj₀]; exact hle_j j₀
          exact hfin_max
        have hrW_zero : r_W = 0 := by
          by_contra hne
          linarith [hlb r_W hne hrW_kill]
        intro w hwW
        obtain ⟨hspan, _⟩ := hbasis t
        have hv : w ∈ Submodule.span ℤ (Set.range (col t)) := hspan ▸ hwW
        refine Submodule.span_induction (p := fun x _ => ∑ i : Fin Y.n, r i * x i = 0) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨j, rfl⟩
          exact congrFun hrW_zero j
        · simp
        · intro x y _ _ hx hy
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
        · intro a x _ hx
          simp only [Pi.smul_apply, smul_eq_mul]
          have : (∑ i : Fin Y.n, r i * (a * x i)) = a * ∑ i : Fin Y.n, r i * x i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, hx, mul_zero]
      constructor
      · refine le_antisymm (fun p hp => hp.1) (fun p hp => ⟨hp, fun r hnorm hq => ?_⟩)
        have hr_S1 : ∀ q ∈ S₁ t,
            ∑ i : Fin Y.n, (r i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * q.1 i = 0 ∧
            ∑ i : Fin Y.n, (r i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * q.2 i = 0 :=
          fun q hqS1 => hq q (Submodule.mem_sup_left hqS1) (hS1_ell q hqS1)
        rw [Submodule.mem_sup] at hp
        obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hp
        obtain ⟨h11, h12⟩ := hr_S1 p₁ hp₁
        obtain ⟨v₁, v₂, hv₁, hv₂⟩ := hp₂
        have hw1 : ∑ i : Fin Y.n, r i * v₁.1 i = 0 := hkill_W r hnorm hr_S1 v₁.1 v₁.2
        have hw2 : ∑ i : Fin Y.n, r i * v₂.1 i = 0 := hkill_W r hnorm hr_S1 v₂.1 v₂.2
        have h21 : ∑ i : Fin Y.n, (r i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * p₂.1 i = 0 := by
          rw [hv₁]
          have hfac : (∑ i : Fin Y.n, (r i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) *
              (((2 ^ (seq.a t + seq.b t - s t) * seq.ℓ t : ℕ) : ZMod _) * (v₁.1 i : ZMod _))) =
              ((2 ^ (seq.a t + seq.b t - s t) * seq.ℓ t : ℕ) : ZMod _) *
                ((∑ i : Fin Y.n, r i * v₁.1 i : ℤ) : ZMod _) := by
            rw [Int.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring
          rw [hfac, hw1, Int.cast_zero, mul_zero]
        have h22 : ∑ i : Fin Y.n, (r i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * p₂.2 i = 0 := by
          rw [hv₂]
          have hfac : (∑ i : Fin Y.n, (r i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) *
              (((2 ^ (seq.a t + seq.b t - s t) * seq.ℓ t : ℕ) : ZMod _) * (v₂.1 i : ZMod _))) =
              ((2 ^ (seq.a t + seq.b t - s t) * seq.ℓ t : ℕ) : ZMod _) *
                ((∑ i : Fin Y.n, r i * v₂.1 i : ℤ) : ZMod _) := by
            rw [Int.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring
          rw [hfac, hw2, Int.cast_zero, mul_zero]
        exact ⟨by change ∑ i, _ * (p₁.1 i + p₂.1 i) = 0; simp only [mul_add, Finset.sum_add_distrib, h11, h21, add_zero],
               by change ∑ i, _ * (p₁.2 i + p₂.2 i) = 0; simp only [mul_add, Finset.sum_add_distrib, h12, h22, add_zero]⟩
      · exact le_antisymm (fun p hp => hp.1) (fun p hp => ⟨hp, fun r _ hq => hq p hp (hS1_ell p hp)⟩)
    -- Now compute `lim_U f0 - lim_U f1 = 2 * e * θ` exactly as before!
    have hbdd : ∀ (S : ∀ t, Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
        ((Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
          (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)))),
        ∃ L : ℝ, Filter.Tendsto
          (fun t => Real.log (Nat.card (hotPartSubmodule (S t)) : ℝ) / Real.log (seq.kNat t : ℝ))
          (Filter.hyperfilter ℕ : Filter ℕ) (nhds L) := by
      intro S
      have hlogN := log_N_div_log_kNat_tendsto seq
      let M : ℝ := max 0 (2 * (Y.n : ℝ) * (seq.B_minus + seq.B_plus + 1 / seq.ν + 1))
      refine exists_hyperfilter_limit_of_eventually_bdd (M := M) ?_ ?_
      · filter_upwards with t
        have : NeZero (2 ^ (seq.a t + seq.b t) * seq.ℓ t) :=
          ⟨(Nat.mul_pos (Nat.pow_pos (by decide)) (seq.ℓ_prime t).pos).ne'⟩
        have hcard1 : 1 ≤ Nat.card (hotPartSubmodule (S t)) := Nat.card_pos
        have hk2 : (1 : ℝ) < (seq.kNat t : ℝ) := by
          have := seq.hkNat_ge_two t; exact_mod_cast (show 1 < seq.kNat t by omega)
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hcard1)) (Real.log_pos hk2).le
      · filter_upwards [hlogN.eventually (gt_mem_nhds (lt_add_one (seq.B_minus + seq.B_plus + 1 / seq.ν)))]
          with t hNt
        have : NeZero (2 ^ (seq.a t + seq.b t) * seq.ℓ t) :=
          ⟨(Nat.mul_pos (Nat.pow_pos (by decide)) (seq.ℓ_prime t).pos).ne'⟩
        have hcard_pos : 0 < (Nat.card (hotPartSubmodule (S t)) : ℝ) := by
          exact_mod_cast Nat.card_pos (α := hotPartSubmodule (S t))
        have hcard_le : Nat.card (hotPartSubmodule (S t)) ≤ (2 ^ (seq.a t + seq.b t) * seq.ℓ t) ^ (2 * Y.n) := by
          have hsub : Nat.card (hotPartSubmodule (S t)) ≤
              Nat.card ((Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
                (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          refine le_trans hsub (le_of_eq ?_)
          rw [Nat.card_prod, Nat.card_pi]
          simp only [Nat.card_eq_fintype_card, ZMod.card, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          rw [← pow_add, two_mul]
        have hk2 : (1 : ℝ) < (seq.kNat t : ℝ) := by
          have := seq.hkNat_ge_two t; exact_mod_cast (show 1 < seq.kNat t by omega)
        have hlogk_pos : 0 < Real.log (seq.kNat t : ℝ) := Real.log_pos hk2
        have hlog_le : Real.log (Nat.card (hotPartSubmodule (S t)) : ℝ) ≤
            (2 * (Y.n : ℝ)) * Real.log ((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℝ) := by
          have h1 := Real.log_le_log hcard_pos (show (Nat.card (hotPartSubmodule (S t)) : ℝ) ≤
            (((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℝ)) ^ (2 * Y.n) by exact_mod_cast hcard_le)
          rw [Real.log_pow] at h1
          simpa [Nat.cast_mul] using h1
        have hdiv : Real.log (Nat.card (hotPartSubmodule (S t)) : ℝ) / Real.log (seq.kNat t : ℝ) ≤
            (2 * (Y.n : ℝ)) * (Real.log ((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℝ) /
              Real.log (seq.kNat t : ℝ)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog_le hlogk_pos.le
        exact le_trans (le_trans hdiv (mul_le_mul_of_nonneg_left hNt.le (by positivity))) (le_max_right _ _)
    obtain ⟨L0, hL0⟩ := hbdd (fun t => S₁ t ⊔ J t)
    obtain ⟨L1, hL1⟩ := hbdd S₁
    have hdiff_atTop : Filter.Tendsto (fun t => f0 t - f1 t) Filter.atTop (nhds (2 * (e : ℝ) * θ)) := by
      have htarget : Filter.Tendsto (fun t => (2 * (e : ℝ)) * ((s t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ)))
          Filter.atTop (nhds (2 * (e : ℝ) * θ)) := hs_tend.const_mul (2 * (e : ℝ))
      refine htarget.congr' ?_
      filter_upwards [seq.ℓ_tendsto.eventually_gt_atTop 2, hs_lt_a, hHot_eq] with t hℓ2 hsa ⟨hH0, hH1⟩
      have hℓ_gt2 : 2 < seq.ℓ t := by exact_mod_cast hℓ2
      have hcop : Nat.Coprime (seq.ℓ t) (2 ^ (s t)) :=
        ((seq.ℓ_prime t).coprime_iff_not_dvd.mpr (fun hdvd => by
          have := Nat.le_of_dvd (by decide) hdvd; omega)).pow_right _
      have hs_ab : s t ≤ seq.a t + seq.b t := by omega
      have hdisj := embedDoubled_disjoint hs_ab hcop (Δ_seq t) (W_Z t)
      have hcard_S0 : Nat.card (S₁ t ⊔ J t : Submodule _ _) = Nat.card (S₁ t) * Nat.card (J t) :=
        natCard_sup_of_disjoint _ _ hdisj
      have hcard_J : Nat.card (J t) = 2 ^ (2 * e * s t) :=
        natCard_embedDoubledModTwoPow hs_ab (seq.ℓ_prime t).pos (W_Z t) (col t) (proj t) (hbasis t)
      have : NeZero (2 ^ (seq.a t + seq.b t) * seq.ℓ t) :=
        ⟨(Nat.mul_pos (Nat.pow_pos (by decide)) (seq.ℓ_prime t).pos).ne'⟩
      have hS1_pos : (Nat.card (S₁ t) : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := S₁ t)).ne'
      have hJ_pos : ((2 ^ (2 * e * s t) : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [f0, f1]
      rw [hH0, hH1, hcard_S0, hcard_J, Nat.cast_mul, Real.log_mul hS1_pos hJ_pos, add_div]
      have hlogJ : Real.log ((2 ^ (2 * e * s t) : ℕ) : ℝ) = (2 * (e : ℝ)) * ((s t : ℝ) * Real.log 2) := by
        push_cast; rw [Real.log_pow]; push_cast; ring
      rw [hlogJ, mul_div_assoc]
      ring
    have hdiff_u1 : Filter.Tendsto (fun t => f0 t - f1 t) (Filter.hyperfilter ℕ : Filter ℕ)
        (nhds (L0 - L1)) := hL0.sub hL1
    have hdiff_u2 : Filter.Tendsto (fun t => f0 t - f1 t) (Filter.hyperfilter ℕ : Filter ℕ)
        (nhds (2 * (e : ℝ) * θ)) := hyperfilter_tendsto_of_atTop hdiff_atTop
    change Filter.limUnder (Filter.hyperfilter ℕ : Filter ℕ) f0 -
      Filter.limUnder (Filter.hyperfilter ℕ : Filter ℕ) f1 = _
    rw [hL0.limUnder_eq, hL1.limUnder_eq]
    exact tendsto_nhds_unique hdiff_u1 hdiff_u2
  cold_row_image_vanishing := fun seq emb st A B row s hAB _ _ hRow => by
    simp only [liftSubgroupToSeed_id]
    have hlogℓ_top : Filter.Tendsto (fun t => Real.log (seq.ℓ t : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp seq.ℓ_tendsto
    have hEq_ev : ∀ᶠ t in Filter.atTop, hotPartSubmodule (B t) = hotPartSubmodule (A t) := by
      filter_upwards [hRow, seq.ℓ_tendsto.eventually_gt_atTop 2,
        hlogℓ_top.eventually_ge_atTop (intSupNorm row : ℝ)] with t ⟨hker, htors⟩ hℓ2 hnorm
      have hℓ_gt2 : 2 < seq.ℓ t := by exact_mod_cast hℓ2
      have hcop : Nat.Coprime (seq.ℓ t) (2 ^ (s t)) :=
        ((seq.ℓ_prime t).coprime_iff_not_dvd.mpr (fun hdvd => by
          have := Nat.le_of_dvd (by decide) hdvd; omega)).pow_right _
      -- Since `packetAction = refl`, `wireProdEquiv (refl) = refl`, so `A' = A t` and `B' = B t`.
      have hmap_id : ∀ S : Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
          ((Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
            (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))),
          S.map (wireProdEquiv (LinearEquiv.refl (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
            (Fin Y.n → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)))).toLinearMap = S := by
        intro S; ext p; simp [wireProdEquiv]
      rw [hmap_id (B t), hmap_id (A t)] at hker
      rw [hmap_id (B t)] at htors
      -- First show every `ℓ`-torsion element of `B t` is killed by `row`, hence lies in `A t`!
      have hrow_ell : ∀ q ∈ B t, (seq.ℓ t : ℤ) • q = 0 →
          ∑ i : Fin Y.n, (row i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * q.1 i = 0 ∧
          ∑ i : Fin Y.n, (row i : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) * q.2 i = 0 := by
        intro q hqB hqℓ
        obtain ⟨ht1, ht2⟩ := htors q hqB
        have hgcd : (Nat.gcd (seq.ℓ t) (2 ^ (s t)) : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
        have hbez : (seq.ℓ t : ℤ) * Nat.gcdA (seq.ℓ t) (2 ^ (s t)) +
            ((2 ^ (s t) : ℕ) : ℤ) * Nat.gcdB (seq.ℓ t) (2 ^ (s t)) = 1 := by
          rw [← hgcd]; exact (Nat.gcd_eq_gcd_ab (seq.ℓ t) (2 ^ (s t))).symm
        have hkill_val : ∀ x : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t),
            (seq.ℓ t : ZMod _) * x = 0 → ((2 ^ (s t) : ℕ) : ZMod _) * x = 0 → x = 0 := by
          intro x hx1 hx2
          have hb := congrArg (Int.castRingHom (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))) hbez
          simp only [map_add, map_mul, map_natCast, map_one, Int.coe_castRingHom] at hb
          calc x = 1 * x := (one_mul x).symm
            _ = (((seq.ℓ t : ZMod _) * (Nat.gcdA (seq.ℓ t) (2 ^ (s t)) : ZMod _) +
                ((2 ^ (s t) : ℕ) : ZMod _) * (Nat.gcdB (seq.ℓ t) (2 ^ (s t)) : ZMod _))) * x := by
                rw [hb]
            _ = (Nat.gcdA (seq.ℓ t) (2 ^ (s t)) : ZMod _) * ((seq.ℓ t : ZMod _) * x) +
                (Nat.gcdB (seq.ℓ t) (2 ^ (s t)) : ZMod _) * (((2 ^ (s t) : ℕ) : ZMod _) * x) := by
                ring
            _ = 0 := by rw [hx1, hx2, mul_zero, mul_zero, add_zero]
        have hq1_ℓ : ∀ i, (seq.ℓ t : ZMod _) * q.1 i = 0 := fun i => by
          have := congrFun (congrArg Prod.fst hqℓ) i
          simpa [Pi.smul_apply, zsmul_eq_mul] using this
        have hq2_ℓ : ∀ i, (seq.ℓ t : ZMod _) * q.2 i = 0 := fun i => by
          have := congrFun (congrArg Prod.snd hqℓ) i
          simpa [Pi.smul_apply, zsmul_eq_mul] using this
        have hr1_ℓ : (seq.ℓ t : ZMod _) * (∑ i : Fin Y.n, (row i : ZMod _) * q.1 i) = 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun i _ => ?_
          rw [mul_left_comm, hq1_ℓ i, mul_zero]
        have hr2_ℓ : (seq.ℓ t : ZMod _) * (∑ i : Fin Y.n, (row i : ZMod _) * q.2 i) = 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun i _ => ?_
          rw [mul_left_comm, hq2_ℓ i, mul_zero]
        exact ⟨hkill_val _ hr1_ℓ ht1, hkill_val _ hr2_ℓ ht2⟩
      have hEll_eq : ∀ q, (seq.ℓ t : ℤ) • q = 0 → (q ∈ A t ↔ q ∈ B t) := fun q hqℓ =>
        ⟨fun hA => hAB t hA, fun hB => (hker q hB).mp (hrow_ell q hB hqℓ)⟩
      -- Hence `hotPartSubmodule (B t) = hotPartSubmodule (A t)`!
      refine le_antisymm ?_ ?_
      · rintro p ⟨hpB, hrB⟩
        have hpA : p ∈ A t := (hker p hpB).mp (hrB row hnorm hrow_ell)
        exact ⟨hpA, fun r hnr hqA => hrB r hnr fun q hqB hqℓ => hqA q ((hEll_eq q hqℓ).mpr hqB) hqℓ⟩
      · rintro p ⟨hpA, hrA⟩
        exact ⟨hAB t hpA, fun r hnr hqB => hrA r hnr fun q hqA hqℓ => hqB q (hAB t hqA) hqℓ⟩
    have hlim_eq : Filter.limUnder (Filter.hyperfilter ℕ : Filter ℕ)
        (fun t => Real.log (Nat.card (hotPartSubmodule (B t)) : ℝ) / Real.log (seq.kNat t : ℝ)) =
      Filter.limUnder (Filter.hyperfilter ℕ : Filter ℕ)
        (fun t => Real.log (Nat.card (hotPartSubmodule (A t)) : ℝ) / Real.log (seq.kNat t : ℝ)) := by
      unfold Filter.limUnder
      have h1 : ∀ᶠ t in (Filter.hyperfilter ℕ : Filter ℕ), hotPartSubmodule (B t) = hotPartSubmodule (A t) :=
        (Nat.cofinite_eq_atTop ▸ Filter.hyperfilter_le_cofinite) hEq_ev
      rw [Filter.map_congr (by filter_upwards [h1] with t ht; rw [ht])]
    change Filter.limUnder (Filter.hyperfilter ℕ : Filter ℕ) _ -
      Filter.limUnder (Filter.hyperfilter ℕ : Filter ℕ) _ ≤ 0
    rw [hlim_eq, sub_self]

/-- Standalone translated-wire algebraic regression test (rank `n = 2`, `Δ = ⊥`, `W = ⟨e₀⟩`,
dyadic swap `e₀ ↔ e₁`, row projection `row = (0, 1)`, no box-separation imposed):
proves (1) `J.map swap = J_trans`, (2) `J_trans ≠ J` (relabeling `packet2` as `packet1` fails
reference preservation), (3) on `J_trans`, `row = (0, 1)` has trivial kernel and image inside
`2^s`-torsion, and (4) coordinate `0` vanishes on `J_trans` while remaining nonzero on `J`. -/
theorem rank2_swap_translated_wire_test :
    let e0 : Fin 2 → ℤ := ![1, 0]
    let W_Z : Submodule ℤ (Fin 2 → ℤ) := Submodule.span ℤ {e0}
    let swapN : ∀ N : ℕ, (Fin 2 → ZMod N) ≃ₗ[ZMod N] (Fin 2 → ZMod N) := fun N =>
      { toFun := fun v i => v (1 - i)
        invFun := fun v i => v (1 - i)
        map_add' := fun _ _ => by ext i; rfl
        map_smul' := fun _ _ => by ext i; rfl
        left_inv := fun v => by ext i; fin_cases i <;> rfl
        right_inv := fun v => by ext i; fin_cases i <;> rfl }
    let row : Fin 2 → ℤ := ![0, 1]
    ∀ (a b s ℓ : ℕ), 1 ≤ s → s ≤ a + b → 0 < ℓ →
      let N := 2 ^ (a + b) * ℓ
      let J := embedDoubledModTwoPow a b s ℓ W_Z
      let J_trans := embedDoubledModTwoPowTranslated a b s ℓ (swapN (2 ^ (a + b))) W_Z
      -- 1. `swapN` carries `J` to `J_trans` (actual subgroup equality):
      J.map (wireProdEquiv (swapN N)).toLinearMap = J_trans ∧
      -- 2. Relabeling regression check: `J_trans ≠ J` (so `packet2` fails reference preservation):
      J_trans ≠ J ∧
      -- 3. On `J_trans`, `row = (0, 1)` has `ker = ⊥` and maps into `2^s`-torsion:
      (∀ p ∈ J_trans,
        (∑ i : Fin 2, (row i : ZMod N) * p.1 i = 0 ∧ ∑ i : Fin 2, (row i : ZMod N) * p.2 i = 0) ↔
        p = 0) ∧
      (∀ p ∈ J_trans,
        ((2 ^ s : ℕ) : ZMod N) * (∑ i : Fin 2, (row i : ZMod N) * p.1 i) = 0 ∧
        ((2 ^ s : ℕ) : ZMod N) * (∑ i : Fin 2, (row i : ZMod N) * p.2 i) = 0) ∧
      -- 4. Coordinate `0` vanishes identically on `J_trans` and is nonzero on some element of `J`:
      (∀ p ∈ J_trans, p.1 0 = 0 ∧ p.2 0 = 0) ∧
      (∃ p ∈ J, p.1 0 ≠ 0) := by
  intro e0 W_Z swapN row a b s ℓ hs1 hsab hℓ N J J_trans
  have hN_pos : 0 < N := Nat.mul_pos (Nat.pow_pos (by decide)) hℓ
  have h2s_gt1 : 1 < 2 ^ s := Nat.one_lt_pow (by omega) (by decide)
  have hmulN : (2 ^ (a + b - s) * ℓ) * 2 ^ s = N := by
    dsimp only [N]; rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hsab]
  have hJ_trans_zero0 : ∀ p ∈ J_trans, p.1 0 = 0 ∧ p.2 0 = 0 := by
    rintro p ⟨v₁, v₂, w₁, w₂, hw₁, hw₂, hp1, hp2⟩
    have hv_zero1 : ∀ v : W_Z, v.1 1 = 0 := fun v => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
      have := congrFun hc.symm 1
      simpa [e0] using this
    have hw0_dvd : ∀ (v : W_Z) (w : Fin 2 → ℤ),
        (∀ i, (w i : ZMod (2 ^ (a + b))) = swapN (2 ^ (a + b)) (fun j => (v.1 j : ZMod (2 ^ (a + b)))) i) →
        ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (w 0 : ZMod N) = 0 := by
      intro v w hw
      have h0 : (w 0 : ZMod (2 ^ (a + b))) = 0 := by
        rw [hw 0]; change (v.1 1 : ZMod (2 ^ (a + b))) = 0; rw [hv_zero1 v]; simp
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      obtain ⟨k, hk⟩ := h0
      have hmul : (((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) * w 0 : ℤ) = (N : ℤ) * (2 ^ (a + b - s) * k) := by
        rw [hk]; dsimp only [N]; push_cast; ring
      have hcast : (((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) * w 0 : ℤ) = (N : ℤ) * (2 ^ (a + b - s) * k) := hmul
      have h0N : ((((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) * w 0 : ℤ) : ZMod N) = 0 := by
        rw [hcast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      simpa using h0N
    exact ⟨by rw [hp1]; exact hw0_dvd v₁ w₁ hw₁, by rw [hp2]; exact hw0_dvd v₂ w₂ hw₂⟩
  have he0_mem : e0 ∈ W_Z := Submodule.subset_span (Set.mem_singleton e0)
  have hgen_ne : ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hle : N ≤ 2 ^ (a + b - s) * ℓ := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (by decide)) hℓ) h0
    rw [← hmulN] at hle
    have hpos : 0 < 2 ^ (a + b - s) * ℓ := Nat.mul_pos (Nat.pow_pos (by decide)) hℓ
    nlinarith
  have hex_J : ∃ p ∈ J, p.1 0 ≠ 0 := by
    refine ⟨(fun i => ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (e0 i : ZMod N), 0),
      ⟨⟨e0, he0_mem⟩, 0, rfl, by ext i; simp⟩, ?_⟩
    simpa [e0] using hgen_ne
  refine ⟨?_, ?_, ?_, ?_, hJ_trans_zero0, hex_J⟩
  · ext p
    constructor
    · rintro ⟨q, ⟨v₁, v₂, hq1, hq2⟩, rfl⟩
      refine ⟨v₁, v₂, fun i => v₁.1 (1 - i), fun i => v₂.1 (1 - i),
        fun i => rfl, fun i => rfl, ?_, ?_⟩
      · ext i; change q.1 (1 - i) = _; rw [hq1]
      · ext i; change q.2 (1 - i) = _; rw [hq2]
    · rintro ⟨v₁, v₂, w₁, w₂, hw₁, hw₂, hp1, hp2⟩
      refine ⟨(fun i => ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (v₁.1 i : ZMod N),
               fun i => ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (v₂.1 i : ZMod N)),
        ⟨v₁, v₂, rfl, rfl⟩, ?_⟩
      have hstep : ∀ (v : W_Z) (w : Fin 2 → ℤ),
          (∀ i, (w i : ZMod (2 ^ (a + b))) = swapN (2 ^ (a + b)) (fun j => (v.1 j : ZMod (2 ^ (a + b)))) i) →
          ∀ i, ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (v.1 (1 - i) : ZMod N) =
            ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (w i : ZMod N) := by
        intro v w hw i
        have hdiff : ((w i - v.1 (1 - i) : ℤ) : ZMod (2 ^ (a + b))) = 0 := by
          rw [Int.cast_sub, hw i]
          change (v.1 (1 - i) : ZMod (2 ^ (a + b))) - (v.1 (1 - i) : ZMod (2 ^ (a + b))) = 0
          ring
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiff
        obtain ⟨k, hk⟩ := hdiff
        have h0N : ((((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) * (w i - v.1 (1 - i)) : ℤ) : ZMod N) = 0 := by
          have : (((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) * (w i - v.1 (1 - i)) : ℤ) =
              (N : ℤ) * (2 ^ (a + b - s) * k) := by rw [hk]; dsimp only [N]; push_cast; ring
          rw [this, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_sub, mul_sub, sub_eq_zero] at h0N
        exact h0N.symm
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · rw [hp1]; exact hstep v₁ w₁ hw₁ i
      · rw [hp2]; exact hstep v₂ w₂ hw₂ i
  · intro hEq
    obtain ⟨p, hpJ, hp0⟩ := hex_J
    rw [← hEq] at hpJ
    exact hp0 (hJ_trans_zero0 p hpJ).1
  · intro p hp
    obtain ⟨h01, h02⟩ := hJ_trans_zero0 p hp
    constructor
    · rintro ⟨hr1, hr2⟩
      have hp11 : p.1 1 = 0 := by simpa [row, Fin.sum_univ_two] using hr1
      have hp21 : p.2 1 = 0 := by simpa [row, Fin.sum_univ_two] using hr2
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · fin_cases i <;> assumption
      · fin_cases i <;> assumption
    · rintro rfl; exact ⟨by simp, by simp⟩
  · rintro p ⟨v₁, v₂, w₁, w₂, _, _, hp1, hp2⟩
    have hmul0 : ((2 ^ s : ℕ) : ZMod N) * ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) = 0 := by
      rw [← Nat.cast_mul, mul_comm, hmulN, ZMod.natCast_self]
    constructor
    · simp only [row, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero,
        zero_mul, zero_add, Int.cast_one, one_mul, hp1, ← mul_assoc, hmul0, zero_mul]
    · simp only [row, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero,
        zero_mul, zero_add, Int.cast_one, one_mul, hp2, ← mul_assoc, hmul0, zero_mul]

/-- Shear admissibility regression test on `ℤ^2` (`T_0 = ⟨e_0⟩`, `T_1 = ⊤`, unipotent shear
`T(x, y) = (x + y, y)` preserving `T_1` and acting trivially on `T_1 / T_0`):
for any `N ≥ 2`, the raw second coordinate line `S_raw = ⟨((0, 1), 0)⟩` fails
`IsAdmissibleSeedSubgroup` (since `T` moves `(0, 1)` to `(1, 1) ∉ S_raw`), confirming that
`pure_seed_selection` excludes non-invariant raw seed subgroups. -/
theorem shear_raw_subgroup_not_admissible (N : ℕ) (hN : 2 ≤ N) :
    let T0 : Submodule ℤ (Fin 2 → ℤ) := Submodule.span ℤ {![1, 0]}
    let T1 : Submodule ℤ (Fin 2 → ℤ) := ⊤
    let shear : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
      { toFun := fun v => ![v 0 + v 1, v 1]
        invFun := fun v => ![v 0 - v 1, v 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp; ring
        left_inv := fun v => by ext i; fin_cases i <;> simp
        right_inv := fun v => by ext i; fin_cases i <;> simp }
    let S_raw : Submodule (ZMod N) ((Fin 2 → ZMod N) × (Fin 2 → ZMod N)) :=
      Submodule.span (ZMod N) {((![0, 1] : Fin 2 → ZMod N), (0 : Fin 2 → ZMod N))}
    (∀ v : T1, shear v.1 - v.1 ∈ T0) ∧
    ¬ IsAdmissibleSeedSubgroup T0 T1 shear N S_raw := by
  intro T0 T1 shear S_raw
  constructor
  · intro v
    rw [Submodule.mem_span_singleton]
    refine ⟨v.1 1, ?_⟩
    ext i; fin_cases i <;> simp [shear]
  · rintro ⟨_, _, hinv⟩
    have hmem : ((![0, 1] : Fin 2 → ZMod N), (0 : Fin 2 → ZMod N)) ∈ S_raw :=
      Submodule.subset_span (Set.mem_singleton _)
    have himg := hinv _ hmem
    rw [Submodule.mem_span_singleton] at himg
    obtain ⟨c, hc⟩ := himg
    have h0 : (monodromyMod shear N ![0, 1]) 0 = c * (0 : ZMod N) := by
      have := congrFun (congrArg Prod.fst hc.symm) 0
      simpa using this
    have hval : (monodromyMod shear N ![0, 1]) 0 = (1 : ZMod N) := by
      simp [monodromyMod, shear, Fin.sum_univ_two]
    rw [hval, mul_zero] at h0
    have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero h0

/-- Concrete `OneRowKernelInputs affineWitness` with ACTUAL uncountable 2-adic coefficient field
`K2 = ℚ_[2]`, `Gal2 = (ℤ_[2])ˣ` acting on coordinate `0` by the inverse 2-adic cyclotomic
character `u ↦ (u⁻¹ : ℚ_[2])` and trivially on coordinates `1, 2`, nonzero row `![1, 0, 0]`,
and proper nonzero `P_perp = {(0, y, z)}` (`⊥ < P_perp < ⊤`). -/
noncomputable abbrev oneRowKernelWitness : OneRowKernelInputs affineWitness where
  seed := pureSeedModelWitness affineWitness
  row := ![1, 0, 0]
  Gal := Unit
  rhoMod := fun _ => 1
  K2 := ℚ_[2]
  Gal2 := (ℤ_[2])ˣ
  rho2 :=
    { toFun := fun u =>
        { toFun := fun v i =>
            if i = 0 then (((u⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) : ℚ_[2]) * v 0 else v i
          invFun := fun v i =>
            if i = 0 then (((u : (ℤ_[2])ˣ) : ℤ_[2]) : ℚ_[2]) * v 0 else v i
          map_add' := fun x y => by
            ext i; by_cases hi : i = 0 <;> simp [hi, mul_add]
          map_smul' := fun c x => by
            ext i; by_cases hi : i = 0 <;> simp [hi, mul_left_comm]
          left_inv := fun v => by
            ext i; by_cases hi : i = 0
            · subst hi; simp only [↓reduceIte, ← mul_assoc, ← PadicInt.coe_mul]
              have : ((u : (ℤ_[2])ˣ) : ℤ_[2]) * ((u⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) = 1 :=
                Units.mul_inv u
              rw [this, PadicInt.coe_one, one_mul]
            · simp [hi]
          right_inv := fun v => by
            ext i; by_cases hi : i = 0
            · subst hi; simp only [↓reduceIte, ← mul_assoc, ← PadicInt.coe_mul]
              have : ((u⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((u : (ℤ_[2])ˣ) : ℤ_[2]) = 1 :=
                Units.inv_mul u
              rw [this, PadicInt.coe_one, one_mul]
            · simp [hi] }
      map_one' := by
        ext v i
        change (if i = 0 then (((((1 : (ℤ_[2])ˣ)⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) : ℚ_[2])) * v 0 else v i) = v i
        by_cases hi : i = 0 <;> simp [hi]
      map_mul' := fun u₁ u₂ => by
        ext v i
        simp only [LinearEquiv.mul_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hi : i = 0
        · subst hi
          have hinv : (((u₁ * u₂)⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) =
              ((u₁⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((u₂⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) := by
            rw [mul_inv_rev, Units.val_mul, mul_comm]
          simp only [↓reduceIte, hinv, PadicInt.coe_mul, mul_assoc]
        · simp [hi] }
  rho2Mod := fun k =>
    { toFun := fun u =>
        { toFun := fun v i =>
            if i = 0 then PadicInt.toZModPow k ((u⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * v 0 else v i
          invFun := fun v i =>
            if i = 0 then PadicInt.toZModPow k ((u : (ℤ_[2])ˣ) : ℤ_[2]) * v 0 else v i
          map_add' := fun x y => by
            ext i; by_cases hi : i = 0 <;> simp [hi, mul_add]
          map_smul' := fun c x => by
            ext i; by_cases hi : i = 0 <;> simp [hi, mul_left_comm]
          left_inv := fun v => by
            ext i; by_cases hi : i = 0
            · subst hi; simp only [↓reduceIte, ← mul_assoc, ← map_mul]
              have : ((u : (ℤ_[2])ˣ) : ℤ_[2]) * ((u⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) = 1 :=
                Units.mul_inv u
              rw [this, map_one, one_mul]
            · simp [hi]
          right_inv := fun v => by
            ext i; by_cases hi : i = 0
            · subst hi; simp only [↓reduceIte, ← mul_assoc, ← map_mul]
              have : ((u⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((u : (ℤ_[2])ˣ) : ℤ_[2]) = 1 :=
                Units.inv_mul u
              rw [this, map_one, one_mul]
            · simp [hi] }
      map_one' := by
        ext v i
        change (if i = 0 then PadicInt.toZModPow k (((1 : (ℤ_[2])ˣ)⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * v 0 else v i) = v i
        by_cases hi : i = 0 <;> simp [hi]
      map_mul' := fun u₁ u₂ => by
        ext v i
        simp only [LinearEquiv.mul_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hi : i = 0
        · subst hi
          have hinv : (((u₁ * u₂)⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) =
              ((u₁⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((u₂⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) := by
            rw [mul_inv_rev, Units.val_mul, mul_comm]
          simp only [↓reduceIte, hinv, map_mul, mul_assoc]
        · simp [hi] }
  dyadic_span_persists := fun H _ v hv γ => by
    have h1 := hv ⟨1, H.one_mem⟩
    have hv0 : v 0 = 0 := by simpa [Fin.sum_univ_three] using h1
    simp [Fin.sum_univ_three, hv0]
  minimal_container_descent := fun ℓ hℓ _ Δ _ hkill hviol => by
    exfalso
    apply hviol 0
    intro v hv
    have hv0 : v 0 = 0 := by
      have h0 := hkill 0 v hv
      simpa [Fin.sum_univ_three] using h0
    have : NeZero (ℓ 0) := ⟨(hℓ 0).ne_zero⟩
    refine ⟨![0, ((v 1).val : ℤ), ((v 2).val : ℤ)], fun γ => ?_, fun i => ?_⟩
    · simp [Fin.sum_univ_three]
    · fin_cases i
      · change ((0 : ℤ) : ZMod (ℓ 0)) = v 0; simp [hv0]
      · change (((v 1).val : ℤ) : ZMod (ℓ 0)) = v 1; simp
      · change (((v 2).val : ℤ) : ZMod (ℓ 0)) = v 2; simp
  build_wire_sequence := fun ℓ hℓ _ Δ _ hkill hviol => by
    intros
    exfalso
    apply hviol 0
    intro v hv
    have hv0 : v 0 = 0 := by
      have h0 := hkill 0 v hv
      simpa [Fin.sum_univ_three] using h0
    have : NeZero (ℓ 0) := ⟨(hℓ 0).ne_zero⟩
    refine ⟨![0, ((v 1).val : ℤ), ((v 2).val : ℤ)], fun γ => ?_, fun i => ?_⟩
    · simp [Fin.sum_univ_three]
    · fin_cases i
      · change ((0 : ℤ) : ZMod (ℓ 0)) = v 0; simp [hv0]
      · change (((v 1).val : ℤ) : ZMod (ℓ 0)) = v 1; simp
      · change (((v 2).val : ℤ) : ZMod (ℓ 0)) = v 2; simp

theorem oneRowKernelWitness_proper :
    oneRowKernelWitness.P_perp ≠ ⊥ ∧ oneRowKernelWitness.P_perp ≠ ⊤ := by
  constructor
  · intro h
    have hmem : (![0, 1, 0] : Fin 3 → ℚ) ∈ oneRowKernelWitness.P_perp := fun γ => by
      change ∑ i : Fin 3, (oneRowKernelWitness.row i : ℚ_[2]) *
        (oneRowKernelWitness.rho2 γ (fun j => ((![0, 1, 0] : Fin 3 → ℚ) j : ℚ_[2]))) i = 0
      simp [oneRowKernelWitness, Fin.sum_univ_three]
    rw [h] at hmem
    have : (![0, 1, 0] : Fin 3 → ℚ) 1 = 0 := congrFun hmem 1
    norm_num at this
  · intro h
    have hmem : (![1, 0, 0] : Fin 3 → ℚ) ∈ oneRowKernelWitness.P_perp := by rw [h]; trivial
    have h0 := hmem 1
    change ∑ i : Fin 3, (oneRowKernelWitness.row i : ℚ_[2]) *
      (oneRowKernelWitness.rho2 1 (fun j => ((![1, 0, 0] : Fin 3 → ℚ) j : ℚ_[2]))) i = 0 at h0
    simp [oneRowKernelWitness, Fin.sum_univ_three] at h0

/-! ### 2. Non-degenerate witness for `weight_ad_minus_one_bijective` with non-diagonal lift -/

theorem nonVacuity_weight_lift_nontrivial :
    let wt : Fin 2 → ℤ := ![-1, 0]
    let a : ℚˣ := Units.mk0 2 (by norm_num)
    let z : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 5; 0, 1]
    let zInv : Matrix (Fin 2) (Fin 2) ℚ := !![2, -10; 0, 1]
    let U : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
      Submodule.span ℚ {(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)}
    HasGradedWeightAction wt a z ∧
    z * zInv = 1 ∧ zInv * z = 1 ∧
    U ≠ ⊥ ∧
    (∀ X ∈ U, IsStrictlyWeightLowering wt X) ∧
    (∀ X ∈ U, z * X * zInv ∈ U) ∧
    (∀ d : ℕ, IsPositiveWeightDiff wt d → IsUnit (((a⁻¹ ^ d : ℚˣ) : ℚ) - 1)) := by
  intro wt a z zInv U
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [wt, z] at hij ⊢
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [wt, z, weightDiag, a] at hij ⊢
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [z, zInv]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [z, zInv]
  · intro hbot
    have hmem : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ∈ U :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [hbot] at hmem
    have := congrFun (congrFun hmem 0) 1
    norm_num at this
  · intro X hX
    rw [Submodule.mem_span_singleton] at hX
    obtain ⟨c, rfl⟩ := hX
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [wt] at hij ⊢
  · intro X hX
    rw [Submodule.mem_span_singleton] at hX
    obtain ⟨c, rfl⟩ := hX
    rw [Submodule.mem_span_singleton]
    refine ⟨c / 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [z, zInv]
    ring
  · intro d ⟨hd, i, j, hij⟩
    fin_cases i <;> fin_cases j <;> simp [wt] at hij
    · omega
    · have hd1 : d = 1 := by omega
      subst hd1
      norm_num [a]
    · omega

/-! ### 3. Nontrivial 2×2 upper-triangular `p`-adic witness `[[a⁻¹, b], [0, 1]]` (`AffPadic p`)
inhabiting `Prop12CitedInputs`, the local topological group structure, and
`UnipotentCongruenceFiltration` with genuine `ℚ_p` / `ℤ_p` topology!
(Separate from the rank-0 joint consistency witness in §4 instantiating `MixedMotiveData`,
`ResidualDegreeInputs`, `GradedImageCitedInputs`, `GajdaPetersenCitedInput`, and
`Theorem11CitedInputs`, and the nontrivial `r = 2` support witness in §5 below.) -/

def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

instance instFactNatPrimes (p : Nat.Primes) : Fact (Nat.Prime p.1) := ⟨p.2⟩

abbrev twoStepTower : FieldExtensionTower where
  Ext := Bool
  base := false
  base_le := fun b => by cases b <;> decide
  join := fun a b => a || b
  le_join_left := fun a b => by cases a <;> cases b <;> decide
  le_join_right := fun a b => by cases a <;> cases b <;> decide

def prop12Witness : Prop12CitedInputs twoStepTower where
  PreservesLattice := fun F p => p.1 ≠ 2 ∨ F = true
  ZariskiClosureEnlarged := fun F _ => F = true
  ZariskiClosureEqG := fun F _ => F = true
  preserves_mono := fun {F₁ F₂ _} hle h => by
    rcases h with hp | h1
    · exact Or.inl hp
    · right
      subst h1
      cases F₂
      · exact absurd hle (by decide)
      · rfl
  closure_enlarged_mono := fun {F₁ F₂ _} hle h => by
    subst h
    cases F₂
    · exact absurd hle (by decide)
    · rfl
  project_enlarged_to_M := id
  barez_enlarged_component_killed := ⟨true, fun _ => rfl⟩
  affine_lattice_bad_primes := {primeTwo}
  lattice_stable_outside := fun p hp _ => Or.inl (fun h2 => hp (by
    rw [Finset.mem_singleton]
    exact Subtype.ext h2))
  lattice_open_stabilizer := fun _ _ => ⟨true, Or.inr rfl⟩

/-- Concrete 2×2 upper-triangular `p`-adic group `AffPadic p` representing matrices
`[[a⁻¹, b], [0, 1]]` with `a ∈ (ℤ_p)ˣ`, `b ∈ ℚ_p`, and product
`(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, b₁ + (a₁⁻¹ : ℚ_p) * b₂)`. -/
structure AffPadic (p : Nat.Primes) where
  a : (ℤ_[p.1])ˣ
  b : ℚ_[p.1]

namespace AffPadic

lemma ext {p : Nat.Primes} {x y : AffPadic p} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

noncomputable instance instIsTopGroupUnitsPadicInt (p : Nat.Primes) :
    IsTopologicalGroup (ℤ_[p.1])ˣ where
  continuous_mul := by
    have hemb : Topology.IsInducing (Units.embedProduct ℤ_[p.1]) := ⟨rfl⟩
    rw [hemb.continuous_iff]
    have hf1 : Continuous (fun q : (ℤ_[p.1])ˣ × (ℤ_[p.1])ˣ => (q.1 : ℤ_[p.1])) :=
      (Units.continuous_val (M := ℤ_[p.1])).comp continuous_fst
    have hf2 : Continuous (fun q : (ℤ_[p.1])ˣ × (ℤ_[p.1])ˣ => (q.2 : ℤ_[p.1])) :=
      (Units.continuous_val (M := ℤ_[p.1])).comp continuous_snd
    have hg1 : Continuous (fun q : (ℤ_[p.1])ˣ × (ℤ_[p.1])ˣ => (q.1⁻¹ : (ℤ_[p.1])ˣ).val) :=
      (MulOpposite.continuous_unop.comp (continuous_snd.comp hemb.continuous)).comp continuous_fst
    have hg2 : Continuous (fun q : (ℤ_[p.1])ˣ × (ℤ_[p.1])ˣ => (q.2⁻¹ : (ℤ_[p.1])ˣ).val) :=
      (MulOpposite.continuous_unop.comp (continuous_snd.comp hemb.continuous)).comp continuous_snd
    exact Continuous.prodMk (hf1.mul hf2) (MulOpposite.continuous_op.comp (hg2.mul hg1))
  continuous_inv := by
    have hemb : Topology.IsInducing (Units.embedProduct ℤ_[p.1]) := ⟨rfl⟩
    rw [hemb.continuous_iff]
    exact Continuous.prodMk
      (MulOpposite.continuous_unop.comp (continuous_snd.comp hemb.continuous))
      (MulOpposite.continuous_op.comp (continuous_fst.comp hemb.continuous))

noncomputable instance (p : Nat.Primes) : TopologicalSpace (AffPadic p) :=
  TopologicalSpace.induced (fun x : AffPadic p => (x.a, x.b)) inferInstance

lemma isInducing_toProd (p : Nat.Primes) :
    Topology.IsInducing (fun x : AffPadic p => (x.a, x.b)) := ⟨rfl⟩

lemma isEmbedding_toProd (p : Nat.Primes) :
    Topology.IsEmbedding (fun x : AffPadic p => (x.a, x.b)) :=
  ⟨isInducing_toProd p, fun _ _ h => ext (Prod.mk.inj h).1 (Prod.mk.inj h).2⟩

instance (p : Nat.Primes) : T2Space (AffPadic p) :=
  (isEmbedding_toProd p).t2Space

noncomputable instance (p : Nat.Primes) : Group (AffPadic p) where
  mul x y := ⟨x.a * y.a, x.b + (((x.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.b⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.a⁻¹, -((x.a : ℤ_[p.1]) : ℚ_[p.1]) * x.b⟩
  mul_assoc x y z := ext (mul_assoc _ _ _) (by
    have hinv : (((x.a * y.a)⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) =
        ((x.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) * ((y.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) := by
      rw [mul_inv_rev, Units.val_mul, mul_comm]
    change x.b + (((x.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.b +
        ((((x.a * y.a)⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * z.b =
      x.b + (((x.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) *
        (y.b + (((y.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * z.b)
    rw [hinv, PadicInt.coe_mul]; ring)
  one_mul x := ext (one_mul _) (by change 0 + (((1⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * x.b = x.b; simp)
  mul_one x := ext (mul_one _) (by change x.b + (((x.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * 0 = x.b; simp)
  inv_mul_cancel x := ext (inv_mul_cancel _) (by
    change -((x.a : ℤ_[p.1]) : ℚ_[p.1]) * x.b +
      ((((x.a⁻¹)⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * x.b = 0
    simp)

noncomputable instance (p : Nat.Primes) : IsTopologicalGroup (AffPadic p) where
  continuous_mul := by
    rw [(isInducing_toProd p).continuous_iff]
    have hca : Continuous (fun z : AffPadic p × AffPadic p => z.1.a) :=
      continuous_fst.comp ((isInducing_toProd p).continuous.comp continuous_fst)
    have hcb : Continuous (fun z : AffPadic p × AffPadic p => z.1.b) :=
      continuous_snd.comp ((isInducing_toProd p).continuous.comp continuous_fst)
    have hda : Continuous (fun z : AffPadic p × AffPadic p => z.2.a) :=
      continuous_fst.comp ((isInducing_toProd p).continuous.comp continuous_snd)
    have hdb : Continuous (fun z : AffPadic p × AffPadic p => z.2.b) :=
      continuous_snd.comp ((isInducing_toProd p).continuous.comp continuous_snd)
    have hval : Continuous (fun u : (ℤ_[p.1])ˣ => ((u : ℤ_[p.1]) : ℚ_[p.1])) :=
      continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[p.1]))
    refine Continuous.prodMk (hca.mul hda) ?_
    exact hcb.add ((hval.comp (continuous_inv.comp hca)).mul hdb)
  continuous_inv := by
    rw [(isInducing_toProd p).continuous_iff]
    have hca : Continuous (fun x : AffPadic p => x.a) :=
      continuous_fst.comp (isInducing_toProd p).continuous
    have hcb : Continuous (fun x : AffPadic p => x.b) :=
      continuous_snd.comp (isInducing_toProd p).continuous
    have hval : Continuous (fun u : (ℤ_[p.1])ˣ => ((u : ℤ_[p.1]) : ℚ_[p.1])) :=
      continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[p.1]))
    refine Continuous.prodMk (continuous_inv.comp hca) ?_
    exact ((hval.comp hca).neg).mul hcb

def proj (p : Nat.Primes) : AffPadic p →* (ℤ_[p.1])ˣ where
  toFun x := x.a
  map_one' := rfl
  map_mul' _ _ := rfl

lemma continuous_proj (p : Nat.Primes) : Continuous (proj p) :=
  continuous_fst.comp (isInducing_toProd p).continuous

noncomputable def integralSubgroup (p : Nat.Primes) : Subgroup (AffPadic p) where
  carrier := {x | ‖x.b‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    change ‖x.b + (((x.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.b‖ ≤ 1
    calc ‖x.b + (((x.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.b‖
        ≤ max ‖x.b‖ ‖(((x.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.b‖ := Padic.nonarchimedean _ _
      _ ≤ 1 := max_le hx (by
        rw [norm_mul]
        calc ‖(((x.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1])‖ * ‖y.b‖
            ≤ 1 * 1 := mul_le_mul (PadicInt.norm_le_one _) hy (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  one_mem' := by change ‖(0 : ℚ_[p.1])‖ ≤ 1; simp
  inv_mem' {x} hx := by
    change ‖-((x.a : ℤ_[p.1]) : ℚ_[p.1]) * x.b‖ ≤ 1
    rw [neg_mul, norm_neg, norm_mul]
    calc ‖((x.a : ℤ_[p.1]) : ℚ_[p.1])‖ * ‖x.b‖
        ≤ 1 * 1 := mul_le_mul (PadicInt.norm_le_one _) hx (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma isOpen_integralSubgroup (p : Nat.Primes) :
    IsOpen (integralSubgroup p : Set (AffPadic p)) := by
  have hball : IsOpen {b : ℚ_[p.1] | ‖b‖ ≤ 1} := by
    have heq : {b : ℚ_[p.1] | ‖b‖ ≤ 1} = Metric.ball (0 : ℚ_[p.1]) (p.1 : ℝ) := by
      ext b
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      constructor
      · intro h; exact lt_of_le_of_lt h (by exact_mod_cast p.2.one_lt)
      · intro h
        by_cases hb : b = 0
        · simp [hb]
        · rw [Padic.norm_eq_zpow_neg_valuation hb] at h ⊢
          have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
          have hv : (-b.valuation : ℤ) < 1 := by
            have h1 : ((p.1 : ℝ) ^ (-b.valuation : ℤ)) < (p.1 : ℝ) ^ (1 : ℤ) := by simpa using h
            exact (zpow_lt_zpow_iff_right₀ hp1).mp h1
          have hv0 : (-b.valuation : ℤ) ≤ 0 := by omega
          exact zpow_le_one_of_nonpos₀ hp1.le hv0
    rw [heq]; exact Metric.isOpen_ball
  exact hball.preimage (continuous_snd.comp (isInducing_toProd p).continuous)

lemma compactSpace_units_padicInt (p : Nat.Primes) : CompactSpace (ℤ_[p.1])ˣ := by
  rw [← isCompact_univ_iff]
  have hemb : Topology.IsInducing (Units.embedProduct ℤ_[p.1]) := ⟨rfl⟩
  have hclosed : IsClosed (Set.range (Units.embedProduct ℤ_[p.1])) := by
    have heq : Set.range (Units.embedProduct ℤ_[p.1]) =
        {q : ℤ_[p.1] × (ℤ_[p.1])ᵐᵒᵖ | q.1 * q.2.unop = 1} := by
      ext ⟨x, y⟩
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu⟩
        have h1 : (u : ℤ_[p.1]) = x := congrArg Prod.fst hu
        have h2 : (u⁻¹ : (ℤ_[p.1])ˣ) = y.unop := by
          have := congrArg (fun z => z.2.unop) hu
          simpa using this
        rw [← h1, ← h2]; exact u.mul_inv
      · intro hxy
        exact ⟨⟨x, y.unop, hxy, mul_comm x y.unop ▸ hxy⟩, by
          apply Prod.ext
          · rfl
          · exact MulOpposite.op_unop y⟩
    rw [heq]
    exact isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd))
      continuous_const
  have hcomp : IsCompact (Set.range (Units.embedProduct ℤ_[p.1])) := hclosed.isCompact
  rw [hemb.isCompact_iff]
  have himg : (Units.embedProduct ℤ_[p.1]) '' Set.univ = Set.range (Units.embedProduct ℤ_[p.1]) :=
    Set.image_univ
  rwa [himg]

lemma isCompact_integralSubgroup (p : Nat.Primes) :
    IsCompact (integralSubgroup p : Set (AffPadic p)) := by
  have : CompactSpace (ℤ_[p.1])ˣ := compactSpace_units_padicInt p
  let φ : (ℤ_[p.1])ˣ × ℤ_[p.1] → AffPadic p := fun q => ⟨q.1, (q.2 : ℚ_[p.1])⟩
  have hcont : Continuous φ := by
    rw [(isInducing_toProd p).continuous_iff]
    exact Continuous.prodMk continuous_fst (continuous_subtype_val.comp continuous_snd)
  have hrange : φ '' Set.univ = (integralSubgroup p : Set (AffPadic p)) := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩; exact PadicInt.norm_le_one b
    · intro hx; exact ⟨⟨x.a, ⟨x.b, hx⟩⟩, rfl⟩
  rw [← hrange]
  exact isCompact_univ.image hcont

end AffPadic

lemma padicInt_toZMod_eq_zero_iff_norm {p : Nat.Primes} (x : ℤ_[p.1]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ ≤ (p.1 : ℝ)⁻¹ := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    PadicInt.isUnit_iff]
  have hle : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  constructor
  · intro hne
    have hnorm : ‖(x : ℚ_[p.1])‖ < 1 := lt_of_le_of_ne hle hne
    by_cases hx : (x : ℚ_[p.1]) = 0
    · change ‖(x : ℚ_[p.1])‖ ≤ _
      rw [hx, norm_zero]
      have hp : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
      positivity
    · change ‖(x : ℚ_[p.1])‖ ≤ _
      rw [Padic.norm_eq_zpow_neg_valuation hx] at hnorm ⊢
      have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
      have hv : (-((x : ℚ_[p.1]).valuation) : ℤ) < 0 := by
        have h1 : (p.1 : ℝ) ^ (-((x : ℚ_[p.1]).valuation) : ℤ) < (p.1 : ℝ) ^ (0 : ℤ) := by
          simpa using hnorm
        exact (zpow_lt_zpow_iff_right₀ hp1).mp h1
      have hv1 : (-((x : ℚ_[p.1]).valuation) : ℤ) ≤ -1 := by omega
      simpa [zpow_neg_one] using (zpow_le_zpow_iff_right₀ hp1).mpr hv1
  · intro hle_inv
    have hlt1 : ‖x‖ < 1 := lt_of_le_of_lt hle_inv (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt))
    exact hlt1.ne

def matE01 (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; 0, 0]

def lieE01 (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 2) (Fin 2) R) :=
  Submodule.span R {matE01 R}

lemma padicUZ_pow_b {p : Nat.Primes}
    (u : (AffPadic.integralSubgroup p).comap (AffPadic.proj p).ker.subtype) (k : ℕ) :
    (u ^ k).1.1.b = (k : ℚ_[p.1]) * u.1.1.b := by
  induction k with
  | zero => change (1 : AffPadic p).b = 0 * u.1.1.b; simp; rfl
  | succ k ih =>
    rw [pow_succ]
    change (u ^ k).1.1.b + ((((u ^ k).1.1.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * u.1.1.b = _
    have ha : (u ^ k).1.1.a = 1 := (u ^ k).1.2
    rw [ha, inv_one, Units.val_one, PadicInt.coe_one, one_mul, ih]
    push_cast; ring

/-- Exact `p^r ℤ_p` congruence filtration on `U_Z p ≅ ℤ_p` with nonzero `𝔽_p · E_{0,1}`. -/
noncomputable def padicUnipotentCong (p : Nat.Primes) :
    UnipotentCongruenceFiltration p.1
      ((AffPadic.integralSubgroup p).comap (AffPadic.proj p).ker.subtype)
      (lieE01 (ZMod p.1)) where
  cong r :=
    { carrier := {u | ‖u.1.1.b‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ))}
      mul_mem' := fun {x y} hx hy => by
        have hxa : x.1.1.a = 1 := x.1.2
        change ‖x.1.1.b + (((x.1.1.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.1.1.b‖ ≤ _
        rw [hxa, inv_one, Units.val_one, PadicInt.coe_one, one_mul]
        exact le_trans (Padic.nonarchimedean _ _) (max_le hx hy)
      one_mem' := by
        change ‖(0 : ℚ_[p.1])‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ))
        rw [norm_zero]
        have hp : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
        positivity
      inv_mem' := fun {x} hx => by
        have hxa : x.1.1.a = 1 := x.1.2
        change ‖-((x.1.1.a : ℤ_[p.1]) : ℚ_[p.1]) * x.1.1.b‖ ≤ _
        rw [hxa, Units.val_one, PadicInt.coe_one, neg_mul, one_mul, norm_neg]
        exact hx }
  cong_zero := by
    ext u
    simp only [Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
      Nat.cast_zero, neg_zero, zpow_zero, Subgroup.mem_top, iff_true]
    exact u.2
  cong_antitone := fun r u hu => by
    have hle : (p.1 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ≤ (p.1 : ℝ) ^ (-(r : ℤ)) :=
      zpow_le_zpow_right₀ (by exact_mod_cast p.2.one_lt.le) (by omega)
    exact le_trans hu hle
  cong_open := fun r => by
    have hball : IsOpen {b : ℚ_[p.1] | ‖b‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ))} := by
      have heq : {b : ℚ_[p.1] | ‖b‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ))} =
          Metric.ball (0 : ℚ_[p.1]) ((p.1 : ℝ) ^ (-(r : ℤ) + 1)) := by
        ext b
        simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
        have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
        constructor
        · intro h; exact lt_of_le_of_lt h ((zpow_lt_zpow_iff_right₀ hp1).mpr (by omega))
        · intro h
          by_cases hb : b = 0
          · rw [hb, norm_zero]
            have hp : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
            positivity
          · rw [Padic.norm_eq_zpow_neg_valuation hb] at h ⊢
            have hv := (zpow_lt_zpow_iff_right₀ hp1).mp h
            exact (zpow_le_zpow_iff_right₀ hp1).mpr (by omega)
      rw [heq]; exact Metric.isOpen_ball
    exact hball.preimage ((continuous_snd.comp (AffPadic.isInducing_toProd p).continuous).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  cong_basis := fun s hs h1 => by
    let emb : ℤ_[p.1] → (AffPadic.integralSubgroup p).comap (AffPadic.proj p).ker.subtype :=
      fun b => ⟨⟨⟨1, (b : ℚ_[p.1])⟩, rfl⟩, PadicInt.norm_le_one b⟩
    have hcont : Continuous emb := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      rw [(AffPadic.isInducing_toProd p).continuous_iff]
      exact Continuous.prodMk continuous_const continuous_subtype_val
    have hpre : IsOpen (emb ⁻¹' s) := hs.preimage hcont
    have h0 : (0 : ℤ_[p.1]) ∈ emb ⁻¹' s := by
      change emb 0 ∈ s
      have heq : emb 0 = 1 := by
        apply Subtype.ext; apply Subtype.ext; exact AffPadic.ext rfl rfl
      rw [heq]; exact h1
    rw [Metric.isOpen_iff] at hpre
    obtain ⟨ε, hε, hball⟩ := hpre 0 h0
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
    refine ⟨r, fun u hu => ?_⟩
    let b : ℤ_[p.1] := ⟨u.1.1.b, u.2⟩
    have hb_dist : dist b 0 < ε := by
      rw [dist_zero_right]
      have hbn : ‖b‖ = ‖u.1.1.b‖ := rfl
      rw [hbn]
      have hpow : (p.1 : ℝ) ^ (-(r : ℤ)) = ((p.1 : ℝ)⁻¹) ^ r := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      have hu' : ‖u.1.1.b‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ)) := hu
      rw [hpow] at hu'
      exact lt_of_le_of_lt hu' hr
    have hmem : emb b ∈ s := hball hb_dist
    have hueq : emb b = u := by
      apply Subtype.ext; apply Subtype.ext; exact AffPadic.ext u.1.2.symm rfl
    rwa [hueq] at hmem
  gradedMap := fun r _ =>
    { toFun := fun u =>
        let q : ℚ_[p.1] := u.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r)
        have hq : ‖q‖ ≤ 1 := by
          change ‖u.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r)‖ ≤ 1
          rw [norm_div, norm_pow, Padic.norm_p]
          have hp : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
          have hpos : (0 : ℝ) < ((p.1 : ℝ)⁻¹) ^ r := by positivity
          have hu : ‖u.1.1.1.b‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ)) := u.2
          rw [div_le_one hpos]
          simpa [inv_pow, zpow_neg, zpow_natCast] using hu
        Multiplicative.ofAdd ⟨(PadicInt.toZMod ⟨q, hq⟩) • matE01 (ZMod p.1),
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change (PadicInt.toZMod ⟨(0 : ℚ_[p.1]) / ((p.1 : ℚ_[p.1]) ^ r), _⟩) • matE01 (ZMod p.1) = 0
        have h0 : (⟨(0 : ℚ_[p.1]) / ((p.1 : ℚ_[p.1]) ^ r), by simp⟩ : ℤ_[p.1]) = 0 := by
          apply Subtype.ext; simp
        have htz : PadicInt.toZMod (⟨(0 : ℚ_[p.1]) / ((p.1 : ℚ_[p.1]) ^ r), by simp⟩ : ℤ_[p.1]) = 0 :=
          (congrArg PadicInt.toZMod h0).trans (map_zero _)
        rw [htz, zero_smul]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        have hp : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
        have hxa : x.1.1.1.a = 1 := x.1.1.2
        have hx_le : ‖x.1.1.1.b‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ)) := x.2
        have hy_le : ‖y.1.1.1.b‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ)) := y.2
        have hx : ‖x.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r)‖ ≤ 1 := by
          rw [norm_div, norm_pow, Padic.norm_p, div_le_one (by positivity)]
          simpa [inv_pow, zpow_neg, zpow_natCast] using hx_le
        have hy : ‖y.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r)‖ ≤ 1 := by
          rw [norm_div, norm_pow, Padic.norm_p, div_le_one (by positivity)]
          simpa [inv_pow, zpow_neg, zpow_natCast] using hy_le
        have hxy : ‖(x.1.1.1.b + (((x.1.1.1.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.1.1.1.b) /
            ((p.1 : ℚ_[p.1]) ^ r)‖ ≤ 1 := by
          rw [hxa, inv_one, Units.val_one, PadicInt.coe_one, one_mul, add_div]
          exact le_trans (Padic.nonarchimedean _ _) (max_le hx hy)
        have hsum : (⟨(x.1.1.1.b + (((x.1.1.1.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.1.1.1.b) /
              ((p.1 : ℚ_[p.1]) ^ r), hxy⟩ : ℤ_[p.1]) =
            (⟨x.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r), hx⟩ : ℤ_[p.1]) +
            (⟨y.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r), hy⟩ : ℤ_[p.1]) := by
          apply Subtype.ext
          change (x.1.1.1.b + (((x.1.1.1.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.1.1.1.b) /
              ((p.1 : ℚ_[p.1]) ^ r) =
            x.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r) + y.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r)
          rw [hxa, inv_one, Units.val_one, PadicInt.coe_one, one_mul, add_div]
        have hta : PadicInt.toZMod ((⟨x.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r), hx⟩ : ℤ_[p.1]) +
            (⟨y.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r), hy⟩ : ℤ_[p.1])) =
          PadicInt.toZMod ⟨x.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r), hx⟩ +
          PadicInt.toZMod ⟨y.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r), hy⟩ := map_add _ _ _
        change (PadicInt.toZMod ⟨(x.1.1.1.b + (((x.1.1.1.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) *
            y.1.1.1.b) / ((p.1 : ℚ_[p.1]) ^ r), hxy⟩) • matE01 (ZMod p.1) =
          (PadicInt.toZMod ⟨x.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r), hx⟩) • matE01 (ZMod p.1) +
          (PadicInt.toZMod ⟨y.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r), hy⟩) • matE01 (ZMod p.1)
        rw [hsum, hta, add_smul] }
  gradedMap_surj := fun r _ y => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Multiplicative.toAdd y).2
    let bZ : ℤ_[p.1] := (c.val : ℤ_[p.1])
    let bQ : ℚ_[p.1] := ((p.1 : ℚ_[p.1]) ^ r) * (bZ : ℚ_[p.1])
    have hp : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    have hb_norm : ‖bQ‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ)) := by
      change ‖((p.1 : ℚ_[p.1]) ^ r) * (bZ : ℚ_[p.1])‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ))
      rw [norm_mul, norm_pow, Padic.norm_p]
      have h1 : ‖(bZ : ℚ_[p.1])‖ ≤ 1 := PadicInt.norm_le_one bZ
      have h2 : ((p.1 : ℝ)⁻¹) ^ r = (p.1 : ℝ) ^ (-(r : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
      rw [h2]; exact mul_le_of_le_one_right (by positivity) h1
    have hb_int : ‖bQ‖ ≤ 1 :=
      le_trans hb_norm (zpow_le_one_of_nonpos₀ (by exact_mod_cast p.2.one_lt.le) (by omega))
    refine ⟨⟨⟨⟨⟨1, bQ⟩, rfl⟩, hb_int⟩, hb_norm⟩, ?_⟩
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    have hdiv : (⟨bQ / ((p.1 : ℚ_[p.1]) ^ r), by
        change ‖bQ / ((p.1 : ℚ_[p.1]) ^ r)‖ ≤ 1
        rw [norm_div, norm_pow, Padic.norm_p, div_le_one (by positivity)]
        simpa [inv_pow, zpow_neg, zpow_natCast] using hb_norm⟩ : ℤ_[p.1]) = bZ := by
      apply Subtype.ext
      change (((p.1 : ℚ_[p.1]) ^ r) * (bZ : ℚ_[p.1])) / ((p.1 : ℚ_[p.1]) ^ r) = (bZ : ℚ_[p.1])
      have hp0 : ((p.1 : ℚ_[p.1]) ^ r) ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr p.2.ne_zero)
      exact mul_div_cancel_left₀ _ hp0
    change (PadicInt.toZMod ⟨bQ / ((p.1 : ℚ_[p.1]) ^ r), _⟩) • matE01 (ZMod p.1) =
      (Multiplicative.toAdd y).1
    rw [hdiv, ← hc]
    have hcz : PadicInt.toZMod bZ = c := by
      change PadicInt.toZMod (c.val : ℤ_[p.1]) = c
      rw [map_natCast, ZMod.natCast_zmod_val]
    rw [hcz]
  gradedMap_ker := fun r _ u => by
    have hp : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    have hu_le : ‖u.1.1.1.b‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ)) := u.2
    have hq_norm : ‖u.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r)‖ ≤ 1 := by
      rw [norm_div, norm_pow, Padic.norm_p, div_le_one (by positivity)]
      simpa [inv_pow, zpow_neg, zpow_natCast] using hu_le
    let qZ : ℤ_[p.1] := ⟨u.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r), hq_norm⟩
    have hr1 : (p.1 : ℝ)⁻¹ * ((p.1 : ℝ)⁻¹) ^ r = (p.1 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
      rw [← pow_succ', inv_pow, ← zpow_natCast, ← zpow_neg]
    constructor
    · intro h1
      have h0 : PadicInt.toZMod qZ = 0 := by
        have hmat : (PadicInt.toZMod qZ) • matE01 (ZMod p.1) = 0 :=
          congrArg (fun z => (Multiplicative.toAdd z).1) h1
        have h01 := congrFun (congrFun hmat 0) 1
        simpa [matE01] using h01
      have hnorm : ‖qZ‖ ≤ (p.1 : ℝ)⁻¹ := (padicInt_toZMod_eq_zero_iff_norm qZ).mp h0
      change ‖u.1.1.1.b‖ ≤ (p.1 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))
      have hnorm' : ‖u.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r)‖ ≤ (p.1 : ℝ)⁻¹ := hnorm
      rw [norm_div, norm_pow, Padic.norm_p, div_le_iff₀ (by positivity)] at hnorm'
      rwa [hr1] at hnorm'
    · intro hle
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change (PadicInt.toZMod qZ) • matE01 (ZMod p.1) = 0
      have hnorm : ‖qZ‖ ≤ (p.1 : ℝ)⁻¹ := by
        change ‖u.1.1.1.b / ((p.1 : ℚ_[p.1]) ^ r)‖ ≤ (p.1 : ℝ)⁻¹
        rw [norm_div, norm_pow, Padic.norm_p, div_le_iff₀ (by positivity), hr1]
        exact hle
      rw [(padicInt_toZMod_eq_zero_iff_norm qZ).mpr hnorm, zero_smul]
  H := Multiplicative (ZMod p.1)
  red :=
    { toFun := fun u => Multiplicative.ofAdd (PadicInt.toZMod ⟨u.1.1.b, u.2⟩)
      map_one' := by
        apply Multiplicative.toAdd.injective
        change PadicInt.toZMod (0 : ℤ_[p.1]) = 0
        rw [map_zero]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        have hxa : x.1.1.a = 1 := x.1.2
        have hxy : ‖x.1.1.b + (((x.1.1.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.1.1.b‖ ≤ 1 := by
          rw [hxa, inv_one, Units.val_one, PadicInt.coe_one, one_mul]
          exact le_trans (Padic.nonarchimedean _ _) (max_le x.2 y.2)
        have hsum : (⟨x.1.1.b + (((x.1.1.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.1.1.b, hxy⟩ :
              ℤ_[p.1]) =
            (⟨x.1.1.b, x.2⟩ : ℤ_[p.1]) + (⟨y.1.1.b, y.2⟩ : ℤ_[p.1]) := by
          apply Subtype.ext
          change x.1.1.b + (((x.1.1.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.1.1.b =
            x.1.1.b + y.1.1.b
          rw [hxa, inv_one, Units.val_one, PadicInt.coe_one, one_mul]
        have hta : PadicInt.toZMod ((⟨x.1.1.b, x.2⟩ : ℤ_[p.1]) + (⟨y.1.1.b, y.2⟩ : ℤ_[p.1])) =
          PadicInt.toZMod ⟨x.1.1.b, x.2⟩ + PadicInt.toZMod ⟨y.1.1.b, y.2⟩ := map_add _ _ _
        change PadicInt.toZMod ⟨x.1.1.b + (((x.1.1.a⁻¹ : (ℤ_[p.1])ˣ) : ℤ_[p.1]) : ℚ_[p.1]) * y.1.1.b,
            hxy⟩ =
          PadicInt.toZMod ⟨x.1.1.b, x.2⟩ + PadicInt.toZMod ⟨y.1.1.b, y.2⟩
        rw [hsum, hta] }
  red_surj := fun y => by
    let c : ZMod p.1 := Multiplicative.toAdd y
    let bZ : ℤ_[p.1] := (c.val : ℤ_[p.1])
    refine ⟨⟨⟨⟨1, (bZ : ℚ_[p.1])⟩, rfl⟩, PadicInt.norm_le_one bZ⟩, ?_⟩
    apply Multiplicative.toAdd.injective
    change PadicInt.toZMod (c.val : ℤ_[p.1]) = c
    rw [map_natCast, ZMod.natCast_zmod_val]
  red_ker := fun u => by
    constructor
    · intro h1
      have h0 : PadicInt.toZMod (⟨u.1.1.b, u.2⟩ : ℤ_[p.1]) = 0 := Multiplicative.ofAdd.injective h1
      have hnorm : ‖(⟨u.1.1.b, u.2⟩ : ℤ_[p.1])‖ ≤ (p.1 : ℝ)⁻¹ :=
        (padicInt_toZMod_eq_zero_iff_norm ⟨u.1.1.b, u.2⟩).mp h0
      change ‖u.1.1.b‖ ≤ (p.1 : ℝ) ^ (-(1 : ℤ))
      rw [zpow_neg_one]
      exact hnorm
    · intro hu
      apply Multiplicative.toAdd.injective
      change PadicInt.toZMod (⟨u.1.1.b, u.2⟩ : ℤ_[p.1]) = 0
      apply (padicInt_toZMod_eq_zero_iff_norm ⟨u.1.1.b, u.2⟩).mpr
      change ‖u.1.1.b‖ ≤ (p.1 : ℝ)⁻¹
      have hu' : ‖u.1.1.b‖ ≤ (p.1 : ℝ) ^ (-(1 : ℤ)) := hu
      rwa [zpow_neg_one] at hu'
  modPrime :=
    { bracket := 0
      lcs := fun k => if k = 0 then ⊤ else ⊥
      lcs_zero := rfl
      lcs_succ_le := fun k => by cases k <;> simp
      nilpClass := 1
      lcs_top_zero := rfl
      bracket_mem_lcs := fun _ _ _ _ => by simp
      lcs_succ_span := fun _ => bot_le
      exp :=
        { toFun := fun X => Multiplicative.ofAdd (X.1 0 1)
          invFun := fun y =>
            ⟨(Multiplicative.toAdd y) • matE01 (ZMod p.1),
              Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
          left_inv := fun X => by
            apply Subtype.ext
            dsimp only
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp X.2
            have h01 : X.1 0 1 = c := by rw [← hc]; simp [matE01]
            rw [toAdd_ofAdd, h01, hc]
          right_inv := fun y => by
            apply Multiplicative.toAdd.injective
            simp [matE01] }
      exp_zero := by
        apply Multiplicative.toAdd.injective
        change (0 : Matrix (Fin 2) (Fin 2) (ZMod p.1)) 0 1 = 0
        rfl
      exp_lcs_subgroup := fun k => if k = 0 then ⊤ else ⊥
      mem_exp_lcs := fun k y => by
        cases k with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Subgroup.mem_bot, Submodule.mem_bot]
          constructor
          · intro hy; subst hy; apply Subtype.ext; simp
          · intro h0
            apply Multiplicative.toAdd.injective
            have := congrFun (congrFun (congrArg Subtype.val h0) 0) 1
            simpa [matE01] using this
      exp_lcs_normal := fun k => by cases k <;> simp
      exp_add_mod := fun k x y _ _ => by cases k <;> simp [ofAdd_add]
      exp_comm_mod := fun k x y _ => by cases k <;> simp }
  pow_mem_cong := fun u r _ => by
    have hp : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    change ‖(u ^ (p.1 ^ r)).1.1.b‖ ≤ (p.1 : ℝ) ^ (-(r : ℤ))
    rw [padicUZ_pow_b u (p.1 ^ r), norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p]
    have h2 : ((p.1 : ℝ)⁻¹) ^ r = (p.1 : ℝ) ^ (-(r : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
    rw [h2]
    exact mul_le_of_le_one_right (by positivity) u.2
  pow_gradedMap := fun u r _ => by
    have hp : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    have hdiv : (⟨(u ^ (p.1 ^ r)).1.1.b / ((p.1 : ℚ_[p.1]) ^ r), by
        change ‖(u ^ (p.1 ^ r)).1.1.b / ((p.1 : ℚ_[p.1]) ^ r)‖ ≤ 1
        rw [padicUZ_pow_b u (p.1 ^ r), Nat.cast_pow]
        have hp0 : ((p.1 : ℚ_[p.1]) ^ r) ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr p.2.ne_zero)
        rw [mul_div_cancel_left₀ _ hp0]
        exact u.2⟩ : ℤ_[p.1]) = ⟨u.1.1.b, u.2⟩ := by
      apply Subtype.ext
      change (u ^ (p.1 ^ r)).1.1.b / ((p.1 : ℚ_[p.1]) ^ r) = u.1.1.b
      rw [padicUZ_pow_b u (p.1 ^ r), Nat.cast_pow]
      have hp0 : ((p.1 : ℚ_[p.1]) ^ r) ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr p.2.ne_zero)
      exact mul_div_cancel_left₀ _ hp0
    change (PadicInt.toZMod ⟨(u ^ (p.1 ^ r)).1.1.b / ((p.1 : ℚ_[p.1]) ^ r), _⟩) • matE01 (ZMod p.1) =
      (PadicInt.toZMod ⟨u.1.1.b, u.2⟩) • matE01 (ZMod p.1)
    exact congrArg (fun z => (PadicInt.toZMod z) • matE01 (ZMod p.1)) hdiv

/-! ### 4. Joint consistency witness inhabiting `MixedMotiveData`, `Theorem11CitedInputs`,
`TwoWeightExtension`, `AbelJacobiSetup`, and `CommonTargetSetup` together -/

/-- Rank-0 mixed motive (`n = 0`, `G = R = U = Unit`) with nontrivial 2-step extension tower
`prop12Witness`, providing a fast joint consistency witness for `MixedMotiveData`,
`ResidualDegreeInputs` (at every `D`, with `m = 6q`!), `GradedImageCitedInputs`,
`GajdaPetersenCitedInput`, and `Theorem11CitedInputs`. -/
noncomputable abbrev jointRank0Motive : MixedMotiveData where
  tower := twoStepTower
  prop12Inputs := prop12Witness
  n := 0
  wt := Fin.elim0
  G_Q := fun _ => Unit
  G_Z := fun _ => ⊤
  G_Z_open := fun _ => isOpen_univ
  G_Z_compact := fun _ => isCompact_univ
  R_Q := fun _ => Unit
  R_Z := fun _ => ⊤
  R_Z_open := fun _ => isOpen_univ
  R_Z_compact := fun _ => isCompact_univ
  π_loc := fun _ => MonoidHom.id Unit
  π_loc_cont := fun _ => continuous_id
  π_loc_maps_Z := fun _ _ _ => trivial
  π_Af_open := fun s _ => by
    have : IsOpen (Set.univ : Set (FiniteAdeles (fun _ => Unit) (fun _ => ⊤))) := isOpen_univ
    by_cases hne : s.Nonempty
    · have himg : (RestrictedProduct.mapAlongMonoidHom (R₁ := fun _ => Unit) (R₂ := fun _ => Unit)
          (B₁ := fun _ => ⊤) (B₂ := fun _ => ⊤) (𝓕₁ := Filter.cofinite) (𝓕₂ := Filter.cofinite)
          id Filter.tendsto_id (fun _ => MonoidHom.id Unit)
          (Filter.Eventually.of_forall (fun _ _ _ => Subgroup.mem_top _))) '' s = Set.univ := by
        ext x
        simp only [Set.mem_image, Set.mem_univ, iff_true]
        obtain ⟨y, hy⟩ := hne
        exact ⟨y, hy, Subtype.ext (funext fun _ => rfl)⟩
      rw [himg]; exact this
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]; exact isOpen_empty
  G_rat_pts := {(1, 1)}
  Γ := fun _ _ => ⊤
  Γ_integral := fun _ _ _ _ _ => Subgroup.mem_top _
  Γ_compact := fun _ _ => by
    have : Subsingleton (FiniteAdeles (fun _ => Unit) (fun _ => ⊤)) :=
      ⟨fun _ _ => Subtype.ext (funext fun _ => rfl)⟩
    exact (Set.toFinite _).isCompact
  Γ_antitone := fun _ _ _ => le_rfl
  weightBase := fun _ => 1
  weightBase_central := fun _ _ => rfl
  K_loc := fun _ => ℚ
  matQ := fun _ => 1
  matF := fun _ => 1
  u_Q := fun _ => ⊥
  u_Q_lowering := fun _ _ _ i => i.elim0
  u_F := fun _ => ⊥
  u_F_lowering := fun _ _ _ i => i.elim0
  log_Q := fun _ _ => 0
  log_Q_cleared := fun _ _ => by ext i; exact i.elim0
  badModelPrimes := {primeTwo}
  log_F := fun _ _ => 0
  log_F_cleared := fun _ _ _ _ => by ext i; exact i.elim0
  weightLift_char0 := fun p e _ _ => by
    let bInt : ℕ := if p.1 = 2 then 3 else 2
    have hb : (((bInt ^ e : ℕ) : ℚ)) ≠ 0 := by
      have hpos : 0 < bInt := by dsimp [bInt]; split_ifs <;> decide
      exact_mod_cast (Nat.pow_pos hpos).ne'
    refine ⟨Units.mk0 ((bInt ^ e : ℕ) : ℚ) hb, rfl,
      ⟨fun i => i.elim0, fun i => i.elim0⟩, fun X hX => by rw [Submodule.mem_bot] at hX; subst hX; simp⟩
  weightLift_mod := fun p e _ _ hp2 _ => by
    have h2ne : ((2 ^ e : ℕ) : ZMod p.1) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hdvd : p.1 ∣ 2 := p.2.dvd_of_dvd_pow h0
      have hle : p.1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hge : 2 ≤ p.1 := p.2.two_le
      omega
    refine ⟨Units.mk0 ((2 ^ e : ℕ) : ZMod p.1) h2ne, rfl,
      ⟨fun i => i.elim0, fun i => i.elim0⟩, fun X hX => by rw [Submodule.mem_bot] at hX; subst hX; simp⟩
  tangent_of_vanish_char0 := fun _ _ _ _ _ X hX => by
    rw [Submodule.mem_bot] at hX; subst hX
    unfold evalDualTangent dualOnePlus dualOneMinus
    have h1 : (Matrix.of fun (i j : Fin 0) => TrivSqZeroExt.inl ((1 : Matrix (Fin 0) (Fin 0) ℚ) i j) +
        TrivSqZeroExt.inr ((0 : Matrix (Fin 0) (Fin 0) ℚ) i j)) = 1 :=
      Matrix.ext (fun i _ => i.elim0)
    have h2 : (Matrix.of fun (i j : Fin 0) => TrivSqZeroExt.inl ((1 : Matrix (Fin 0) (Fin 0) ℚ) i j) -
        TrivSqZeroExt.inr ((0 : Matrix (Fin 0) (Fin 0) ℚ) i j)) = 1 :=
      Matrix.ext (fun i _ => i.elim0)
    rw [h1, h2]
    have hconst : ∀ f : MvPolynomial (MatrixTwoVar 0) ℚ,
        TrivSqZeroExt.snd (evalMatrixPair (1 : Matrix (Fin 0) (Fin 0) (TrivSqZeroExt ℚ ℚ)) 1
          (MvPolynomial.map (TrivSqZeroExt.inlHom ℚ ℚ) f)) = 0 := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp [evalMatrixPair]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p v _ => exact v.2.1.elim0
    exact hconst _
  tangent_of_vanish_mod := fun p _ D fZ _ X hX => by
    rw [Submodule.mem_bot] at hX; subst hX
    unfold evalDualTangent dualOnePlus dualOneMinus
    have h1 : (Matrix.of fun (i j : Fin 0) => TrivSqZeroExt.inl ((1 : Matrix (Fin 0) (Fin 0) (ZMod p.1)) i j) +
        TrivSqZeroExt.inr ((0 : Matrix (Fin 0) (Fin 0) (ZMod p.1)) i j)) = 1 :=
      Matrix.ext (fun i _ => i.elim0)
    have h2 : (Matrix.of fun (i j : Fin 0) => TrivSqZeroExt.inl ((1 : Matrix (Fin 0) (Fin 0) (ZMod p.1)) i j) -
        TrivSqZeroExt.inr ((0 : Matrix (Fin 0) (Fin 0) (ZMod p.1)) i j)) = 1 :=
      Matrix.ext (fun i _ => i.elim0)
    rw [h1, h2]
    have hconst : ∀ f : MvPolynomial (MatrixTwoVar 0) (ZMod p.1),
        TrivSqZeroExt.snd (evalMatrixPair (1 : Matrix (Fin 0) (Fin 0) (TrivSqZeroExt (ZMod p.1) (ZMod p.1))) 1
          (MvPolynomial.map (TrivSqZeroExt.inlHom (ZMod p.1) (ZMod p.1)) f)) = 0 := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp [evalMatrixPair]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p v _ => exact v.2.1.elim0
    exact hconst _
  exp_prod_open_of_basis := fun _ N _ _ _ _ _ _ => by
    have heq : (N : Set (MonoidHom.id Unit).ker) = Set.univ := by
      ext x; simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
      rw [Subsingleton.elim x 1]; exact N.one_mem
    rw [heq]; exact isOpen_univ
  N_loc_closed_in_UQ := fun _ _ _ => isClosed_discrete _
  unipotentCong := fun p _ =>
    { cong := fun _ => ⊤
      cong_zero := rfl
      cong_antitone := fun _ => le_rfl
      cong_open := fun _ => isOpen_univ
      cong_basis := fun s _ h1 => ⟨0, fun x _ => by rwa [Subsingleton.elim x 1]⟩
      gradedMap := fun _ _ => 1
      gradedMap_surj := fun _ _ y => ⟨1, Subsingleton.elim _ _⟩
      gradedMap_ker := fun _ _ _ => ⟨fun _ => Subgroup.mem_top _, fun _ => rfl⟩
      H := Unit
      red := 1
      red_surj := fun _ => ⟨1, rfl⟩
      red_ker := fun _ => ⟨fun _ => Subgroup.mem_top _, fun _ => rfl⟩
      modPrime :=
        { bracket := 0
          lcs := fun _ => ⊥
          lcs_zero := Subsingleton.elim _ _
          lcs_succ_le := fun _ => le_rfl
          nilpClass := 0
          lcs_top_zero := rfl
          bracket_mem_lcs := fun _ _ _ _ => by simp
          lcs_succ_span := fun _ => bot_le
          exp := { toFun := fun _ => (), invFun := fun _ => 0,
                   left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => rfl }
          exp_zero := rfl
          exp_lcs_subgroup := fun _ => ⊤
          mem_exp_lcs := fun _ _ => by simp
          exp_lcs_normal := fun _ => inferInstance
          exp_add_mod := fun _ _ _ _ _ => trivial
          exp_comm_mod := fun _ _ _ _ => trivial }
      pow_mem_cong := fun _ _ _ => trivial
      pow_gradedMap := fun _ _ _ => Subsingleton.elim _ _ }
  log_F_eq_red := fun _ _ _ => Subsingleton.elim _ _

/-- Bundled local integral ring `ℤ_ℓ` and local field `ℚ_ℓ` for prime `ℓ` (and `ℤ`/`ℚ` otherwise),
avoiding any `split_ifs` instance diamond. -/
structure LocalPadicBundle (ℓ : ℕ) where
  R : Type
  [instCommRing : CommRing R]
  K : Type
  [instField : Field K]
  [instCharZero : CharZero K]
  toFrac : R →+* K
  toFrac_inj : Function.Injective toFrac
  toRes : R →+* ZMod ℓ

attribute [instance] LocalPadicBundle.instCommRing LocalPadicBundle.instField
  LocalPadicBundle.instCharZero

noncomputable def mkLocalPadicBundle (ℓ : ℕ) : LocalPadicBundle ℓ :=
  if h : Nat.Prime ℓ then
    have : Fact (Nat.Prime ℓ) := ⟨h⟩
    { R := ℤ_[ℓ]
      K := ℚ_[ℓ]
      toFrac := { toFun := (↑), map_one' := PadicInt.coe_one, map_mul' := PadicInt.coe_mul,
                  map_zero' := PadicInt.coe_zero, map_add' := PadicInt.coe_add }
      toFrac_inj := fun _ _ hEq => Subtype.ext hEq
      toRes := PadicInt.toZMod }
  else
    { R := ℤ
      K := ℚ
      toFrac := Int.castRingHom ℚ
      toFrac_inj := Int.cast_injective
      toRes := Int.castRingHom (ZMod ℓ) }

/-- Complete joint `Theorem11CitedInputs jointRank0Motive` inhabiting `ResidualDegreeInputs`
(with exact `m = 6q`, `R_loc ℓ = ℤ_[ℓ]`, `K_loc ℓ = ℚ_[ℓ]`, `K2 = ℚ_[2]`!),
`GradedImageCitedInputs`, and `GajdaPetersenCitedInput`! -/
noncomputable def jointTheorem11CitedWitness : Theorem11CitedInputs jointRank0Motive where
  residual := fun F hF D =>
    { redImage_one := fun ℓ hℓ => by
        simp only [hℓ, ↓reduceDIte]
        exact ⟨1, ⟨1, trivial, rfl⟩, by ext i <;> exact i.elim0⟩
      redImage_mul := fun ℓ hℓ p q _ _ => by
        simp only [hℓ, ↓reduceDIte]
        exact ⟨1, ⟨1, trivial, rfl⟩, by ext i <;> exact i.elim0⟩
      R_loc := fun ℓ => (mkLocalPadicBundle ℓ).R
      K_loc := fun ℓ => (mkLocalPadicBundle ℓ).K
      toFrac := fun ℓ => (mkLocalPadicBundle ℓ).toFrac
      toFrac_injective := fun ℓ => (mkLocalPadicBundle ℓ).toFrac_inj
      toRes := fun ℓ => (mkLocalPadicBundle ℓ).toRes
      G_loc_pts := fun _ => {(1, 1)}
      integralEq_vanish_loc := fun ℓ _ fZ hfZ p hp => by
        rw [Set.mem_singleton_iff] at hp; subst hp
        have hQ : evalMatrixPair (1 : Matrix (Fin 0) (Fin 0) ℚ) 1
            (MvPolynomial.map (Int.castRingHom ℚ) fZ.1) = 0 :=
          hfZ (1, 1) (Set.mem_singleton _)
        have hK : ∀ g : MvPolynomial (MatrixTwoVar 0) ℤ,
            evalMatrixPair (1 : Matrix (Fin 0) (Fin 0) (mkLocalPadicBundle ℓ).K) 1
              (MvPolynomial.map (Int.castRingHom (mkLocalPadicBundle ℓ).K) g) =
            ((evalMatrixPair (1 : Matrix (Fin 0) (Fin 0) ℚ) 1
              (MvPolynomial.map (Int.castRingHom ℚ) g) : ℚ) : (mkLocalPadicBundle ℓ).K) := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C a => simp [evalMatrixPair]
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p v _ => exact v.2.1.elim0
        rw [hK fZ.1, hQ, Rat.cast_zero]
      redImage_local_lift := fun ℓ _ q _ => by
        refine ⟨1, 1, ?_, by ext i; exact i.elim0, by ext i; exact i.elim0⟩
        rw [Set.mem_singleton_iff]
        exact Prod.ext (Matrix.ext fun i _ => i.elim0) (Matrix.ext fun i _ => i.elim0)
      numSummands := 1
      initDeg := fun _ => 0
      initTwist := fun _ => 0
      mkAffine := fun q _ =>
        { m := 6 * q
          n := 1
          wt := fun _ => (6 * q : ℤ)
          wt_lower := fun _ => le_rfl
          wt_upper := fun _ => by omega
          hodgeP := fun _ => 0
          hodgeQ := fun _ => 0
          hodgeP_le := fun _ => Nat.zero_le _
          hodgeQ_le := fun _ => Nat.zero_le _
          w := 2 * (6 * q)
          hw := rfl
          h := 2 * (6 * q)
          hh := le_rfl }
      mkAffine_dim := fun _ _ => rfl
      mkRowInputs := fun q _ =>
        { seed := pureSeedModelWitness _
          row := fun _ => 1
          Gal := Unit
          rhoMod := fun _ => 1
          K2 := ℚ_[2]
          Gal2 := Unit
          rho2 := 1
          rho2Mod := fun _ => 1
          dyadic_span_persists := fun H _ v hv _ => by
            simpa using hv ⟨1, H.one_mem⟩
          minimal_container_descent := fun ℓ _ _ Δ _ hkill hviol => by
            exfalso
            apply hviol 0
            intro v hv
            have hv0 : v 0 = 0 := by simpa using hkill 0 v hv
            refine ⟨0, fun _ => by simp, fun i => ?_⟩
            fin_cases i; simp [hv0]
          build_wire_sequence := fun ℓ _ _ Δ _ hkill hviol => by
            intros
            exfalso
            apply hviol 0
            intro v hv
            have hv0 : v 0 = 0 := by simpa using hkill 0 v hv
            refine ⟨0, fun _ => by simp, fun i => ?_⟩
            fin_cases i; simp [hv0] }
      sublatticeA := fun _ _ => ⊤
      sublatticeA_saturated := fun _ _ _ _ _ _ => trivial
      psi := fun _ _ =>
        { toFun := fun v => ⟨MvPolynomial.C (v.1 0), by
            change (MvPolynomial.C (v.1 0)).totalDegree ≤ D
            rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le D⟩
          map_add' := fun a b => Subtype.ext (by simp)
          map_smul' := fun c a => Subtype.ext (by simp [Algebra.smul_def]) }
      cokerBound := fun _ _ => 1
      cokerBound_pos := fun _ _ => zero_lt_one
      psi_coker_annih := fun _ _ f => by
        refine ⟨⟨fun _ => f.1.coeff 0, trivial⟩, Subtype.ext ?_⟩
        change MvPolynomial.C (f.1.coeff 0) = ((1 : ℕ) : ℤ) • f.1
        rw [Nat.cast_one, one_zsmul]
        induction f.1 using MvPolynomial.induction_on with
        | C a => rw [MvPolynomial.coeff_zero_C]
        | add p q hp hq =>
          have h1 : (p + q).coeff 0 = p.coeff 0 + q.coeff 0 := rfl
          rw [h1, map_add, hp, hq]
        | mul_X p v _ => exact v.2.1.elim0
      row_extends_eval := fun _ _ v => by
        change ∑ _ : Fin 1, (1 : ℤ) * v.1 0 = evalIdentity 0 (MvPolynomial.C (v.1 0))
        simp [evalIdentity, evalMatrixPair]
      spec_gal_to_redImage := fun _ _ _ _ _ => (1, 1)
      spec_gal_mem_redImage := fun _ _ ℓ hℓ _ => by
        simp only [hℓ, ↓reduceDIte]
        exact ⟨1, ⟨1, trivial, rfl⟩, by ext i <;> exact i.elim0⟩
      spec_cyclotomic := fun _ _ _ _ _ => 1
      psi_mod_equivariant := fun _ _ ℓ _ _ v =>
        ⟨v, fun _ => rfl, by simp [reducePolyDegLe, rightTranslatePoly]⟩
      dyadic_gal_matrix := fun _ _ _ => (1, 1)
      dyadic_cyclotomic := fun _ _ _ => 1
      dyadic_cyclotomic_ne_zero := fun _ _ _ => one_ne_zero
      dyadic_row_eval := fun _ _ _ v => by
        simp [evalMatrixPair]
      dyadic_orbit_zariski_dense := fun _ _ f hγ p hp => by
        rw [Set.mem_singleton_iff] at hp
        subst hp
        have h0 := hγ ()
        have hcast : ∀ g : MvPolynomial (MatrixTwoVar 0) ℤ,
            evalMatrixPair (1 : Matrix (Fin 0) (Fin 0) ℚ_[2]) 1
              (MvPolynomial.map (Int.castRingHom ℚ_[2]) g) =
            ((evalMatrixPair (1 : Matrix (Fin 0) (Fin 0) ℚ) 1
              (MvPolynomial.map (Int.castRingHom ℚ) g) : ℚ) : ℚ_[2]) := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C a => simp [evalMatrixPair]
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p v _ => exact v.2.1.elim0
        rw [hcast f.1] at h0
        exact Rat.cast_injective (α := ℚ_[2]) (by simpa using h0) }
  graded := fun F hF =>
    { badPrimes := {primeTwo}
      compOrder := 1
      hcompOrder := zero_lt_one
      C_P := 1
      hC_P := zero_lt_one
      P_Z := fun _ _ => Unit
      f_loc := fun _ _ => 1
      Γ_P := fun _ _ => ⊤
      f_maps_into_πΓ := fun _ _ x _ => by
        rw [Subsingleton.elim x 1]; exact Subgroup.one_mem _
      proj_index_bound := fun _ _ => ⟨by simp, by simp⟩
      R_F := fun _ _ => Unit
      redR := fun _ _ => 1
      im_f_bar := fun _ _ => ⊤
      torsorClass := fun _ _ _ => 0
      torsor_lang_equiv := fun _ _ _ _ _ => trivial
      smooth_lift := fun _ _ r _ => ⟨(), Subsingleton.elim _ _⟩
      bad_prime_finite := fun p _ => by
        have htop : jointRank0Motive.πΓ_loc_in_RZ F hF p = ⊤ := by
          apply le_antisymm le_top
          intro x _
          rw [Subsingleton.elim x 1]
          exact Subgroup.one_mem _
        rw [htop, Subgroup.index_top]; exact zero_lt_one }
  gp :=
    { numPieces := 1
      pieceDeg := fun _ => 0
      pieceTwist := fun _ => 0
      ambient_independence := fun _ _ _ _ F hF =>
        ⟨F, le_rfl, hF, fun _ => Unit, fun _ => inferInstance, fun _ => ⊤, ⊤,
          fun _ => MonoidHom.id Unit, fun _ _ _ => Subgroup.mem_top _,
          fun _ _ => Subgroup.mem_top _, fun _ _ _ => Subgroup.mem_top _, by
            ext x; simp only [Subgroup.mem_top, Subgroup.mem_map, true_and, true_iff]
            exact ⟨x, Subtype.ext (funext fun _ => rfl)⟩⟩ }

/-- Non-degenerate two-weight extension of rank `r = 2` where `G = U = Multiplicative ℚ`
acts by `u • ((h₀, h₁), t) = ((h₀ + u * t, h₁), t)`.
Its smallest support is `W = {(x, 0) : x ∈ ℚ}` (`⊥ < W < ⊤`). -/
abbrev twoWeightWitness : TwoWeightExtension (2 * 1) where
  G := Multiplicative ℚ
  U := ⊤
  E := (Fin 2 → ℚ) × ℚ
  ι := LinearMap.inl ℚ (Fin 2 → ℚ) ℚ
  q := LinearMap.snd ℚ (Fin 2 → ℚ) ℚ
  ι_injective := fun _ _ h => (Prod.mk.inj h).1
  q_surjective := fun t => ⟨(0, t), rfl⟩
  exact_ker_range := by
    ext ⟨h, t⟩
    simp [LinearMap.mem_ker, LinearMap.mem_range, eq_comm]
  act :=
    { toFun := fun u =>
        { toFun := fun x => (![x.1 0 + Multiplicative.toAdd u * x.2, x.1 1], x.2)
          map_add' := fun x y => by
            apply Prod.ext
            · ext i; fin_cases i <;> simp; ring
            · simp
          map_smul' := fun c x => by
            apply Prod.ext
            · ext i; fin_cases i <;> simp; ring
            · simp
          invFun := fun x => (![x.1 0 - Multiplicative.toAdd u * x.2, x.1 1], x.2)
          left_inv := fun x => by
            apply Prod.ext
            · ext i; fin_cases i <;> simp
            · simp
          right_inv := fun x => by
            apply Prod.ext
            · ext i; fin_cases i <;> simp
            · simp }
      map_one' := by
        apply LinearEquiv.ext
        intro x
        apply Prod.ext
        · ext i; fin_cases i <;> simp
        · rfl
      map_mul' := fun u₁ u₂ => by
        apply LinearEquiv.ext
        intro x
        apply Prod.ext
        · ext i; fin_cases i <;> simp [toAdd_mul]; ring
        · rfl }
  act_H := 1
  act_ι := fun _ h => by
    apply Prod.ext
    · ext i; fin_cases i <;> simp
    · simp
  act_q := fun _ _ => rfl
  U_trivial_H := fun _ _ => rfl
  smul_U := fun c u => ⟨Multiplicative.ofAdd (c * Multiplicative.toAdd u.1), trivial⟩
  smul_U_act := fun c u e _ => by
    apply Prod.ext
    · ext i
      fin_cases i
      · change e.1 0 + (c * Multiplicative.toAdd u.1) * e.2 - e.1 0 =
          c * (e.1 0 + Multiplicative.toAdd u.1 * e.2 - e.1 0)
        ring
      · change e.1 1 - e.1 1 = c * (e.1 1 - e.1 1)
        ring
    · simp
  reductive_splitting := fun B _ hU => by
    refine ⟨(0, 1), rfl, fun g => ?_⟩
    have hmem : ![Multiplicative.toAdd g, 0] ∈ B := by
      refine hU ⟨g, trivial⟩ (0, 1) rfl ![Multiplicative.toAdd g, 0] ?_
      apply Prod.ext
      · ext i; fin_cases i <;> simp
      · simp
    refine ⟨![Multiplicative.toAdd g, 0], hmem, ?_⟩
    apply Prod.ext
    · ext i; fin_cases i <;> simp
    · simp

lemma mem_twoWeightWitness_support (v : Fin 2 → ℚ) :
    v ∈ twoWeightWitness.supportSubspace (0, 1) rfl ↔ v 1 = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hspec : twoWeightWitness.ι (twoWeightWitness.translationMap (0, 1) rfl u) =
        twoWeightWitness.act u.1 (0, 1) - (0, 1) :=
      Classical.choose_spec (show _ ∈ LinearMap.range twoWeightWitness.ι by
        rw [← twoWeightWitness.exact_ker_range, LinearMap.mem_ker]; simp)
    have := congrFun (congrArg Prod.fst hspec) 1
    simpa using this
  · intro hv1
    refine ⟨⟨Multiplicative.ofAdd (v 0), trivial⟩, ?_⟩
    have hspec : twoWeightWitness.ι
        (twoWeightWitness.translationMap (0, 1) rfl ⟨Multiplicative.ofAdd (v 0), trivial⟩) =
        twoWeightWitness.act (Multiplicative.ofAdd (v 0)) (0, 1) - (0, 1) :=
      Classical.choose_spec (show _ ∈ LinearMap.range twoWeightWitness.ι by
        rw [← twoWeightWitness.exact_ker_range, LinearMap.mem_ker]; simp)
    ext i
    have hi := congrFun (congrArg Prod.fst hspec) i
    fin_cases i
    · simp at hi
      exact hi.trans (toAdd_ofAdd (v 0))
    · simp at hi
      exact hi.trans hv1.symm

theorem twoWeightWitness_proper_support :
    let W := twoWeightWitness.supportSubspace (0, 1) rfl
    W ≠ ⊥ ∧ W ≠ ⊤ := by
  intro W
  constructor
  · intro hbot
    have hmem : (![1, 0] : Fin 2 → ℚ) ∈ W := (mem_twoWeightWitness_support ![1, 0]).mpr rfl
    rw [hbot] at hmem
    have : (![1, 0] : Fin 2 → ℚ) 0 = 0 := congrFun hmem 0
    norm_num at this
  · intro htop
    have hmem : (![0, 1] : Fin 2 → ℚ) ∈ W := by rw [htop]; trivial
    have h1 : (1 : ℚ) = 0 := (mem_twoWeightWitness_support ![0, 1]).mp hmem
    norm_num at h1

/-- Complete joint witness inhabiting `AbelJacobiSetup (2 * 1)` and `CommonTargetSetup 2 1`
together with `jointRank0Motive` and `jointTheorem11CitedWitness` (`G_L = ker ρ_T`,
`ajHom` defined from `ρ_E`, `galToMotive` surjective, `J_ambient = ℚ`, Griffiths torsion
`D = ℤ^2` on the split `r = 2` trivial-displacement extension). -/
noncomputable abbrev splitTwoWeightWitness : TwoWeightExtension (2 * 1) where
  G := Unit
  U := ⊤
  E := (Fin 2 → ℚ) × ℚ
  ι := LinearMap.inl ℚ (Fin 2 → ℚ) ℚ
  q := LinearMap.snd ℚ (Fin 2 → ℚ) ℚ
  ι_injective := fun _ _ h => (Prod.mk.inj h).1
  q_surjective := fun t => ⟨(0, t), rfl⟩
  exact_ker_range := by ext ⟨h, t⟩; simp [LinearMap.mem_ker, LinearMap.mem_range, eq_comm]
  act := 1
  act_H := 1
  act_ι := fun _ _ => rfl
  act_q := fun _ _ => rfl
  U_trivial_H := fun _ _ => rfl
  smul_U := fun _ u => u
  smul_U_act := fun _ _ _ _ => by simp
  reductive_splitting := fun _ _ _ =>
    ⟨(0, 1), rfl, fun _ => ⟨0, Submodule.zero_mem _, by apply Prod.ext <;> simp⟩⟩

/-- Profinite-multiple topology on any additive group `M`: `U` is open iff every `x ∈ U`
admits `m ≥ 1` with `x + m • M ⊆ U`. Satisfies `IsTopologicalAddGroup` and both neighborhood-basis
properties of `W(𝔸_f)` cleanly! -/
@[instance_reducible]
def profiniteTop (M : Type*) [AddCommGroup M] : TopologicalSpace M where
  IsOpen U := ∀ x ∈ U, ∃ m : ℕ, 0 < m ∧ ∀ w : M, x + m • w ∈ U
  isOpen_univ := fun _ _ => ⟨1, zero_lt_one, fun _ => trivial⟩
  isOpen_inter := fun _ _ hU hV x ⟨hxU, hxV⟩ => by
    obtain ⟨m₁, hm₁, h1⟩ := hU x hxU
    obtain ⟨m₂, hm₂, h2⟩ := hV x hxV
    refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, fun w => ⟨?_, ?_⟩⟩
    · rw [mul_comm, mul_nsmul]; exact h1 (m₂ • w)
    · rw [mul_nsmul]; exact h2 (m₁ • w)
  isOpen_sUnion := fun _ hS x ⟨t, htS, hxt⟩ => by
    obtain ⟨m, hm, hmt⟩ := hS t htS x hxt
    exact ⟨m, hm, fun w => ⟨t, htS, hmt w⟩⟩

lemma isTopologicalAddGroup_profiniteTop (M : Type*) [AddCommGroup M] :
    @IsTopologicalAddGroup M (profiniteTop M) _ := by
  let _ : TopologicalSpace M := profiniteTop M
  have hcadd : ContinuousAdd M := ⟨by
    rw [continuous_def]
    intro U hU
    rw [isOpen_prod_iff]
    intro a b hab
    obtain ⟨m, hm, hmb⟩ := hU (a + b) hab
    refine ⟨{x | ∃ w : M, x = a + m • w}, {y | ∃ w : M, y = b + m • w}, ?_, ?_,
      ⟨0, by simp⟩, ⟨0, by simp⟩, ?_⟩
    · rintro _ ⟨w₀, rfl⟩
      refine ⟨m, hm, fun w => ⟨w₀ + w, by rw [smul_add, add_assoc]⟩⟩
    · rintro _ ⟨w₀, rfl⟩
      refine ⟨m, hm, fun w => ⟨w₀ + w, by rw [smul_add, add_assoc]⟩⟩
    · rintro ⟨x, y⟩ ⟨⟨w₁, rfl⟩, ⟨w₂, rfl⟩⟩
      change (a + m • w₁) + (b + m • w₂) ∈ U
      have heq : (a + m • w₁) + (b + m • w₂) = (a + b) + m • (w₁ + w₂) := by
        rw [smul_add]; abel
      rw [heq]; exact hmb (w₁ + w₂)⟩
  have hcneg : ContinuousNeg M := ⟨by
    rw [continuous_def]
    intro U hU x hx
    obtain ⟨m, hm, hmx⟩ := hU (-x) hx
    refine ⟨m, hm, fun w => ?_⟩
    change -(x + m • w) ∈ U
    have heq : -(x + m • w) = (-x) + m • (-w) := by rw [smul_neg, neg_add]
    rw [heq]; exact hmx (-w)⟩
  exact {}

/-- Helper: `splitTwoWeightWitness.supportSubspace (0, 1) rfl = ⊥`. -/
lemma splitTwoWeightWitness_support_eq_bot :
    splitTwoWeightWitness.supportSubspace (0, 1) rfl = ⊥ := by
  ext v
  simp only [Submodule.mem_bot, TwoWeightExtension.supportSubspace, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    apply splitTwoWeightWitness.ι_injective
    have hspec : splitTwoWeightWitness.ι (splitTwoWeightWitness.translationMap (0, 1) rfl u) =
        splitTwoWeightWitness.act u.1 (0, 1) - (0, 1) :=
      Classical.choose_spec (show splitTwoWeightWitness.act u.1 (0, 1) - (0, 1) ∈
        LinearMap.range splitTwoWeightWitness.ι by
        rw [← splitTwoWeightWitness.exact_ker_range, LinearMap.mem_ker]; simp)
    rw [hspec]
    change ((0 : Fin 2 → ℚ), (1 : ℚ)) - ((0 : Fin 2 → ℚ), (1 : ℚ)) = (0, 0)
    exact sub_self ((0 : Fin 2 → ℚ), (1 : ℚ))
  · intro hv; subst hv
    refine ⟨1, ?_⟩
    apply splitTwoWeightWitness.ι_injective
    have hspec : splitTwoWeightWitness.ι (splitTwoWeightWitness.translationMap (0, 1) rfl 1) =
        splitTwoWeightWitness.act (1 : Unit) (0, 1) - (0, 1) :=
      Classical.choose_spec (show splitTwoWeightWitness.act (1 : Unit) (0, 1) - (0, 1) ∈
        LinearMap.range splitTwoWeightWitness.ι by
        rw [← splitTwoWeightWitness.exact_ker_range, LinearMap.mem_ker]; simp)
    rw [hspec]
    change ((0 : Fin 2 → ℚ), (1 : ℚ)) - ((0 : Fin 2 → ℚ), (1 : ℚ)) = (0, 0)
    exact sub_self ((0 : Fin 2 → ℚ), (1 : ℚ))

noncomputable abbrev jointAbelJacobiWitness : AbelJacobiSetup (2 * 1) where
  ext := splitTwoWeightWitness
  liftE := (0, 1)
  liftE_q := rfl
  motive := jointRank0Motive
  T_hat := Fin 2 → ℤ
  E_hat := (Fin 2 → ℤ) × ℤ
  ι_hat := AddMonoidHom.inl (Fin 2 → ℤ) ℤ
  ι_hat_injective := fun _ _ h => (Prod.mk.inj h).1
  e_hat := (0, 1)
  G_K := Unit
  ρ_T := 1
  ρ_E := 1
  ρ_intertwine := fun _ _ => rfl
  ρ_E_disp := fun _ => ⟨0, by apply Prod.ext <;> simp⟩
  G_F := fun _ => ⊤
  G_F_finite_index := fun _ => by simp
  T_W_hat := fun W => (saturatedLattice W).toAddSubgroup
  T_W_hat_saturated := fun W k hk x hx => by
    change (fun i => (x i : ℚ)) ∈ W
    have hkx : (fun i => ((k • x) i : ℚ)) ∈ W := hx
    have hsm : (fun i => ((k • x) i : ℚ)) = (k : ℚ) • (fun i => (x i : ℚ)) := by ext i; simp
    rw [hsm] at hkx
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hinv := W.smul_mem (k : ℚ)⁻¹ hkx
    rwa [inv_smul_smul₀ hk0] at hinv
  W_Af := fun W => (saturatedLattice W : Type)
  instTopWAf := fun W => profiniteTop (saturatedLattice W : Type)
  instIsTopAddGroupWAf := fun W => isTopologicalAddGroup_profiniteTop (saturatedLattice W : Type)
  embed_W_Af := fun _ => AddMonoidHom.id _
  embed_W_Af_injective := fun _ => Function.injective_id
  W_Af_nhds_contains_multiple := fun _ U hU h0 => by
    obtain ⟨m, hm, hmw⟩ := hU 0 h0
    exact ⟨m, hm, fun w => by simpa using hmw w⟩
  embed_W_Af_open_of_multiple := fun W S _ m hm hmul => by
    intro x hx
    obtain ⟨x', hx', rfl⟩ := hx
    refine ⟨m, hm, fun w => ⟨x' + m • w, ?_, rfl⟩⟩
    exact S.add_mem hx' (hmul w.1 w.2)
  cleared_splitting_lift := fun _ _ _ _ =>
    ⟨1, (0, 1), 0, zero_lt_one, by apply Prod.ext <;> simp,
      fun _ _ => ⟨0, zero_mem _, by apply Prod.ext <;> simp⟩⟩
  tau_Af := 1
  sec_Af := fun _ => ⟨fun _ => 1, Filter.Eventually.of_forall (fun _ => Subgroup.mem_top _)⟩
  sec_Af_cont := @continuous_const _ _ (profiniteTop _) _ _
  sec_Af_zero := Subtype.ext (funext fun _ => rfl)
  tau_sec := fun w => by
    apply Subtype.ext
    have hw0 : (fun i => (w.1 i : ℚ)) ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) :=
      splitTwoWeightWitness_support_eq_bot ▸ w.2
    ext i
    have hi : (w.1 i : ℚ) = 0 := congrFun ((Submodule.mem_bot ℚ).mp hw0) i
    exact (Int.cast_eq_zero.mp hi).symm
  galToMotive := fun _ _ => 1
  galToMotive_surj := fun _ _ x => ⟨1, Subtype.ext (Subtype.ext (funext fun _ => rfl))⟩
  galToMotive_unipotent_fixes_T := fun _ _ _ _ _ => rfl
  galToMotive_unipotent_disp := fun _ _ _ _ _ t ht _ => by
    apply Subtype.ext
    have hw0 : (fun i => (t i : ℚ)) ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) :=
      splitTwoWeightWitness_support_eq_bot ▸ ht
    ext i
    have hi : (t i : ℚ) = 0 := congrFun ((Submodule.mem_bot ℚ).mp hw0) i
    exact Int.cast_eq_zero.mp hi

noncomputable abbrev jointCommonTargetWitness : CommonTargetSetup 2 1 where
  base := jointAbelJacobiWitness
  coordEquiv :=
    { toFun := fun i => (i, 0)
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, j⟩ => by fin_cases j; rfl }
  redMod := fun n _ =>
    { toFun := fun x i _ => (x i : ZMod n)
      map_zero' := by ext i j; change ((0 : ℤ) : ZMod n) = 0; exact Int.cast_zero
      map_add' := fun a b => by ext i j; change ((a i + b i : ℤ) : ZMod n) = _; exact Int.cast_add _ _ }
  redMod_TW_subset := fun _ _ _ x hx => ⟨⟨x, hx⟩, fun _ _ => rfl⟩
  redMod_TW_surj := fun _ _ _ w => ⟨w.1, w.2, fun _ _ => rfl⟩
  common_target_G_equivariant := fun _ _ _ h => h
  J_ambient := ℚ
  latticeToJ :=
    { toFun := fun v => (v 0 : ℚ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  griffithsClass := fun _ => 0
  griffiths_rat_split_iff := fun a => by
    constructor
    · intro _
      refine ⟨fun _ _ h => h, (0, 1), rfl,
        fun _ => ⟨0, fun _ => by simp, by apply Prod.ext <;> simp⟩⟩
    · intro _; exact ⟨0, by simp⟩

end MixedMumfordTate.NonVacuity
