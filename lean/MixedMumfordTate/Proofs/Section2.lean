-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import MixedMumfordTate.Defs.AffineComparison
public import MixedMumfordTate.Defs.WeightAlgebra
public import MixedMumfordTate.Proofs.LatticeSmithProofs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

namespace MixedMumfordTate

/-! ### 1. Asymptotic helpers for Lemma 2.2 & Lemma 2.3 -/

/-- If `|x| ≤ C₀ * (1 / u + ξ)` for all `u ≥ 1` and `ξ > 0` (with `C₀ ≥ 0`), then `x = 0`. -/
lemma eq_zero_of_abs_le_inv_add {x C₀ : ℝ} (hC : 0 ≤ C₀)
    (h : ∀ u ξ : ℝ, 1 ≤ u → 0 < ξ → |x| ≤ C₀ * (1 / u + ξ)) :
    x = 0 := by
  by_contra hx
  have hpos : 0 < |x| := abs_pos.mpr hx
  by_cases hC0 : C₀ = 0
  · have hle := h 1 1 le_rfl one_pos
    rw [hC0, zero_mul] at hle
    linarith
  · have hCpos : 0 < C₀ := lt_of_le_of_ne hC (Ne.symm hC0)
    let u : ℝ := max 1 (4 * C₀ / |x|)
    let ξ : ℝ := |x| / (4 * C₀)
    have hu1 : 1 ≤ u := le_max_left _ _
    have hξpos : 0 < ξ := by positivity
    have hle := h u ξ hu1 hξpos
    have h1u : 1 / u ≤ |x| / (4 * C₀) := by
      have hu2 : 4 * C₀ / |x| ≤ u := le_max_right _ _
      have hpos1 : 0 < 4 * C₀ / |x| := by positivity
      have hinv := one_div_le_one_div_of_le hpos1 hu2
      simpa [one_div_div] using hinv
    have hsum : C₀ * (1 / u + ξ) ≤ |x| / 2 := by
      have h1 : 1 / u + ξ ≤ |x| / (2 * C₀) := by
        calc 1 / u + ξ ≤ |x| / (4 * C₀) + |x| / (4 * C₀) := by dsimp only [ξ]; linarith
          _ = |x| / (2 * C₀) := by ring
      have h2 : C₀ * (1 / u + ξ) ≤ C₀ * (|x| / (2 * C₀)) :=
        mul_le_mul_of_nonneg_left h1 hC
      have h3 : C₀ * (|x| / (2 * C₀)) = |x| / 2 := by field_simp [ne_of_gt hCpos]
      linarith
    linarith

/-- For any `TwoPrimeSequence Y`, `(seq.kNat t : ℝ) → ∞` as `t → ∞`. -/
lemma twoPrime_kNat_tendsto {Y : AffineCohomologySetup} (seq : TwoPrimeSequence Y) :
    Filter.Tendsto (fun t => (seq.kNat t : ℝ)) Filter.atTop Filter.atTop := by
  have hrpow : Filter.Tendsto (fun t => (seq.ℓ t : ℝ) ^ seq.ν) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop seq.hν).comp seq.ℓ_tendsto
  refine Filter.tendsto_atTop_mono (fun t => ?_) hrpow
  rw [seq.hkNat_eq t]
  exact Nat.le_ceil _

/-- For any `TwoPrimeSequence Y`, `Real.log (seq.kNat t : ℝ) → ∞` as `t → ∞`. -/
lemma twoPrime_log_kNat_tendsto {Y : AffineCohomologySetup} (seq : TwoPrimeSequence Y) :
    Filter.Tendsto (fun t => Real.log (seq.kNat t : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp (twoPrime_kNat_tendsto seq)

/-- Core ceiling-scale ratio limit: `log (ℓ t) / log (kNat t) → 1 / ν`. -/
lemma twoPrime_log_ell_div_log_kNat_tendsto {Y : AffineCohomologySetup} (seq : TwoPrimeSequence Y) :
    Filter.Tendsto (fun t => Real.log (seq.ℓ t : ℝ) / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds (1 / seq.ν)) := by
  -- First show log (kNat t) / log (ℓ t) → ν by squeeze theorem
  have hlog_ell_top : Filter.Tendsto (fun t => Real.log (seq.ℓ t : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp seq.ℓ_tendsto
  have hlog2_div : Filter.Tendsto (fun t => Real.log 2 / Real.log (seq.ℓ t : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_ell_top
  have hupper_lim : Filter.Tendsto (fun t => seq.ν + Real.log 2 / Real.log (seq.ℓ t : ℝ))
      Filter.atTop (nhds seq.ν) := by
    simpa using tendsto_const_nhds.add hlog2_div
  have hinv_lim : Filter.Tendsto (fun t => Real.log (seq.kNat t : ℝ) / Real.log (seq.ℓ t : ℝ))
      Filter.atTop (nhds seq.ν) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [seq.ℓ_tendsto.eventually_gt_atTop (1 : ℝ)] with t ht
      have hℓpos : 0 < (seq.ℓ t : ℝ) := lt_trans zero_lt_one ht
      have hlogℓ_pos : 0 < Real.log (seq.ℓ t : ℝ) := Real.log_pos ht
      have hrpow_pos : 0 < (seq.ℓ t : ℝ) ^ seq.ν := Real.rpow_pos_of_pos hℓpos _
      have hle_k : (seq.ℓ t : ℝ) ^ seq.ν ≤ (seq.kNat t : ℝ) := by
        rw [seq.hkNat_eq t]; exact Nat.le_ceil _
      have hlog_le : seq.ν * Real.log (seq.ℓ t : ℝ) ≤ Real.log (seq.kNat t : ℝ) := by
        rw [← Real.log_rpow hℓpos]
        exact Real.log_le_log hrpow_pos hle_k
      exact (le_div_iff₀ hlogℓ_pos).mpr hlog_le
    · filter_upwards [seq.ℓ_tendsto.eventually_gt_atTop (1 : ℝ),
        ((tendsto_rpow_atTop seq.hν).comp seq.ℓ_tendsto).eventually_ge_atTop (1 : ℝ)] with t ht hge1
      have hℓpos : 0 < (seq.ℓ t : ℝ) := lt_trans zero_lt_one ht
      have hlogℓ_pos : 0 < Real.log (seq.ℓ t : ℝ) := Real.log_pos ht
      have hrpow_pos : 0 < (seq.ℓ t : ℝ) ^ seq.ν := Real.rpow_pos_of_pos hℓpos _
      have hk_pos : 0 < (seq.kNat t : ℝ) := by
        have := seq.hkNat_ge_two t
        positivity
      have hk_lt : (seq.kNat t : ℝ) ≤ 2 * (seq.ℓ t : ℝ) ^ seq.ν := by
        rw [seq.hkNat_eq t]
        have hlt := Nat.ceil_lt_add_one (le_of_lt hrpow_pos)
        dsimp only [Function.comp_apply] at hge1
        linarith
      have hlog_le : Real.log (seq.kNat t : ℝ) ≤ Real.log 2 + seq.ν * Real.log (seq.ℓ t : ℝ) := by
        calc Real.log (seq.kNat t : ℝ)
            ≤ Real.log (2 * (seq.ℓ t : ℝ) ^ seq.ν) := Real.log_le_log hk_pos hk_lt
          _ = Real.log 2 + Real.log ((seq.ℓ t : ℝ) ^ seq.ν) :=
              Real.log_mul (by norm_num) (ne_of_gt hrpow_pos)
          _ = Real.log 2 + seq.ν * Real.log (seq.ℓ t : ℝ) := by rw [Real.log_rpow hℓpos]
      rw [div_le_iff₀ hlogℓ_pos, add_mul, div_mul_cancel₀ _ (ne_of_gt hlogℓ_pos)]
      linarith
  have hrec := hinv_lim.inv₀ (ne_of_gt seq.hν)
  rw [one_div]
  refine hrec.congr' ?_
  filter_upwards with t
  rw [inv_div]

/-- Enlarged right endpoint limit: `(b_t log 2 + log ℓ_t) / log k_t → B_+ + 1 / ν`. -/
lemma twoPrime_enlarged_endpoint_tendsto {Y : AffineCohomologySetup} (seq : TwoPrimeSequence Y) :
    Filter.Tendsto
      (fun t => ((seq.b t : ℝ) * Real.log 2 + Real.log (seq.ℓ t : ℝ)) / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds (seq.B_plus + 1 / seq.ν)) := by
  have hsum := seq.b_tendsto.add (twoPrime_log_ell_div_log_kNat_tendsto seq)
  refine hsum.congr (fun t => ?_)
  ring

/-- Normalized log-cardinality limit: `log N_t / log k_t → B_- + B_+ + 1 / ν`. -/
lemma twoPrime_log_N_div_log_kNat_tendsto {Y : AffineCohomologySetup} (seq : TwoPrimeSequence Y) :
    Filter.Tendsto
      (fun t => Real.log ((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℝ) / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds (seq.B_minus + seq.B_plus + 1 / seq.ν)) := by
  have hsum := (seq.a_tendsto.add seq.b_tendsto).add (twoPrime_log_ell_div_log_kNat_tendsto seq)
  refine hsum.congr' ?_
  filter_upwards [seq.ℓ_tendsto.eventually_gt_atTop (0 : ℝ)] with t hℓpos
  have hpow_ne : ((2 : ℝ) ^ (seq.a t + seq.b t)) ≠ 0 := by positivity
  have hℓne : (seq.ℓ t : ℝ) ≠ 0 := ne_of_gt hℓpos
  have hcast : ((2 ^ (seq.a t + seq.b t) * seq.ℓ t : ℕ) : ℝ) =
      (2 : ℝ) ^ (seq.a t + seq.b t) * (seq.ℓ t : ℝ) := by push_cast; rfl
  rw [hcast, Real.log_mul hpow_ne hℓne, Real.log_pow]
  push_cast
  ring

/-- Helper: `(1 + log x) * x^(-η) → 0` as `x → ∞` for any `η > 0`. -/
lemma tendsto_one_add_log_mul_rpow_neg {η : ℝ} (hη : 0 < η) :
    Filter.Tendsto (fun x : ℝ => (1 + Real.log x) * x ^ (-η)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-η)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hη
  have h2 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ η) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero
  have hsum : Filter.Tendsto (fun x : ℝ => x ^ (-η) + Real.log x / x ^ η) Filter.atTop (nhds 0) := by
    simpa using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_neg (le_of_lt hx)]
  ring

/-- Reduction of an integral linear automorphism `T : ℤ^{d'} ≃ₗ ℤ^{d'}` commutes with `Int.cast`
into `ZMod N`. -/
lemma monodromyMod_intCast {d' : ℕ} (T : (Fin d' → ℤ) ≃ₗ[ℤ] (Fin d' → ℤ)) (N : ℕ)
    (u : Fin d' → ℤ) :
    monodromyMod T N (fun i => (u i : ZMod N)) = fun i => (T u i : ZMod N) := by
  have hu : u = ∑ j : Fin d', u j • Pi.single j (1 : ℤ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hTu : T u = ∑ j : Fin d', u j • T (Pi.single j (1 : ℤ)) := by
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul T (u j) _
  ext i
  change ∑ j : Fin d', (T (Pi.single j 1) i : ZMod N) * (u j : ZMod N) = (T u i : ZMod N)
  rw [hTu, Finset.sum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  ring

/-- Any subgroup lifted from `Y` via `liftSubgroupToSeed` is automatically an admissible
monodromy-invariant chain subgroup on the pure seed (`IsAdmissibleSeedSubgroup`). -/
lemma liftSubgroupToSeed_admissible {Y : AffineCohomologySetup} (seed : PureSeedModel Y) (N : ℕ)
    (S : Submodule (ZMod N) ((Fin Y.n → ZMod N) × (Fin Y.n → ZMod N))) :
    IsAdmissibleSeedSubgroup seed.T0_Z seed.T1_Z seed.monodromy N
      (liftSubgroupToSeed seed.T1_Z seed.q_seed N S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨u₁, u₂, hp1, hp2, _⟩
    exact ⟨⟨u₁.1, u₁.2, fun i => congrFun hp1.symm i⟩,
           ⟨u₂.1, u₂.2, fun i => congrFun hp2.symm i⟩⟩
  · intro u₁ hu₁ u₂ hu₂
    refine ⟨⟨u₁, seed.T0_le_T1 hu₁⟩, ⟨u₂, seed.T0_le_T1 hu₂⟩, rfl, rfl, ?_⟩
    have hq1 : seed.q_seed ⟨u₁, seed.T0_le_T1 hu₁⟩ = 0 :=
      (seed.q_seed_ker_iff ⟨u₁, seed.T0_le_T1 hu₁⟩).mpr hu₁
    have hq2 : seed.q_seed ⟨u₂, seed.T0_le_T1 hu₂⟩ = 0 :=
      (seed.q_seed_ker_iff ⟨u₂, seed.T0_le_T1 hu₂⟩).mpr hu₂
    have h0 : ((fun j => (seed.q_seed ⟨u₁, seed.T0_le_T1 hu₁⟩ j : ZMod N)),
               (fun j => (seed.q_seed ⟨u₂, seed.T0_le_T1 hu₂⟩ j : ZMod N))) = 0 := by
      rw [hq1, hq2]; ext j <;> simp
    rw [h0]
    exact S.zero_mem
  · rintro p ⟨u₁, u₂, hp1, hp2, hpS⟩
    let v₁ : seed.T1_Z := ⟨seed.monodromy u₁.1, seed.monodromy_preserves_T1 u₁.1 u₁.2⟩
    let v₂ : seed.T1_Z := ⟨seed.monodromy u₂.1, seed.monodromy_preserves_T1 u₂.1 u₂.2⟩
    have hqv1 : seed.q_seed v₁ = seed.q_seed u₁ := by
      have hsub : seed.q_seed (v₁ - u₁) = 0 :=
        (seed.q_seed_ker_iff (v₁ - u₁)).mpr (seed.monodromy_trivial_quot u₁)
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub
    have hqv2 : seed.q_seed v₂ = seed.q_seed u₂ := by
      have hsub : seed.q_seed (v₂ - u₂) = 0 :=
        (seed.q_seed_ker_iff (v₂ - u₂)).mpr (seed.monodromy_trivial_quot u₂)
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub
    refine ⟨v₁, v₂, ?_, ?_, ?_⟩
    · rw [hp1]; exact monodromyMod_intCast seed.monodromy N u₁.1
    · rw [hp2]; exact monodromyMod_intCast seed.monodromy N u₂.1
    · rw [hqv1, hqv2]; exact hpS

/-! ### 2. Lemma 2.2 (`lem:affine-transport`) -/

/-- Lemma 2.2 (`lem:affine-transport`): The two simultaneous subgroup comparisons hold on
smooth affine `m`-fold cohomology `Y = H^m(B, ℚ)` with column marker of weight `w = 2m` and
row target of flag index `h ≥ 2m`, giving a joint selection of embeddings and flag states
with exact equality of both subgroup normalized sizes, column and row arrows, proved
enlarged upper endpoint limit `B_+ + 1 / ν`, and coldness under the bounded `< 1` condition. -/
theorem lemma_2_2_affine_transport_proof (Y : AffineCohomologySetup) (seed : PureSeedModel Y)
    (seq : TwoPrimeSequence Y)
    (hBminus : seed.B_threshold ≤ seq.B_minus) (hBplus : seed.B_threshold ≤ seq.B_plus) :
    AffineTransportConclusion Y seed seq := by
  have hend := twoPrime_enlarged_endpoint_tendsto seq
  have hlogN := twoPrime_log_N_div_log_kNat_tendsto seq
  have hk_top := twoPrime_kNat_tendsto seq
  -- Verify height condition: (1 + log k) / δ ≤ k^(1/2) eventually
  have hheight : ∀ᶠ t in Filter.atTop,
      (1 + Real.log (seq.kNat t : ℝ)) / seq.δ t ≤ ((seq.kNat t : ℝ)) ^ (1 / 2 : ℝ) := by
    have hsmall : Filter.Tendsto (fun t => (1 + Real.log (seq.kNat t : ℝ)) * (seq.kNat t : ℝ) ^ (-seq.ε))
        Filter.atTop (nhds 0) := (tendsto_one_add_log_mul_rpow_neg seq.hε).comp hk_top
    filter_upwards [seq.hδ_lower, hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1),
      hk_top.eventually_gt_atTop (1 : ℝ)] with t hδ hsm hk1
    have hkpos : 0 < (seq.kNat t : ℝ) := lt_trans zero_lt_one hk1
    have hlog_nn : 0 ≤ 1 + Real.log (seq.kNat t : ℝ) := by
      have := Real.log_nonneg (le_of_lt hk1); linarith
    have h1 : (1 + Real.log (seq.kNat t : ℝ)) / seq.δ t ≤
        (1 + Real.log (seq.kNat t : ℝ)) / ((seq.kNat t : ℝ)) ^ (-(1 / 2 : ℝ) + seq.ε) :=
      div_le_div_of_nonneg_left hlog_nn (Real.rpow_pos_of_pos hkpos _) hδ
    have h2 : (1 + Real.log (seq.kNat t : ℝ)) / ((seq.kNat t : ℝ)) ^ (-(1 / 2 : ℝ) + seq.ε) =
        ((1 + Real.log (seq.kNat t : ℝ)) * (seq.kNat t : ℝ) ^ (-seq.ε)) *
          ((seq.kNat t : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hkpos), mul_assoc, ← Real.rpow_add hkpos]
      congr 2; ring
    rw [h2] at h1
    have hrpow_nn : 0 ≤ ((seq.kNat t : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (le_of_lt hkpos) _
    calc (1 + Real.log (seq.kNat t : ℝ)) / seq.δ t
        ≤ ((1 + Real.log (seq.kNat t : ℝ)) * (seq.kNat t : ℝ) ^ (-seq.ε)) *
            ((seq.kNat t : ℝ)) ^ (1 / 2 : ℝ) := h1
      _ ≤ 1 * ((seq.kNat t : ℝ)) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hsm hrpow_nn
      _ = ((seq.kNat t : ℝ)) ^ (1 / 2 : ℝ) := one_mul _
  -- Verify concentration failure bound tends to 0 with β_minus = 7 / 8 ∈ (3/4, 1)
  have hconc : ∃ β_minus : ℝ, 3 / 4 < β_minus ∧ β_minus < 1 ∧
      Filter.Tendsto (fun t =>
        ((seq.kNat t : ℝ)) ^ (1 - β_minus) / seq.δ t *
          (((seq.kNat t : ℝ))⁻¹ + (1 + Real.log (seq.kNat t : ℝ)) * ((seq.kNat t : ℝ)) ^ (-β_minus)))
        Filter.atTop (nhds 0) := by
    refine ⟨7 / 8, by norm_num, by norm_num, ?_⟩
    have hterm1 : Filter.Tendsto (fun t => (seq.kNat t : ℝ) ^ (-(3 / 8 : ℝ) - seq.ε))
        Filter.atTop (nhds 0) := by
      have hpos : (0 : ℝ) < 3 / 8 + seq.ε := by linarith [seq.hε]
      have hlim := (tendsto_rpow_neg_atTop hpos).comp hk_top
      refine hlim.congr (fun t => ?_)
      dsimp only [Function.comp_apply]
      congr 1
      ring
    have hterm2 : Filter.Tendsto
        (fun t => (1 + Real.log (seq.kNat t : ℝ)) * (seq.kNat t : ℝ) ^ (-(1 / 4 : ℝ) - seq.ε))
        Filter.atTop (nhds 0) := by
      have hpos : (0 : ℝ) < 1 / 4 + seq.ε := by linarith [seq.hε]
      have hlim := (tendsto_one_add_log_mul_rpow_neg hpos).comp hk_top
      refine hlim.congr (fun t => ?_)
      dsimp only [Function.comp_apply]
      congr 2
      ring
    have hupper : Filter.Tendsto
        (fun t => (seq.kNat t : ℝ) ^ (-(3 / 8 : ℝ) - seq.ε) +
          (1 + Real.log (seq.kNat t : ℝ)) * (seq.kNat t : ℝ) ^ (-(1 / 4 : ℝ) - seq.ε))
        Filter.atTop (nhds 0) := by
      simpa using hterm1.add hterm2
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hk_top.eventually_gt_atTop (1 : ℝ)] with t hk1
      have hkpos : 0 < (seq.kNat t : ℝ) := lt_trans zero_lt_one hk1
      have hlog_nn : 0 ≤ 1 + Real.log (seq.kNat t : ℝ) := by
        have := Real.log_nonneg (le_of_lt hk1); linarith
      have h1 : 0 ≤ (seq.kNat t : ℝ) ^ (1 - (7 / 8 : ℝ)) / seq.δ t :=
        div_nonneg (Real.rpow_nonneg (le_of_lt hkpos) _) (le_of_lt (seq.hδ_pos t))
      have h2 : 0 ≤ (seq.kNat t : ℝ)⁻¹ +
          (1 + Real.log (seq.kNat t : ℝ)) * (seq.kNat t : ℝ) ^ (-(7 / 8 : ℝ)) :=
        add_nonneg (inv_nonneg.mpr (le_of_lt hkpos))
          (mul_nonneg hlog_nn (Real.rpow_nonneg (le_of_lt hkpos) _))
      exact mul_nonneg h1 h2
    · filter_upwards [seq.hδ_lower, hk_top.eventually_gt_atTop (1 : ℝ)] with t hδ hk1
      have hkpos : 0 < (seq.kNat t : ℝ) := lt_trans zero_lt_one hk1
      have hlog_nn : 0 ≤ 1 + Real.log (seq.kNat t : ℝ) := by
        have := Real.log_nonneg (le_of_lt hk1); linarith
      have hfac_nn : 0 ≤ (seq.kNat t : ℝ)⁻¹ +
          (1 + Real.log (seq.kNat t : ℝ)) * (seq.kNat t : ℝ) ^ (-(7 / 8 : ℝ)) :=
        add_nonneg (inv_nonneg.mpr (le_of_lt hkpos))
          (mul_nonneg hlog_nn (Real.rpow_nonneg (le_of_lt hkpos) _))
      have hdiv : (seq.kNat t : ℝ) ^ (1 - (7 / 8 : ℝ)) / seq.δ t ≤
          (seq.kNat t : ℝ) ^ (1 - (7 / 8 : ℝ)) / (seq.kNat t : ℝ) ^ (-(1 / 2 : ℝ) + seq.ε) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hkpos) _)
          (Real.rpow_pos_of_pos hkpos _) hδ
      have hdiv_eq : (seq.kNat t : ℝ) ^ (1 - (7 / 8 : ℝ)) /
          (seq.kNat t : ℝ) ^ (-(1 / 2 : ℝ) + seq.ε) =
          (seq.kNat t : ℝ) ^ ((5 / 8 : ℝ) - seq.ε) := by
        rw [← Real.rpow_sub hkpos]; congr 1; ring
      rw [hdiv_eq] at hdiv
      have hmul := mul_le_mul_of_nonneg_right hdiv hfac_nn
      have hrhs_eq : (seq.kNat t : ℝ) ^ ((5 / 8 : ℝ) - seq.ε) *
          ((seq.kNat t : ℝ)⁻¹ + (1 + Real.log (seq.kNat t : ℝ)) * (seq.kNat t : ℝ) ^ (-(7 / 8 : ℝ))) =
          (seq.kNat t : ℝ) ^ (-(3 / 8 : ℝ) - seq.ε) +
            (1 + Real.log (seq.kNat t : ℝ)) * (seq.kNat t : ℝ) ^ (-(1 / 4 : ℝ) - seq.ε) := by
        rw [mul_add]
        congr 1
        · rw [← Real.rpow_neg_one (seq.kNat t : ℝ), ← Real.rpow_add hkpos]
          congr 1; ring
        · rw [mul_left_comm, ← Real.rpow_add hkpos]
          congr 2; ring
      rwa [hrhs_eq] at hmul
  -- Apply pure_seed_selection on the 3 lifted pure-seed subgroup sequences (subgroups 0, 1, and ⊥)
  let tests : Fin 3 → ∀ t : ℕ, Submodule (ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))
      ((Fin seed.d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) ×
        (Fin seed.d' → ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t))) := fun j t =>
    match j with
    | ⟨0, _⟩ => liftSubgroupToSeed seed.T1_Z seed.q_seed (2 ^ (seq.a t + seq.b t) * seq.ℓ t)
        (seq.subgroups t 0)
    | ⟨1, _⟩ => liftSubgroupToSeed seed.T1_Z seed.q_seed (2 ^ (seq.a t + seq.b t) * seq.ℓ t)
        (seq.subgroups t 1)
    | ⟨2, _⟩ => liftSubgroupToSeed seed.T1_Z seed.q_seed (2 ^ (seq.a t + seq.b t) * seq.ℓ t) ⊥
  have htests_adm : ∀ (j : Fin 3) (t : ℕ),
      IsAdmissibleSeedSubgroup seed.T0_Z seed.T1_Z seed.monodromy
        (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (tests j t) := by
    intro j t
    fin_cases j <;> exact liftSubgroupToSeed_admissible seed _ _
  rcases seed.pure_seed_selection seq 3 tests htests_adm hBminus hBplus hlogN hend hheight hconc with
    ⟨emb1, emb2, st1, st2, hemb1, hemb2, C₀, hC₀, hbound⟩
  have heq_seed : ∀ j : Fin 3,
      seed.seedTransportedSize seq emb1 st1 (tests j) =
      seed.seedTransportedSize seq emb2 st2 (tests j) := by
    intro j
    exact sub_eq_zero.mp (eq_zero_of_abs_le_inv_add hC₀ (fun u ξ hu hξ => hbound u ξ hu hξ j))
  -- Moving-frame contractions for column arrows (wt i ≤ w = 2m) and row arrows (0 ≤ m ≤ wt i)
  have hcol_mov : ∀ i : Fin Y.n, ∀ k : ℝ, 1 < k → movingFrameFactor k (Y.wt i) (Y.w : ℤ) ≤ 1 := by
    intro i k hk
    unfold movingFrameFactor
    have hexp : (((Y.wt i - (Y.w : ℤ) : ℤ) : ℝ) / 2) ≤ 0 := by
      have h1 : Y.wt i ≤ (Y.w : ℤ) := by rw [Y.hw]; exact_mod_cast Y.wt_upper i
      have h2 : ((Y.wt i - (Y.w : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr h1
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hk) hexp
  have hrow_mov : ∀ i : Fin Y.n, ∀ k : ℝ, 1 < k → movingFrameFactor k 0 (Y.wt i) ≤ 1 := by
    intro i k hk
    unfold movingFrameFactor
    have hexp : (((0 - Y.wt i : ℤ) : ℝ) / 2) ≤ 0 := by
      have h1 : (0 : ℤ) ≤ Y.wt i := le_trans (Int.natCast_nonneg Y.m) (Y.wt_lower i)
      have h2 : ((0 - Y.wt i : ℤ) : ℝ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr h1
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hk) hexp
  refine ⟨⟨emb1, emb2, st1, st2, hemb1, hemb2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hend⟩
  · intro j
    fin_cases j
    · unfold PureSeedModel.transportedSize
      exact congrArg₂ (· - ·) (heq_seed 0) (heq_seed 2)
    · unfold PureSeedModel.transportedSize
      exact congrArg₂ (· - ·) (heq_seed 1) (heq_seed 2)
  · exact seed.columnArrow_of_moving seq emb1 st1 hBminus hBplus hcol_mov
  · exact seed.columnArrow_of_moving seq emb2 st2 hBminus hBplus hcol_mov
  · exact seed.columnMarkerReading_of_caps seq emb1 st1 hBminus hBplus hend
  · exact seed.columnMarkerReading_of_caps seq emb2 st2 hBminus hBplus hend
  · exact seed.rowArrow_of_moving seq emb1 st1 hBminus hBplus hrow_mov
  · exact seed.rowArrow_of_moving seq emb2 st2 hBminus hBplus hrow_mov
  · intro s hs
    exact ⟨seed.rowTargetCold_of_eventually_lt_one seq emb1 st1 s hBminus hs,
      seed.rowTargetCold_of_eventually_lt_one seq emb2 st2 s hBminus hs⟩

/-! ### 3. Lemma 2.3 (`lem:affine-kernel`) -/

/-- Doubled-wire row evaluation map `(p₁, p₂) ↦ (∑ row_i p₁_i, ∑ row_i p₂_i)`. -/
def doubledRowMap {n N : ℕ} (row : Fin n → ℤ) :
    ((Fin n → ZMod N) × (Fin n → ZMod N)) →ₗ[ZMod N] (ZMod N × ZMod N) where
  toFun p :=
    (∑ i : Fin n, (row i : ZMod N) * p.1 i, ∑ i : Fin n, (row i : ZMod N) * p.2 i)
  map_add' p q := by
    ext <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    ext <;>
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring

/-- Every element of a direct-summand basis submodule `W_Z` is recovered from `proj` and `col`. -/
lemma directSummandBasis_repr {n e : ℕ} {W_Z : Submodule ℤ (Fin n → ℤ)}
    {col : Fin e → Fin n → ℤ} {proj : (Fin n → ℤ) →ₗ[ℤ] (Fin e → ℤ)}
    (hbasis : IsDirectSummandBasis W_Z col proj) {v : Fin n → ℤ} (hv : v ∈ W_Z) :
    v = ∑ j : Fin e, proj v j • col j := by
  rw [hbasis.1] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j₀, rfl⟩
    ext i
    rw [Finset.sum_apply]
    simp [hbasis.2 j₀]
  | zero => simp
  | add x y _ _ hx hy =>
    ext i
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hx' := congrFun hx i
    have hy' := congrFun hy i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx' hy'
    linarith
  | smul a x _ hx =>
    ext i
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hx' := congrFun hx i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx'
    rw [hx', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Key `ZMod (2^(a+b) * ℓ)` cancellation: `((2^s : ℕ) : ZMod N) * ((2^(a+b-s) * ℓ : ℕ) : ZMod N) = 0`
whenever `s ≤ a + b`. -/
lemma zmod_twoPow_mul_complement_eq_zero {a b s ℓ : ℕ} (hs : s ≤ a + b) :
    ((2 ^ s : ℕ) : ZMod (2 ^ (a + b) * ℓ)) *
      ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod (2 ^ (a + b) * ℓ)) = 0 := by
  rw [← Nat.cast_mul]
  have hmul : 2 ^ s * (2 ^ (a + b - s) * ℓ) = 2 ^ (a + b) * ℓ := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hs]
  rw [hmul, ZMod.natCast_self]

/-- Every element of `embedDoubledModEll a b ℓ Δ` is `ℓ`-torsion. -/
lemma embedDoubledModEll_ell_torsion {n a b ℓ : ℕ}
    {Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)}
    {p : (Fin n → ZMod (2 ^ (a + b) * ℓ)) × (Fin n → ZMod (2 ^ (a + b) * ℓ))}
    (hp : p ∈ embedDoubledModEll a b ℓ Δ) :
    (ℓ : ℤ) • p = 0 := by
  rcases hp with ⟨u₁, u₂, _, _, hp1, hp2⟩
  have hzero : ((ℓ : ℤ) : ZMod (2 ^ (a + b) * ℓ)) *
      ((2 ^ (a + b) : ℕ) : ZMod (2 ^ (a + b) * ℓ)) = 0 := by
    rw [Int.cast_natCast, ← Nat.cast_mul, mul_comm, ZMod.natCast_self]
  ext i
  · change (ℓ : ℤ) • p.1 i = 0
    rw [hp1, zsmul_eq_mul, ← mul_assoc, hzero, zero_mul]
  · change (ℓ : ℤ) • p.2 i = 0
    rw [hp2, zsmul_eq_mul, ← mul_assoc, hzero, zero_mul]

/-- Every element of `embedDoubledModTwoPowTranslated a b s ℓ trans W_Z` is `2^s`-torsion
whenever `s ≤ a + b`. -/
lemma embedDoubledModTwoPowTranslated_torsion {n a b s ℓ : ℕ} (hs : s ≤ a + b)
    (trans : (Fin n → ZMod (2 ^ (a + b))) ≃ₗ[ZMod (2 ^ (a + b))] (Fin n → ZMod (2 ^ (a + b))))
    {W_Z : Submodule ℤ (Fin n → ℤ)}
    {p : (Fin n → ZMod (2 ^ (a + b) * ℓ)) × (Fin n → ZMod (2 ^ (a + b) * ℓ))}
    (hp : p ∈ embedDoubledModTwoPowTranslated a b s ℓ trans W_Z) :
    ((2 ^ s : ℕ) : ℤ) • p = 0 := by
  rcases hp with ⟨_, _, w₁, w₂, _, _, hp1, hp2⟩
  have hzero := zmod_twoPow_mul_complement_eq_zero (ℓ := ℓ) hs
  ext i
  · change ((2 ^ s : ℕ) : ℤ) • p.1 i = 0
    rw [hp1, zsmul_eq_mul, Int.cast_natCast, ← mul_assoc, hzero, zero_mul]
  · change ((2 ^ s : ℕ) : ℤ) • p.2 i = 0
    rw [hp2, zsmul_eq_mul, Int.cast_natCast, ← mul_assoc, hzero, zero_mul]

/-- Coprime torsion vanishing: if `(ℓ : ℤ) • x = 0`, `(m : ℤ) • x = 0`, and `Nat.Coprime ℓ m`,
then `x = 0`. -/
lemma eq_zero_of_coprime_zsmul {M : Type*} [AddCommGroup M] {ℓ m : ℕ}
    (hcop : Nat.Coprime ℓ m) {x : M} (h1 : (ℓ : ℤ) • x = 0) (h2 : (m : ℤ) • x = 0) :
    x = 0 := by
  have hbez : (1 : ℤ) = (ℓ : ℤ) * Nat.gcdA ℓ m + (m : ℤ) * Nat.gcdB ℓ m := by
    have h := Nat.gcd_eq_gcd_ab ℓ m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  calc x = (1 : ℤ) • x := (one_zsmul x).symm
    _ = ((ℓ : ℤ) * Nat.gcdA ℓ m + (m : ℤ) * Nat.gcdB ℓ m) • x := by rw [← hbez]
    _ = Nat.gcdA ℓ m • ((ℓ : ℤ) • x) + Nat.gcdB ℓ m • ((m : ℤ) • x) := by
        rw [add_zsmul, mul_comm (ℓ : ℤ), mul_zsmul, mul_comm (m : ℤ), mul_zsmul]
    _ = 0 := by rw [h1, h2, smul_zero, smul_zero, add_zero]

/-- If `row` vanishes on `Δ` mod `ℓ`, then `embedDoubledModEll a b ℓ Δ ≤ ker (doubledRowMap row)`. -/
lemma embedDoubledModEll_le_ker_doubledRowMap {n a b ℓ : ℕ}
    (row : Fin n → ℤ) (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ))
    (hΔ_row : ∀ v ∈ Δ, ∑ i : Fin n, (row i : ZMod ℓ) * v i = 0) :
    embedDoubledModEll a b ℓ Δ ≤ LinearMap.ker (doubledRowMap (N := 2 ^ (a + b) * ℓ) row) := by
  rintro p ⟨u₁, u₂, hu₁, hu₂, hp1, hp2⟩
  have hcomp : ∀ (u : Fin n → ℤ), (fun i => (u i : ZMod ℓ)) ∈ Δ →
      ∑ i : Fin n, (row i : ZMod (2 ^ (a + b) * ℓ)) *
        (((2 ^ (a + b) : ℕ) : ZMod (2 ^ (a + b) * ℓ)) * (u i : ZMod (2 ^ (a + b) * ℓ))) = 0 := by
    intro u hu
    have hmod : ((∑ i : Fin n, row i * u i : ℤ) : ZMod ℓ) = 0 := by
      rw [Int.cast_sum]
      simpa only [Int.cast_mul] using hΔ_row (fun i => (u i : ZMod ℓ)) hu
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod with ⟨q, hq⟩
    have hsum : ∑ i : Fin n, (row i : ZMod (2 ^ (a + b) * ℓ)) *
          (((2 ^ (a + b) : ℕ) : ZMod (2 ^ (a + b) * ℓ)) * (u i : ZMod (2 ^ (a + b) * ℓ))) =
        ((2 ^ (a + b) : ℕ) : ZMod (2 ^ (a + b) * ℓ)) *
          ((∑ i : Fin n, row i * u i : ℤ) : ZMod (2 ^ (a + b) * ℓ)) := by
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring
    rw [hsum, hq, Int.cast_mul, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul, ZMod.natCast_self,
      zero_mul]
  change doubledRowMap row p = 0
  ext
  · change ∑ i : Fin n, (row i : ZMod (2 ^ (a + b) * ℓ)) * p.1 i = 0
    rw [hp1]
    exact hcomp u₁ hu₁
  · change ∑ i : Fin n, (row i : ZMod (2 ^ (a + b) * ℓ)) * p.2 i = 0
    rw [hp2]
    exact hcomp u₂ hu₂

/-- Upper bound on the cardinality of `embedDoubledModTwoPowTranslated`: at most `(2^s)^(2e)`
when `s ≤ a + b` and `W_Z` has a rank-`e` direct-summand basis. -/
lemma card_embedDoubledModTwoPowTranslated_le {n e a b s ℓ : ℕ} (hs : s ≤ a + b) (hℓ : 0 < ℓ)
    (trans : (Fin n → ZMod (2 ^ (a + b))) ≃ₗ[ZMod (2 ^ (a + b))] (Fin n → ZMod (2 ^ (a + b))))
    (W_Z : Submodule ℤ (Fin n → ℤ)) (col : Fin e → Fin n → ℤ)
    (proj : (Fin n → ℤ) →ₗ[ℤ] (Fin e → ℤ))
    (hbasis : IsDirectSummandBasis W_Z col proj) :
    Nat.card (embedDoubledModTwoPowTranslated a b s ℓ trans W_Z) ≤ (2 ^ s) ^ (2 * e) := by
  let N := 2 ^ (a + b) * ℓ
  have hN_pos : 0 < N := Nat.mul_pos (pow_pos (by norm_num) _) hℓ
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have : NeZero (2 ^ s) := ⟨pow_ne_zero s (by norm_num)⟩
  have : NeZero (2 ^ (a + b)) := ⟨pow_ne_zero (a + b) (by norm_num)⟩
  let J_tr := embedDoubledModTwoPowTranslated a b s ℓ trans W_Z
  -- Helper: map c : Fin e → ZMod (2^s) to its component in (Fin n → ZMod N)
  let mkVec : (Fin e → ZMod (2 ^ s)) → (Fin n → ℤ) :=
    fun c => ∑ j : Fin e, ((c j).val : ℤ) • col j
  let mkW : (Fin e → ZMod (2 ^ s)) → (Fin n → ℤ) :=
    fun c i => ((trans (fun r => (mkVec c r : ZMod (2 ^ (a + b)))) i).val : ℤ)
  let mkComp : (Fin e → ZMod (2 ^ s)) → (Fin n → ZMod N) :=
    fun c i => ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (mkW c i : ZMod N)
  have hmkVec_mem : ∀ c : Fin e → ZMod (2 ^ s), mkVec c ∈ W_Z := by
    intro c
    rw [hbasis.1]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmk_mem : ∀ cc : (Fin e → ZMod (2 ^ s)) × (Fin e → ZMod (2 ^ s)),
      (mkComp cc.1, mkComp cc.2) ∈ J_tr := by
    rintro ⟨c₁, c₂⟩
    refine ⟨⟨mkVec c₁, hmkVec_mem c₁⟩, ⟨mkVec c₂, hmkVec_mem c₂⟩, mkW c₁, mkW c₂,
      fun i => by simp [mkW], fun i => by simp [mkW], rfl, rfl⟩
  let Φ : (Fin e → ZMod (2 ^ s)) × (Fin e → ZMod (2 ^ s)) → J_tr :=
    fun cc => ⟨(mkComp cc.1, mkComp cc.2), hmk_mem cc⟩
  -- Key agreement lemma: mkComp (proj v mod 2^s) equals the embedded wire component for any v ∈ W_Z
  have hcomp_eq : ∀ (v : W_Z) (w : Fin n → ℤ),
      (∀ i, (w i : ZMod (2 ^ (a + b))) = trans (fun r => (v.1 r : ZMod (2 ^ (a + b)))) i) →
      mkComp (fun j => (proj v.1 j : ZMod (2 ^ s))) =
        (fun i => ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (w i : ZMod N)) := by
    intro v w hw
    let c : Fin e → ZMod (2 ^ s) := fun j => (proj v.1 j : ZMod (2 ^ s))
    have hcoeff_dvd : ∀ j : Fin e, ((2 ^ s : ℕ) : ℤ) ∣ (((c j).val : ℤ) - proj v.1 j) := by
      intro j
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp [c]
    choose q hq using hcoeff_dvd
    let z : Fin n → ℤ := ∑ j : Fin e, q j • col j
    have hv_diff : mkVec c - v.1 = ((2 ^ s : ℕ) : ℤ) • z := by
      have hv_repr := directSummandBasis_repr hbasis v.2
      ext r
      simp only [mkVec, z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      conv_lhs => rw [hv_repr]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hqj := hq j
      linear_combination (col j r) * hqj
    have hcast_diff : (fun r => (mkVec c r : ZMod (2 ^ (a + b)))) -
        (fun r => (v.1 r : ZMod (2 ^ (a + b)))) =
        ((2 ^ s : ℕ) : ZMod (2 ^ (a + b))) • (fun r => (z r : ZMod (2 ^ (a + b)))) := by
      ext r
      have hr := congrFun hv_diff r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
      have hcast : ((mkVec c r - v.1 r : ℤ) : ZMod (2 ^ (a + b))) =
          ((((2 ^ s : ℕ) : ℤ) * z r : ℤ) : ZMod (2 ^ (a + b))) := congrArg Int.cast hr
      simpa [Int.cast_sub, Int.cast_mul] using hcast
    ext i
    have hw_mod : ((mkW c i - w i : ℤ) : ZMod (2 ^ (a + b))) =
        ((2 ^ s : ℕ) : ZMod (2 ^ (a + b))) *
          trans (fun r => (z r : ZMod (2 ^ (a + b)))) i := by
      rw [Int.cast_sub, hw i]
      have hmkW_cast : (mkW c i : ZMod (2 ^ (a + b))) =
          trans (fun r => (mkVec c r : ZMod (2 ^ (a + b)))) i := by simp [mkW]
      rw [hmkW_cast]
      have hsub := congrFun (congrArg (fun x => trans x) hcast_diff) i
      rw [map_sub, map_smul] at hsub
      simpa using hsub
    let redHom : ZMod (2 ^ (a + b)) →+* ZMod (2 ^ s) := ZMod.castHom (pow_dvd_pow 2 hs) (ZMod (2 ^ s))
    have hw_mod_s : ((mkW c i - w i : ℤ) : ZMod (2 ^ s)) = 0 := by
      have h1 := congrArg redHom hw_mod
      simp only [map_intCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at h1
      exact h1
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hw_mod_s with ⟨d, hd⟩
    have hdiff0 : mkComp c i - ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (w i : ZMod N) = 0 := by
      change ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (mkW c i : ZMod N) -
          ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (w i : ZMod N) = 0
      rw [← mul_sub, ← Int.cast_sub, hd, Int.cast_mul, Int.cast_natCast, ← mul_assoc,
        mul_comm ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N), zmod_twoPow_mul_complement_eq_zero hs,
        zero_mul]
    exact sub_eq_zero.mp hdiff0
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨p, v₁, v₂, w₁, w₂, hw₁, hw₂, hp1, hp2⟩
    refine ⟨(fun j => (proj v₁.1 j : ZMod (2 ^ s)), fun j => (proj v₂.1 j : ZMod (2 ^ s))), ?_⟩
    apply Subtype.ext
    ext i
    · exact congrFun (hcomp_eq v₁ w₁ hw₁) i |>.trans (congrFun hp1.symm i)
    · exact congrFun (hcomp_eq v₂ w₂ hw₂) i |>.trans (congrFun hp2.symm i)
  have hle := Nat.card_le_card_of_surjective Φ hΦ_surj
  have hdom : Nat.card ((Fin e → ZMod (2 ^ s)) × (Fin e → ZMod (2 ^ s))) = (2 ^ s) ^ (2 * e) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_add, ← two_mul]
  rwa [hdom] at hle

/-- Lower bound on the cardinality of the row-map image on `embedDoubledModTwoPowTranslated`:
at least `(2^(s - t_val))^2` whenever a basis column has valuation `m ≤ t_val < s ≤ a + b`. -/
lemma card_doubledRowMap_range_ge {n e a b s ℓ t_val m : ℕ}
    (hs : s ≤ a + b) (hℓ : 0 < ℓ) (hm : m ≤ t_val) (hts : t_val < s)
    (row : Fin n → ℤ)
    (trans : (Fin n → ZMod (2 ^ (a + b))) ≃ₗ[ZMod (2 ^ (a + b))] (Fin n → ZMod (2 ^ (a + b))))
    (W_Z : Submodule ℤ (Fin n → ℤ)) (col : Fin e → Fin n → ℤ)
    (hcol_mem : ∀ j : Fin e, col j ∈ W_Z)
    (j₀ : Fin e) (u : (ZMod (2 ^ (a + b)))ˣ)
    (hval : ∑ i : Fin n, (row i : ZMod (2 ^ (a + b))) *
        (trans (fun r => (col j₀ r : ZMod (2 ^ (a + b))))) i =
      ((2 ^ m : ℕ) : ZMod (2 ^ (a + b))) * (u : ZMod (2 ^ (a + b)))) :
    (2 ^ (s - t_val)) ^ 2 ≤
      Nat.card (LinearMap.range ((doubledRowMap (N := 2 ^ (a + b) * ℓ) row).domRestrict
        (embedDoubledModTwoPowTranslated a b s ℓ trans W_Z))) := by
  let N := 2 ^ (a + b) * ℓ
  have hN_pos : 0 < N := Nat.mul_pos (pow_pos (by norm_num) _) hℓ
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have : NeZero (2 ^ s) := ⟨pow_ne_zero s (by norm_num)⟩
  have : NeZero (2 ^ (a + b)) := ⟨pow_ne_zero (a + b) (by norm_num)⟩
  let d := s - t_val
  let J_tr := embedDoubledModTwoPowTranslated a b s ℓ trans W_Z
  let f := (doubledRowMap (N := N) row).domRestrict J_tr
  let w₀ : Fin n → ℤ := fun r => ((trans (fun r' => (col j₀ r' : ZMod (2 ^ (a + b)))) r).val : ℤ)
  let mkP : Fin (2 ^ d) × Fin (2 ^ d) → (Fin n → ZMod N) × (Fin n → ZMod N) := fun xx =>
    (fun i => ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (((xx.1.val : ℤ) * w₀ i : ℤ) : ZMod N),
     fun i => ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (((xx.2.val : ℤ) * w₀ i : ℤ) : ZMod N))
  have hmkP_mem : ∀ xx : Fin (2 ^ d) × Fin (2 ^ d), mkP xx ∈ J_tr := by
    rintro ⟨x₁, x₂⟩
    refine ⟨(x₁.val : ℤ) • ⟨col j₀, hcol_mem j₀⟩, (x₂.val : ℤ) • ⟨col j₀, hcol_mem j₀⟩,
      fun r => (x₁.val : ℤ) * w₀ r, fun r => (x₂.val : ℤ) * w₀ r, ?_, ?_, rfl, rfl⟩
    · intro i
      have hcast : (fun j => (((x₁.val : ℤ) • (⟨col j₀, hcol_mem j₀⟩ : W_Z)).1 j : ZMod (2 ^ (a + b)))) =
          (x₁.val : ZMod (2 ^ (a + b))) • (fun r => (col j₀ r : ZMod (2 ^ (a + b)))) := by
        ext r; simp
      change (((x₁.val : ℤ) * w₀ i : ℤ) : ZMod (2 ^ (a + b))) = _
      rw [hcast, map_smul]
      simp [w₀]
    · intro i
      have hcast : (fun j => (((x₂.val : ℤ) • (⟨col j₀, hcol_mem j₀⟩ : W_Z)).1 j : ZMod (2 ^ (a + b)))) =
          (x₂.val : ZMod (2 ^ (a + b))) • (fun r => (col j₀ r : ZMod (2 ^ (a + b)))) := by
        ext r; simp
      change (((x₂.val : ℤ) * w₀ i : ℤ) : ZMod (2 ^ (a + b))) = _
      rw [hcast, map_smul]
      simp [w₀]
  let Ψ : Fin (2 ^ d) × Fin (2 ^ d) → LinearMap.range f :=
    fun xx => ⟨f ⟨mkP xx, hmkP_mem xx⟩, ⟨⟨mkP xx, hmkP_mem xx⟩, rfl⟩⟩
  -- Key single-coordinate injectivity
  let S_val : ℤ := ∑ i : Fin n, row i * w₀ i
  have hS_mod_ab : (S_val : ZMod (2 ^ (a + b))) =
      ((2 ^ m : ℕ) : ZMod (2 ^ (a + b))) * (u : ZMod (2 ^ (a + b))) := by
    have h1 : (S_val : ZMod (2 ^ (a + b))) =
        ∑ i : Fin n, (row i : ZMod (2 ^ (a + b))) *
          (trans (fun r => (col j₀ r : ZMod (2 ^ (a + b))))) i := by
      simp only [S_val, Int.cast_sum, Int.cast_mul, w₀, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact h1.trans hval
  let redHom : ZMod (2 ^ (a + b)) →+* ZMod (2 ^ s) := ZMod.castHom (pow_dvd_pow 2 hs) (ZMod (2 ^ s))
  let u' : (ZMod (2 ^ s))ˣ := Units.map redHom.toMonoidHom u
  have hS_mod_s : (S_val : ZMod (2 ^ s)) = ((2 ^ m : ℕ) : ZMod (2 ^ s)) * (u' : ZMod (2 ^ s)) := by
    have h1 := congrArg redHom hS_mod_ab
    rw [map_intCast, map_mul, map_natCast] at h1
    exact h1
  have hcoord_inj : ∀ x y : Fin (2 ^ d),
      ∑ i : Fin n, (row i : ZMod N) *
          (((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (((x.val : ℤ) * w₀ i : ℤ) : ZMod N)) =
      ∑ i : Fin n, (row i : ZMod N) *
          (((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (((y.val : ℤ) * w₀ i : ℤ) : ZMod N)) →
      x = y := by
    intro x y heq
    have hsub0 : ((((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) * (((x.val : ℤ) - (y.val : ℤ)) * S_val) : ℤ) : ZMod N) = 0 := by
      have hfactor : ∀ z : ℕ,
          ∑ i : Fin n, (row i : ZMod N) *
              (((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * (((z : ℤ) * w₀ i : ℤ) : ZMod N)) =
          ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * ((z : ℤ) : ZMod N) * (S_val : ZMod N) := by
        intro z
        simp only [S_val, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfactor x.val, hfactor y.val] at heq
      have h0 : ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * ((x.val : ℤ) : ZMod N) * (S_val : ZMod N) -
          ((2 ^ (a + b - s) * ℓ : ℕ) : ZMod N) * ((y.val : ℤ) : ZMod N) * (S_val : ZMod N) = 0 :=
        sub_eq_zero.mpr heq
      simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, sub_mul, mul_sub, mul_assoc] using h0
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0 with ⟨q, hq⟩
    have hN_fac : (N : ℤ) = ((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) * ((2 ^ s : ℕ) : ℤ) := by
      dsimp only [N]
      have hnat : 2 ^ (a + b) * ℓ = (2 ^ (a + b - s) * ℓ) * 2 ^ s := by
        rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hs]
      exact_mod_cast hnat
    have hc_pos : (0 : ℤ) < ((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos (pow_pos (by norm_num) _) hℓ
    have hdvd_s : ((2 ^ s : ℕ) : ℤ) ∣ (((x.val : ℤ) - (y.val : ℤ)) * S_val) := by
      refine ⟨q, ?_⟩
      have hq' : ((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) * (((x.val : ℤ) - (y.val : ℤ)) * S_val) =
          ((2 ^ (a + b - s) * ℓ : ℕ) : ℤ) * (((2 ^ s : ℕ) : ℤ) * q) := by
        rw [hq, hN_fac]; ring
      exact mul_left_cancel₀ (ne_of_gt hc_pos) hq'
    have hmod_s0 : (((x.val : ℤ) - (y.val : ℤ)) : ZMod (2 ^ s)) * ((2 ^ m : ℕ) : ZMod (2 ^ s)) = 0 := by
      have h0 : ((((x.val : ℤ) - (y.val : ℤ)) * S_val : ℤ) : ZMod (2 ^ s)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_s
      rw [Int.cast_mul, hS_mod_s, ← mul_assoc] at h0
      have h1 := congrArg (· * (u'⁻¹ : ZMod (2 ^ s))) h0
      simpa [mul_assoc] using h1
    have hdvd_sm : ((2 ^ s : ℕ) : ℤ) ∣ (((x.val : ℤ) - (y.val : ℤ)) * ((2 ^ m : ℕ) : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa [Int.cast_mul, Int.cast_natCast] using hmod_s0
    rcases hdvd_sm with ⟨q₂, hq₂⟩
    have hm_le_s : m ≤ s := le_trans hm (le_of_lt hts)
    have h2s_fac : ((2 ^ s : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) * ((2 ^ (s - m) : ℕ) : ℤ) := by
      have hnat : 2 ^ s = 2 ^ m * 2 ^ (s - m) := by rw [← pow_add, Nat.add_sub_of_le hm_le_s]
      exact_mod_cast hnat
    have h2m_pos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast pow_pos (by norm_num : 0 < 2) m
    have hdvd_s_sub_m : ((2 ^ (s - m) : ℕ) : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ)) := by
      refine ⟨q₂, ?_⟩
      have hq₂' : ((2 ^ m : ℕ) : ℤ) * ((x.val : ℤ) - (y.val : ℤ)) =
          ((2 ^ m : ℕ) : ℤ) * (((2 ^ (s - m) : ℕ) : ℤ) * q₂) := by
        calc ((2 ^ m : ℕ) : ℤ) * ((x.val : ℤ) - (y.val : ℤ))
            = ((x.val : ℤ) - (y.val : ℤ)) * ((2 ^ m : ℕ) : ℤ) := mul_comm _ _
          _ = ((2 ^ s : ℕ) : ℤ) * q₂ := hq₂
          _ = ((2 ^ m : ℕ) : ℤ) * (((2 ^ (s - m) : ℕ) : ℤ) * q₂) := by rw [h2s_fac]; ring
      exact mul_left_cancel₀ (ne_of_gt h2m_pos) hq₂'
    have hd_le : d ≤ s - m := Nat.sub_le_sub_left hm s
    have hdvd_d : ((2 ^ d : ℕ) : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ)) :=
      dvd_trans (by exact_mod_cast pow_dvd_pow 2 hd_le) hdvd_s_sub_m
    rcases hdvd_d with ⟨q₃, hq₃⟩
    have hx_lt : (x.val : ℤ) < (2 ^ d : ℕ) := by exact_mod_cast x.isLt
    have hy_lt : (y.val : ℤ) < (2 ^ d : ℕ) := by exact_mod_cast y.isLt
    have hq₃_zero : q₃ = 0 := by
      by_contra hne
      have habs : (1 : ℤ) ≤ |q₃| := Int.one_le_abs hne
      have h2d_pos : (0 : ℤ) < (2 ^ d : ℕ) := by exact_mod_cast pow_pos (by norm_num : 0 < 2) d
      have hge : ((2 ^ d : ℕ) : ℤ) ≤ |((x.val : ℤ) - (y.val : ℤ))| := by
        rw [hq₃, abs_mul, abs_of_pos h2d_pos]
        exact le_mul_of_one_le_right (le_of_lt h2d_pos) habs
      have hlt : |((x.val : ℤ) - (y.val : ℤ))| < ((2 ^ d : ℕ) : ℤ) := by
        rw [abs_lt]; constructor <;> linarith
      linarith
    rw [hq₃_zero, mul_zero] at hq₃
    exact Fin.ext (by omega)
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ heq
    have hval_eq := congrArg Subtype.val heq
    have h1 := congrArg Prod.fst hval_eq
    have h2 := congrArg Prod.snd hval_eq
    exact Prod.ext (hcoord_inj x₁ y₁ h1) (hcoord_inj x₂ y₂ h2)
  have hle := Nat.card_le_card_of_injective Ψ hΨ_inj
  have hdom : Nat.card (Fin (2 ^ d) × Fin (2 ^ d)) = (2 ^ d) ^ 2 := by
    rw [Nat.card_prod, Nat.card_fin, sq]
  rwa [hdom] at hle

/-- Lemma 2.3 (`lem:affine-kernel`): For smooth affine `Y = H^m(B, ℚ)` and integral row `λ`
whose dyadic translates span `P ⊗ K2` over every finite extension, for all sufficiently large
primes `ℓ`, every `ρ_ℓ`-stable subspace `Δ ⊆ (ZMod ℓ)^n` killed by `λ mod ℓ` lies in the
reduction of `Λ ∩ P^⊥`. -/
theorem lemma_2_3_affine_kernel_proof (Y : AffineCohomologySetup) (h : OneRowKernelInputs Y) :
    ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
      ∀ Δ : Submodule (ZMod ℓ) (Fin Y.n → ZMod ℓ),
        (∀ γ : h.Gal, ∀ v ∈ Δ, h.rhoMod ℓ γ v ∈ Δ) →
        (∀ v ∈ Δ, ∑ i : Fin Y.n, (h.row i : ZMod ℓ) * v i = 0) →
        ∀ v ∈ Δ, ∃ u ∈ h.P_perp_Z, ∀ i : Fin Y.n, (u i : ZMod ℓ) = v i := by
  by_contra hcontra
  push Not at hcontra
  -- Choose violating primes ℓ t ≥ t and violating subspaces Δ t
  choose ℓ hℓ_prime hℓ_ge Δ hΔ_stab hΔ_row hΔ_viol using hcontra
  have hℓ_top : Filter.Tendsto (fun t => (ℓ t : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t => (Nat.cast_le.mpr (hℓ_ge t))) tendsto_natCast_atTop_atTop
  have hΔ_viol' : ∀ t, ¬ ∀ v ∈ Δ t, ∃ u : Fin Y.n → ℤ,
      (∀ γ : h.Gal2, ∑ i : Fin Y.n, (h.row i : h.K2) * (h.rho2 γ (fun j => (u j : h.K2))) i = 0) ∧
      ∀ i, (u i : ZMod (ℓ t)) = v i := by
    intro t hall
    rcases hΔ_viol t with ⟨v, hvΔ, hno⟩
    rcases hall v hvΔ with ⟨u, huP, huv⟩
    rcases hno u huP with ⟨i, hi⟩
    exact hi (huv i)
  -- Apply minimal_container_descent
  rcases h.minimal_container_descent ℓ hℓ_prime hℓ_top Δ hΔ_stab hΔ_row hΔ_viol' with
    ⟨φ, e, c, W_Z, col, proj, γ, t_val, hφ_mono, he_ge1, he_le_n, hc_pos, hbasis, hΔ_in_W,
      hcol_subpow, hrow_lb, htval_o, hval_witness⟩
  -- Choose caps B_minus, B_plus, ν, θ cleanly
  let B_minus : ℝ := max 1 h.seed.B_threshold
  let B_plus : ℝ := max ((Y.w : ℝ) / 2 + 1) h.seed.B_threshold
  have hBm_th : h.seed.B_threshold ≤ B_minus := le_max_right _ _
  have hBm_pos : 0 < B_minus := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBp_th : h.seed.B_threshold ≤ B_plus := le_max_right _ _
  have hBp_gt : (Y.w : ℝ) / 2 < B_plus :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hden_pos : 0 < B_minus + (Y.w : ℝ) / 2 := by positivity
  let ν : ℝ := (c / 4) / (B_minus + (Y.w : ℝ) / 2)
  have hν_pos : 0 < ν := by positivity
  have hν_bound : ν * (B_minus + (Y.w : ℝ) / 2) < c / 2 := by
    have heq : ν * (B_minus + (Y.w : ℝ) / 2) = c / 4 := div_mul_cancel₀ _ (ne_of_gt hden_pos)
    linarith
  have hn_pos : (0 : ℝ) < (Y.n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans he_ge1 he_le_n)
  let θ : ℝ := min (min (1 / (8 * (Y.n : ℝ) ^ 2)) (B_minus / 2)) (1 / 2)
  have hθ_pos : 0 < θ := by
    refine lt_min (lt_min ?_ ?_) (by norm_num)
    · positivity
    · linarith
  have hθ_n : θ < 1 / (4 * (Y.n : ℝ) ^ 2) := by
    have h1 : θ ≤ 1 / (8 * (Y.n : ℝ) ^ 2) := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : 1 / (8 * (Y.n : ℝ) ^ 2) < 1 / (4 * (Y.n : ℝ) ^ 2) := by
      apply div_lt_div_of_pos_left one_pos (by positivity)
      nlinarith
    linarith
  have hθ_Bm : θ < B_minus := by
    have h1 : θ ≤ B_minus / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  -- Build the wire sequence seq via build_wire_sequence
  rcases h.build_wire_sequence ℓ hℓ_prime hℓ_top Δ hΔ_stab hΔ_row hΔ_viol'
      φ e c W_Z col proj γ hφ_mono he_ge1 he_le_n hc_pos hbasis
      B_minus B_plus ν θ hBm_th hBm_pos hBp_th hBp_gt hν_pos hν_bound hθ_pos hθ_n hθ_Bm with
    ⟨seq, hℓ_eq, hν_eq, hBm_eq, hBp_eq, hS1, hS0, hP1, hP2⟩
  let s : ℕ → ℕ := fun t => Nat.floor (θ * Real.log (seq.kNat t : ℝ) / Real.log 2)
  let Δ_seq : ∀ t, Submodule (ZMod (seq.ℓ t)) (Fin Y.n → ZMod (seq.ℓ t)) :=
    fun t => (congrFun hℓ_eq t).symm ▸ Δ (φ t)
  let S₁ := fun t => embedDoubledModEll (seq.a t) (seq.b t) (seq.ℓ t) (Δ_seq t)
  let J := fun t => embedDoubledModTwoPow (seq.a t) (seq.b t) (s t) (seq.ℓ t) (W_Z t)
  -- Apply Lemma 2.2 to (Y, h.seed, seq)!
  have h22 := lemma_2_2_affine_transport_proof Y h.seed seq (hBm_eq ▸ hBm_th) (hBp_eq ▸ hBp_th)
  rcases h22.exists_joint_selection with
    ⟨emb1, emb2, st1, st2, hemb1, hemb2, heq_sizes, hcol1, _, hmark1, _, _, hrow2, hcold⟩
  -- Key limit calculations: s t * log 2 / log kNat t → θ, t_val t * log 2 / log kNat t → 0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_top : Filter.Tendsto (fun t => Real.log (seq.kNat t : ℝ)) Filter.atTop Filter.atTop :=
    twoPrime_log_kNat_tendsto seq
  have hs_lim : Filter.Tendsto (fun t => (s t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds θ) := by
    have hlow_lim : Filter.Tendsto (fun t => θ - Real.log 2 / Real.log (seq.kNat t : ℝ))
        Filter.atTop (nhds θ) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlogk_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [hlogk_top.eventually_gt_atTop (0 : ℝ)] with t hlogk_pos
      have hfl := Nat.sub_one_lt_floor (θ * Real.log (seq.kNat t : ℝ) / Real.log 2)
      have hmul : (θ * Real.log (seq.kNat t : ℝ) / Real.log 2 - 1) * Real.log 2 ≤
          (s t : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (le_of_lt hfl) (le_of_lt hlog2_pos)
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hlog2_pos), one_mul] at hmul
      rw [le_div_iff₀ hlogk_pos, sub_mul, div_mul_cancel₀ _ (ne_of_gt hlogk_pos)]
      exact hmul
    · filter_upwards [hlogk_top.eventually_gt_atTop (0 : ℝ)] with t hlogk_pos
      have harg_nn : 0 ≤ θ * Real.log (seq.kNat t : ℝ) / Real.log 2 := by positivity
      have hfl : (s t : ℝ) ≤ θ * Real.log (seq.kNat t : ℝ) / Real.log 2 := Nat.floor_le harg_nn
      have hmul : (s t : ℝ) * Real.log 2 ≤ θ * Real.log (seq.kNat t : ℝ) := by
        calc (s t : ℝ) * Real.log 2
            ≤ (θ * Real.log (seq.kNat t : ℝ) / Real.log 2) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hfl (le_of_lt hlog2_pos)
          _ = θ * Real.log (seq.kNat t : ℝ) := div_mul_cancel₀ _ (ne_of_gt hlog2_pos)
      exact (div_le_iff₀ hlogk_pos).mpr hmul
  have htval_lim : Filter.Tendsto (fun t => (t_val t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds 0) := by
    have htval_seq : Filter.Tendsto (fun t => (t_val t : ℝ) / Real.log (seq.ℓ t : ℝ))
        Filter.atTop (nhds 0) := by
      refine htval_o.congr (fun t => ?_)
      rw [congrFun hℓ_eq t]; rfl
    have hprod := (htval_seq.mul (twoPrime_log_ell_div_log_kNat_tendsto seq)).mul_const (Real.log 2)
    have hzero : (0 : ℝ) * (1 / seq.ν) * Real.log 2 = 0 := by ring
    rw [hzero] at hprod
    refine hprod.congr' ?_
    filter_upwards [seq.ℓ_tendsto.eventually_gt_atTop (1 : ℝ)] with t hℓ1
    have hlogℓ_ne : Real.log (seq.ℓ t : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hℓ1)
    field_simp [hlogℓ_ne]
  have htval_lt_s : ∀ᶠ t in Filter.atTop, t_val t < s t := by
    have hdiff := hs_lim.sub htval_lim
    rw [sub_zero] at hdiff
    filter_upwards [hdiff.eventually_const_lt hθ_pos, hlogk_top.eventually_gt_atTop (0 : ℝ)]
      with t hpos hlogk_pos
    have hmul : 0 < ((s t : ℝ) - (t_val t : ℝ)) * Real.log 2 := by
      have := (div_pos_iff_of_pos_right hlogk_pos).mp (by
        have heq : (s t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ) -
            (t_val t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ) =
            ((s t : ℝ) - (t_val t : ℝ)) * Real.log 2 / Real.log (seq.kNat t : ℝ) := by ring
        rwa [← heq])
      exact this
    have hlt_real : (t_val t : ℝ) < (s t : ℝ) := by
      have : 0 < (s t : ℝ) - (t_val t : ℝ) := (mul_pos_iff_of_pos_right hlog2_pos).mp hmul
      linarith
    exact_mod_cast hlt_real
  have hs_sub_lim : Filter.Tendsto
      (fun t => ((s t - t_val t : ℕ) : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ))
      Filter.atTop (nhds θ) := by
    have hdiff := hs_lim.sub htval_lim
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [htval_lt_s] with t hlt
    rw [Nat.cast_sub (le_of_lt hlt)]
    ring
  have hs_lt_a : ∀ᶠ t in Filter.atTop, s t < seq.a t := by
    have hdiff := seq.a_tendsto.sub hs_lim
    have hgap : 0 < seq.B_minus - θ := by rw [hBm_eq]; linarith
    filter_upwards [hdiff.eventually_const_lt hgap, hlogk_top.eventually_gt_atTop (0 : ℝ)]
      with t hpos hlogk_pos
    have hmul : 0 < ((seq.a t : ℝ) - (s t : ℝ)) * Real.log 2 := by
      have := (div_pos_iff_of_pos_right hlogk_pos).mp (by
        have heq : (seq.a t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ) -
            (s t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ) =
            ((seq.a t : ℝ) - (s t : ℝ)) * Real.log 2 / Real.log (seq.kNat t : ℝ) := by ring
        rwa [← heq])
      exact this
    have hlt_real : (s t : ℝ) < (seq.a t : ℝ) := by
      have : 0 < (seq.a t : ℝ) - (s t : ℝ) := (mul_pos_iff_of_pos_right hlog2_pos).mp hmul
      linarith
    exact_mod_cast hlt_real
  -- Helper: transport Δ_seq properties back from Δ (φ t) using hℓ_eq
  have hΔ_in_W_seq : ∀ t, ∀ v ∈ Δ_seq t,
      ∃ w ∈ W_Z t, ∀ i : Fin Y.n, (w i : ZMod (seq.ℓ t)) = v i := by
    intro t
    have heq_t : seq.ℓ t = ℓ (φ t) := congrFun hℓ_eq t
    have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
        (D : Submodule (ZMod m₂) (Fin Y.n → ZMod m₂)),
        (∀ v ∈ D, ∃ w ∈ W_Z t, ∀ i : Fin Y.n, (w i : ZMod m₂) = v i) →
        ∀ v ∈ (hm.symm ▸ D : Submodule (ZMod m₁) (Fin Y.n → ZMod m₁)),
          ∃ w ∈ W_Z t, ∀ i : Fin Y.n, (w i : ZMod m₁) = v i := by
      intro m₁ m₂ hm D hD; subst hm; exact hD
    exact hcast (seq.ℓ t) (ℓ (φ t)) heq_t (Δ (φ t)) (hΔ_in_W t)
  have hcol_subpow_seq : ∀ j : Fin e, Filter.Tendsto
      (fun t => Real.log ((max 1 (intSupNorm (col t j)) : ℕ) : ℝ) / Real.log (seq.ℓ t : ℝ))
      Filter.atTop (nhds 0) := by
    intro j
    refine (hcol_subpow j).congr (fun t => ?_)
    rw [congrFun hℓ_eq t]; rfl
  have hrow_lb_seq : ∀ᶠ t in Filter.atTop, ∀ r_W : Fin e → ℤ,
      r_W ≠ 0 →
      (∀ w ∈ W_Z t, (fun i : Fin Y.n => (w i : ZMod (seq.ℓ t))) ∈ Δ_seq t →
        ∑ j : Fin e, (r_W j : ZMod (seq.ℓ t)) * (proj t w j : ZMod (seq.ℓ t)) = 0) →
      ((seq.ℓ t : ℝ)) ^ c < (intSupNorm r_W : ℝ) := by
    filter_upwards [hrow_lb] with t ht r_W hr_W hvan
    have heq_t : seq.ℓ t = ℓ (φ t) := congrFun hℓ_eq t
    have hvan' : ∀ w ∈ W_Z t, (fun i : Fin Y.n => (w i : ZMod (ℓ (φ t)))) ∈ Δ (φ t) →
        ∑ j : Fin e, (r_W j : ZMod (ℓ (φ t))) * (proj t w j : ZMod (ℓ (φ t))) = 0 := by
      have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
          (D : Submodule (ZMod m₂) (Fin Y.n → ZMod m₂)),
          (∀ w ∈ W_Z t, (fun i : Fin Y.n => (w i : ZMod m₁)) ∈
            (hm.symm ▸ D : Submodule (ZMod m₁) (Fin Y.n → ZMod m₁)) →
            ∑ j : Fin e, (r_W j : ZMod m₁) * (proj t w j : ZMod m₁) = 0) →
          ∀ w ∈ W_Z t, (fun i : Fin Y.n => (w i : ZMod m₂)) ∈ D →
            ∑ j : Fin e, (r_W j : ZMod m₂) * (proj t w j : ZMod m₂) = 0 := by
        intro m₁ m₂ hm D hD; subst hm; exact hD
      exact hcast (seq.ℓ t) (ℓ (φ t)) heq_t (Δ (φ t)) hvan
    simpa [heq_t] using ht r_W hr_W hvan'
  have hΔ_row_seq : ∀ t, ∀ v ∈ Δ_seq t, ∑ i : Fin Y.n, (h.row i : ZMod (seq.ℓ t)) * v i = 0 := by
    intro t
    have heq_t : seq.ℓ t = ℓ (φ t) := congrFun hℓ_eq t
    have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (D : Submodule (ZMod m₂) (Fin Y.n → ZMod m₂)),
        (∀ w ∈ D, ∑ i : Fin Y.n, (h.row i : ZMod m₂) * w i = 0) →
        ∀ w ∈ (hm.symm ▸ D : Submodule (ZMod m₁) (Fin Y.n → ZMod m₁)),
          ∑ i : Fin Y.n, (h.row i : ZMod m₁) * w i = 0 := by
      intro m₁ m₂ hm D hD; subst hm; exact hD
    exact hcast (seq.ℓ t) (ℓ (φ t)) heq_t (Δ (φ t)) (hΔ_row (φ t))
  -- Step 1 (Reference packet 1): apply General Law B (`reference_hot_quotient_of_box_separation`)
  have hLHS : h.seed.seedTransportedSize seq emb1 st1
        (fun t => liftSubgroupToSeed h.seed.T1_Z h.seed.q_seed
          (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (S₁ t ⊔ J t)) -
      h.seed.seedTransportedSize seq emb1 st1
        (fun t => liftSubgroupToSeed h.seed.T1_Z h.seed.q_seed
          (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (S₁ t)) =
      2 * (e : ℝ) * θ :=
    h.seed.reference_hot_quotient_of_box_separation seq e c θ Δ_seq W_Z col proj s
      he_ge1 he_le_n hc_pos hθ_pos (hν_eq ▸ hBm_eq ▸ hν_bound) (hBp_eq ▸ hBp_gt)
      hbasis hΔ_in_W_seq hcol_subpow_seq hs_lim hs_lt_a hrow_lb_seq emb1 st1
      (fun t => (hP1 t (emb1 t) (hemb1 t)).1)
      (fun t => (hP1 t (emb1 t) (hemb1 t)).2)
      hcol1 hmark1
  -- Step 2 (Translated packet 2): construct explicit row-kernel submodule K_row (S₁ ≤ K_row ≤ S₁ ⊔ J)
  let Φ₂ := fun t => wireProdEquiv (h.seed.packetAction seq t (emb2 t))
  let J_tr := fun t => embedDoubledModTwoPowTranslated (seq.a t) (seq.b t) (s t) (seq.ℓ t)
    (h.rho2Mod (seq.a t + seq.b t) (γ t)) (W_Z t)
  let K'_row := fun t =>
    (S₁ t ⊔ J_tr t) ⊓ LinearMap.ker (doubledRowMap (N := 2 ^ (seq.a t + seq.b t) * seq.ℓ t) h.row)
  let K_row := fun t => (K'_row t).comap (Φ₂ t).toLinearMap
  have hS1_fixed : ∀ t, (S₁ t).map (Φ₂ t).toLinearMap = S₁ t :=
    fun t => (hP2 t (emb2 t) (hemb2 t)).1
  have hJ_tr_eq : ∀ t, (J t).map (Φ₂ t).toLinearMap = J_tr t :=
    fun t => (hP2 t (emb2 t) (hemb2 t)).2
  have hB'_eq : ∀ t, (S₁ t ⊔ J t).map (Φ₂ t).toLinearMap = S₁ t ⊔ J_tr t := by
    intro t; rw [Submodule.map_sup, hS1_fixed t, hJ_tr_eq t]
  have hK'_eq : ∀ t, (K_row t).map (Φ₂ t).toLinearMap = K'_row t := by
    intro t
    exact Submodule.map_comap_eq_self (by
      rw [LinearEquiv.range]; exact le_top)
  have hS1_le_ker : ∀ t, S₁ t ≤
      LinearMap.ker (doubledRowMap (N := 2 ^ (seq.a t + seq.b t) * seq.ℓ t) h.row) :=
    fun t => embedDoubledModEll_le_ker_doubledRowMap h.row (Δ_seq t) (hΔ_row_seq t)
  have hS1_le_K : ∀ t, S₁ t ≤ K_row t := by
    intro t p hp
    have hp' : Φ₂ t p ∈ S₁ t := by
      rw [← hS1_fixed t]; exact ⟨p, hp, rfl⟩
    exact ⟨Submodule.mem_sup_left hp', hS1_le_ker t hp'⟩
  have hK_le_B : ∀ t, K_row t ≤ S₁ t ⊔ J t := by
    intro t p hp
    have hp' : Φ₂ t p ∈ (S₁ t ⊔ J t).map (Φ₂ t).toLinearMap := by
      rw [hB'_eq t]; exact hp.1
    rcases hp' with ⟨q, hq, hqp⟩
    rwa [← (Φ₂ t).injective hqp]
  -- Step 2(a): Apply General Law C (`cold_row_image_vanishing`) to K_row ≤ S₁ ⊔ J
  have hcold_s : h.seed.RowTargetCold seq emb2 st2 s := by
    refine (hcold s ⟨(θ + 1) / 2, by linarith, ?_⟩).2
    exact hs_lim.eventually_le_const (by linarith)
  have hLawC : h.seed.seedTransportedSize seq emb2 st2
        (fun t => liftSubgroupToSeed h.seed.T1_Z h.seed.q_seed
          (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (S₁ t ⊔ J t)) -
      h.seed.seedTransportedSize seq emb2 st2
        (fun t => liftSubgroupToSeed h.seed.T1_Z h.seed.q_seed
          (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (K_row t)) ≤ 0 := by
    refine h.seed.cold_row_image_vanishing seq emb2 st2 K_row (fun t => S₁ t ⊔ J t) h.row s
      hK_le_B hrow2 hcold_s ?_
    filter_upwards [hs_lt_a] with t hsa
    have hs_le_ab : s t ≤ seq.a t + seq.b t := by omega
    rw [hK'_eq t, hB'_eq t]
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hp, Prod.ext h1 h2⟩
      · intro hpK
        have h0 : doubledRowMap (N := 2 ^ (seq.a t + seq.b t) * seq.ℓ t) h.row p = 0 := hpK.2
        exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
    · rcases Submodule.mem_sup.mp hp with ⟨pS, hpS, pJ, hpJ, rfl⟩
      have hS0 : doubledRowMap (N := 2 ^ (seq.a t + seq.b t) * seq.ℓ t) h.row pS = 0 :=
        hS1_le_ker t hpS
      have hJ_tor : ((2 ^ (s t) : ℕ) : ℤ) • pJ = 0 :=
        embedDoubledModTwoPowTranslated_torsion hs_le_ab _ hpJ
      have hmap_tor : ((2 ^ (s t) : ℕ) : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) •
          doubledRowMap (N := 2 ^ (seq.a t + seq.b t) * seq.ℓ t) h.row (pS + pJ) = 0 := by
        rw [map_add, hS0, zero_add, ← map_smul]
        have hsmul : ((2 ^ (s t) : ℕ) : ZMod (2 ^ (seq.a t + seq.b t) * seq.ℓ t)) • pJ = 0 := by
          rw [← Int.cast_natCast, Int.cast_smul_eq_zsmul]
          exact hJ_tor
        rw [hsmul, map_zero]
      exact ⟨congrArg Prod.fst hmap_tor, congrArg Prod.snd hmap_tor⟩
  -- Step 2(b): Apply General Law A (`hot_upper_bound_dyadic`) to S₁ ≤ K_row
  have hLawA : h.seed.seedTransportedSize seq emb2 st2
        (fun t => liftSubgroupToSeed h.seed.T1_Z h.seed.q_seed
          (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (K_row t)) -
      h.seed.seedTransportedSize seq emb2 st2
        (fun t => liftSubgroupToSeed h.seed.T1_Z h.seed.q_seed
          (2 ^ (seq.a t + seq.b t) * seq.ℓ t) (S₁ t)) ≤
      2 * (e : ℝ) * θ - 2 * θ := by
    refine h.seed.hot_upper_bound_dyadic seq emb2 st2 S₁ K_row (2 * (e : ℝ) * θ - 2 * θ)
      hS1_le_K ?_ ?_
    · -- Matching ℓ_t-torsion between S₁ and K_row (for odd prime ℓ_t and s t < a t)
      filter_upwards [hs_lt_a, seq.ℓ_tendsto.eventually_gt_atTop (2 : ℝ)] with t hsa hℓ2
      have hs_le_ab : s t ≤ seq.a t + seq.b t := by omega
      have hℓ_gt2 : 2 < seq.ℓ t := by exact_mod_cast hℓ2
      have hcop : Nat.Coprime (seq.ℓ t) (2 ^ (s t)) :=
        ((seq.ℓ_prime t).coprime_iff_not_dvd.mpr (fun hd =>
          not_le_of_gt hℓ_gt2 (Nat.le_of_dvd (by norm_num) hd))).pow_right (s t)
      intro p hp_tor
      refine ⟨fun hpS => hS1_le_K t hpS, fun hpK => ?_⟩
      have hq_tor : (seq.ℓ t : ℤ) • (Φ₂ t p) = 0 := by
        rw [← map_zsmul, hp_tor, map_zero]
      rcases Submodule.mem_sup.mp hpK.1 with ⟨qS, hqS, qJ, hqJ, hq_eq⟩
      have hqS_tor : (seq.ℓ t : ℤ) • qS = 0 := embedDoubledModEll_ell_torsion hqS
      have hqJ_ell : (seq.ℓ t : ℤ) • qJ = 0 := by
        have h1 : (seq.ℓ t : ℤ) • (qS + qJ) = 0 := by rwa [hq_eq]
        rw [smul_add, hqS_tor, zero_add] at h1
        exact h1
      have hqJ_two : ((2 ^ (s t) : ℕ) : ℤ) • qJ = 0 :=
        embedDoubledModTwoPowTranslated_torsion hs_le_ab _ hqJ
      have hqJ_zero : qJ = 0 := eq_zero_of_coprime_zsmul hcop hqJ_ell hqJ_two
      have hp_in_S1' : Φ₂ t p ∈ (S₁ t).map (Φ₂ t).toLinearMap := by
        have hq_eq' : qS + qJ = Φ₂ t p := hq_eq
        rw [hS1_fixed t, ← hq_eq', hqJ_zero, add_zero]
        exact hqS
      rcases hp_in_S1' with ⟨p', hp'S, hpp'⟩
      rwa [← (Φ₂ t).injective hpp']
    · -- Cardinality ratio log(|K_row t| / |S₁ t|) / log k_t ≤ 2eθ - 2θ + ε eventually
      intro ε hε
      have hbound_lim : Filter.Tendsto
          (fun t => (2 * (e : ℝ)) * ((s t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ)) -
            2 * (((s t - t_val t : ℕ) : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ)))
          Filter.atTop (nhds (2 * (e : ℝ) * θ - 2 * θ)) :=
        (hs_lim.const_mul (2 * (e : ℝ))).sub (hs_sub_lim.const_mul 2)
      filter_upwards [hbound_lim.eventually_le_const (by linarith : 2 * (e : ℝ) * θ - 2 * θ < 2 * (e : ℝ) * θ - 2 * θ + ε),
        hs_lt_a, htval_lt_s, hval_witness, seq.ℓ_tendsto.eventually_gt_atTop (2 : ℝ),
        hlogk_top.eventually_gt_atTop (0 : ℝ)] with t hlim hsa hts hval_t hℓ2 hlogk_pos
      have hs_le_ab : s t ≤ seq.a t + seq.b t := by omega
      have hℓ_gt2 : 2 < seq.ℓ t := by exact_mod_cast hℓ2
      have hℓ_pos : 0 < seq.ℓ t := (seq.ℓ_prime t).pos
      let N := 2 ^ (seq.a t + seq.b t) * seq.ℓ t
      have hN_pos : 0 < N := Nat.mul_pos (pow_pos (by norm_num) _) hℓ_pos
      have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
      have hcop : Nat.Coprime (seq.ℓ t) (2 ^ (s t)) :=
        ((seq.ℓ_prime t).coprime_iff_not_dvd.mpr (fun hd =>
          not_le_of_gt hℓ_gt2 (Nat.le_of_dvd (by norm_num) hd))).pow_right (s t)
      -- Step A: |K_row t| = |K'_row t| = |S₁ t| * |J_ker t|
      have hcard_K_eq : Nat.card (K_row t) = Nat.card (K'_row t) := by
        refine Nat.card_congr
          { toFun := fun x => ⟨Φ₂ t x.1, x.2⟩
            invFun := fun y => ⟨(Φ₂ t).symm y.1, by
              change Φ₂ t ((Φ₂ t).symm y.1) ∈ K'_row t
              simp [y.2]⟩
            left_inv := fun x => Subtype.ext ((Φ₂ t).symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext ((Φ₂ t).apply_symm_apply y.1) }
      let f_t := (doubledRowMap (N := N) h.row).domRestrict (J_tr t)
      let J_ker := LinearMap.ker f_t
      have hcard_K'_eq : Nat.card (K'_row t) = Nat.card (S₁ t) * Nat.card J_ker := by
        rw [← Nat.card_prod]
        let g : S₁ t × J_ker → K'_row t := fun ab =>
          ⟨ab.1.1 + ab.2.1.1, by
            refine ⟨Submodule.add_mem_sup ab.1.2 ab.2.1.2, ?_⟩
            change doubledRowMap (N := N) h.row (ab.1.1 + ab.2.1.1) = 0
            rw [map_add, hS1_le_ker t ab.1.2, zero_add]
            exact ab.2.2⟩
        have hg_bij : Function.Bijective g := by
          constructor
          · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
            have hsum : a₁.1 + b₁.1.1 = a₂.1 + b₂.1.1 := congrArg Subtype.val heq
            have hdiff_eq : a₁.1 - a₂.1 = b₂.1.1 - b₁.1.1 := eq_sub_of_add_eq (by
              calc a₁.1 - a₂.1 + b₁.1.1 = (a₁.1 + b₁.1.1) - a₂.1 := by abel
                _ = (a₂.1 + b₂.1.1) - a₂.1 := by rw [hsum]
                _ = b₂.1.1 := by abel)
            have hdiff_ell : (seq.ℓ t : ℤ) • (a₁.1 - a₂.1) = 0 :=
              embedDoubledModEll_ell_torsion (Submodule.sub_mem _ a₁.2 a₂.2)
            have hdiff_two : ((2 ^ (s t) : ℕ) : ℤ) • (a₁.1 - a₂.1) = 0 := by
              rw [hdiff_eq]
              exact embedDoubledModTwoPowTranslated_torsion hs_le_ab _
                (Submodule.sub_mem _ b₂.1.2 b₁.1.2)
            have hdiff0 : a₁.1 - a₂.1 = 0 := eq_zero_of_coprime_zsmul hcop hdiff_ell hdiff_two
            have ha_eq : a₁ = a₂ := Subtype.ext (sub_eq_zero.mp hdiff0)
            have hb_eq : b₁ = b₂ := by
              apply Subtype.ext; apply Subtype.ext
              exact (sub_eq_zero.mp (hdiff_eq ▸ hdiff0)).symm
            exact Prod.ext ha_eq hb_eq
          · intro q
            rcases Submodule.mem_sup.mp q.2.1 with ⟨a, ha, b, hb, hab⟩
            have hb_ker : doubledRowMap (N := N) h.row b = 0 := by
              have hq0 : doubledRowMap (N := N) h.row (a + b) = 0 := by
                rw [hab]; exact q.2.2
              rw [map_add, hS1_le_ker t ha, zero_add] at hq0
              exact hq0
            exact ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, hb_ker⟩), Subtype.ext hab⟩
        exact (Nat.card_congr (Equiv.ofBijective g hg_bij)).symm
      -- Step B: Lagrange on f_t : |J_ker| * |range f_t| = |J_tr t|
      have hLagrange : Nat.card J_ker * Nat.card (LinearMap.range f_t) = Nat.card (J_tr t) := by
        have hmul := AddSubgroup.card_mul_index (f_t.toAddMonoidHom.ker)
        have hidx : f_t.toAddMonoidHom.ker.index = Nat.card (LinearMap.range f_t) := by
          rw [AddSubgroup.index_eq_card]
          exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f_t.toAddMonoidHom).toEquiv
        rw [hidx] at hmul
        exact hmul
      -- Step C: Upper bound on |J_tr t| and lower bound on |range f_t|
      have hJ_tr_le : Nat.card (J_tr t) ≤ (2 ^ (s t)) ^ (2 * e) :=
        card_embedDoubledModTwoPowTranslated_le hs_le_ab hℓ_pos _ (W_Z t) (col t) (proj t) (hbasis t)
      rcases hval_t (seq.a t + seq.b t) (by omega) with ⟨j₀, m, u, hm_le, hval_eq⟩
      have hcol_mem : ∀ j : Fin e, col t j ∈ W_Z t := fun j => by
        rw [(hbasis t).1]; exact Submodule.subset_span ⟨j, rfl⟩
      have hrange_ge : (2 ^ (s t - t_val t)) ^ 2 ≤ Nat.card (LinearMap.range f_t) :=
        card_doubledRowMap_range_ge hs_le_ab hℓ_pos hm_le hts h.row _ (W_Z t) (col t)
          hcol_mem j₀ u hval_eq
      -- Step D: Combine bounds in ℝ and take log / log k_t
      have hcard_S1_pos : (0 : ℝ) < (Nat.card (S₁ t) : ℝ) := by
        exact_mod_cast Nat.card_pos (α := S₁ t)
      have hcard_Jker_pos : (0 : ℝ) < (Nat.card J_ker : ℝ) := by
        exact_mod_cast Nat.card_pos (α := J_ker)
      have hratio_eq : (Nat.card (K_row t) : ℝ) / (Nat.card (S₁ t) : ℝ) = (Nat.card J_ker : ℝ) := by
        rw [hcard_K_eq, hcard_K'_eq, Nat.cast_mul, mul_div_cancel_left₀ _ (ne_of_gt hcard_S1_pos)]
      have hJker_mul_le : (Nat.card J_ker : ℝ) * (((2 ^ (s t - t_val t) : ℕ) : ℝ) ^ 2) ≤
          ((2 ^ (s t) : ℕ) : ℝ) ^ (2 * e) := by
        have hnat : Nat.card J_ker * (2 ^ (s t - t_val t)) ^ 2 ≤ (2 ^ (s t)) ^ (2 * e) :=
          le_trans (Nat.mul_le_mul_left _ hrange_ge) (hLagrange.le.trans hJ_tr_le)
        exact_mod_cast hnat
      have hden_pos' : (0 : ℝ) < ((2 ^ (s t - t_val t) : ℕ) : ℝ) ^ 2 := by positivity
      have hJker_le : (Nat.card J_ker : ℝ) ≤
          ((2 ^ (s t) : ℕ) : ℝ) ^ (2 * e) / ((2 ^ (s t - t_val t) : ℕ) : ℝ) ^ 2 :=
        (le_div_iff₀ hden_pos').mpr hJker_mul_le
      have hlog_le : Real.log ((Nat.card (K_row t) : ℝ) / (Nat.card (S₁ t) : ℝ)) ≤
          (2 * (e : ℝ)) * ((s t : ℝ) * Real.log 2) -
            2 * (((s t - t_val t : ℕ) : ℝ) * Real.log 2) := by
        rw [hratio_eq]
        have h1 := Real.log_le_log hcard_Jker_pos hJker_le
        have hnum_ne : ((2 ^ (s t) : ℕ) : ℝ) ^ (2 * e) ≠ 0 := by positivity
        have hden_ne : ((2 ^ (s t - t_val t) : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
        rw [Real.log_div hnum_ne hden_ne, Real.log_pow, Real.log_pow] at h1
        have h2a : ((2 ^ (s t) : ℕ) : ℝ) = (2 : ℝ) ^ (s t) := by push_cast; rfl
        have h2b : ((2 ^ (s t - t_val t) : ℕ) : ℝ) = (2 : ℝ) ^ (s t - t_val t) := by push_cast; rfl
        rw [h2a, h2b, Real.log_pow, Real.log_pow] at h1
        push_cast at h1 ⊢
        linarith
      have hdiv_le : Real.log ((Nat.card (K_row t) : ℝ) / (Nat.card (S₁ t) : ℝ)) /
            Real.log (seq.kNat t : ℝ) ≤
          (2 * (e : ℝ)) * ((s t : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ)) -
            2 * (((s t - t_val t : ℕ) : ℝ) * Real.log 2 / Real.log (seq.kNat t : ℝ)) := by
        have h1 := div_le_div_of_nonneg_right hlog_le (le_of_lt hlogk_pos)
        convert h1 using 1
        ring
      exact le_trans hdiv_le hlim
  -- Step 3: Equate LHS and RHS via heq_sizes (canceling the lift ⊥ term!) and contradict 0 < θ!
  have heq0 := heq_sizes 0
  have heq1 := heq_sizes 1
  unfold PureSeedModel.transportedSize at heq0 heq1
  have hsub0_eq : (fun t => seq.subgroups t 0) = (fun t => S₁ t ⊔ J t) := funext hS0
  have hsub1_eq : (fun t => seq.subgroups t 1) = S₁ := funext hS1
  rw [hsub0_eq] at heq0
  rw [hsub1_eq] at heq1
  linarith

/-! ### 4. Proposition 2.1 (`prop:residual`) -/

/-- Helper: right translation preserves `evalMatrixPair` via right multiplication. -/
lemma evalMatrixPair_rightTranslatePoly {R : Type*} [CommRing R] {n : ℕ}
    (p q : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R)
    (f : MvPolynomial (MatrixTwoVar n) R) :
    evalMatrixPair p.1 p.2 (rightTranslatePoly q.1 q.2 f) =
      evalMatrixPair (p.1 * q.1) (q.2 * p.2) f := by
  let lhs : MvPolynomial (MatrixTwoVar n) R →ₐ[R] R :=
    (evalMatrixPair p.1 p.2).comp (rightTranslatePoly q.1 q.2)
  let rhs : MvPolynomial (MatrixTwoVar n) R →ₐ[R] R :=
    evalMatrixPair (p.1 * q.1) (q.2 * p.2)
  change lhs f = rhs f
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  rcases v with ⟨flag, i, j⟩
  cases flag <;> simp [lhs, rhs, evalMatrixPair, rightTranslatePoly, Matrix.mul_apply]

/-- Helper: lift a polynomial in `P_D(ZMod ℓ)` (`ℓ ≥ 1`) to `P_D(ℤ)` with `reducePolyDegLe = id`. -/
lemma exists_lift_polyDegLe {ℓ n D : ℕ} (hℓ : 1 ≤ ℓ) (f : PolyDegLe (ZMod ℓ) n D) :
    ∃ fZ : PolyDegLe ℤ n D, reducePolyDegLe ℓ n D fZ = f := by
  have : NeZero ℓ := ⟨by omega⟩
  let fZ_poly : MvPolynomial (MatrixTwoVar n) ℤ :=
    ∑ s ∈ f.1.support, MvPolynomial.monomial s ((f.1.coeff s).val : ℤ)
  have hdeg : fZ_poly.totalDegree ≤ D := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
    refine le_trans (MvPolynomial.totalDegree_monomial_le s _) ?_
    refine le_trans ?_ f.2
    exact Finset.le_sup (f := fun m : MatrixTwoVar n →₀ ℕ => m.sum (fun _ e => e)) hs
  refine ⟨⟨fZ_poly, hdeg⟩, Subtype.ext ?_⟩
  change MvPolynomial.map (Int.castRingHom (ZMod ℓ)) fZ_poly = f.1
  simp only [fZ_poly, map_sum, MvPolynomial.map_monomial, eq_intCast, Int.cast_natCast,
    ZMod.natCast_zmod_val]
  exact (MvPolynomial.as_sum f.1).symm

/-- Helper: `evalMatrixPair` commutes with ring homomorphisms applied to coefficients and matrices. -/
lemma ringHom_evalMatrixPair {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (g gInv : Matrix (Fin n) (Fin n) R) (f : MvPolynomial (MatrixTwoVar n) R) :
    φ (evalMatrixPair g gInv f) =
      evalMatrixPair (g.map φ) (gInv.map φ) (MvPolynomial.map φ f) := by
  let lhs : MvPolynomial (MatrixTwoVar n) R →+* S :=
    φ.comp (evalMatrixPair g gInv).toRingHom
  let rhs : MvPolynomial (MatrixTwoVar n) R →+* S :=
    (evalMatrixPair (g.map φ) (gInv.map φ)).toRingHom.comp (MvPolynomial.map φ)
  change lhs f = rhs f
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [lhs, rhs, evalMatrixPair]
  · rintro ⟨flag, i, j⟩
    cases flag <;> simp [lhs, rhs, evalMatrixPair]

/-- Helper: `evalMatrixPair` of an integer polynomial commutes with ring homomorphisms `R →+* S`. -/
lemma ringHom_evalMatrixPair_intCast {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (g gInv : Matrix (Fin n) (Fin n) R) (f : MvPolynomial (MatrixTwoVar n) ℤ) :
    φ (evalMatrixPair g gInv (MvPolynomial.map (Int.castRingHom R) f)) =
      evalMatrixPair (g.map φ) (gInv.map φ) (MvPolynomial.map (Int.castRingHom S) f) := by
  rw [ringHom_evalMatrixPair, MvPolynomial.map_map]
  have hcomp : φ.comp (Int.castRingHom R) = Int.castRingHom S := RingHom.ext_int _ _
  rw [hcomp]

/-- Helper: reduction mod `ℓ` of `evalIdentity n f` equals `evalMatrixPair 1 1 (reduce f)`. -/
lemma evalIdentity_intCast_mod {ℓ n D : ℕ} (f : PolyDegLe ℤ n D) :
    ((evalIdentity n f.1 : ℤ) : ZMod ℓ) =
      evalMatrixPair (1 : Matrix (Fin n) (Fin n) (ZMod ℓ))
        (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) (reducePolyDegLe ℓ n D f).1 := by
  have h1 := ringHom_evalMatrixPair (Int.castRingHom (ZMod ℓ))
    (1 : Matrix (Fin n) (Fin n) ℤ) (1 : Matrix (Fin n) (Fin n) ℤ) f.1
  have h1map : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (ZMod ℓ)) = 1 := by
    apply Matrix.ext
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  rw [h1map] at h1
  exact h1

/-- Helper: Proposition 2.1 given a valid Künneth equalization parameter `q`. -/
private theorem proposition_2_1_residual_of_q {n D : ℕ}
    (Gpts : Set (Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ))
    (redImage : ∀ ℓ : ℕ, Set (Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (h : ResidualDegreeInputs n D Gpts redImage)
    (q : ℕ)
    (hq : ∀ i : Fin h.numSummands,
      0 ≤ 2 * (4 * (q : ℤ) - h.initTwist i) - (6 * (q : ℤ) - (h.initDeg i : ℤ)) ∧
      0 ≤ (6 * (q : ℤ) - (h.initDeg i : ℤ)) - (4 * (q : ℤ) - h.initTwist i)) :
    ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
      ∀ f : PolyDegLe (ZMod ℓ) n D,
        f ∈ residualEqSubmodule ℓ n D (redImage ℓ) ↔
          ∃ fZ ∈ integralEqSubmodule n D Gpts, reducePolyDegLe ℓ n D fZ = f := by
  let Y := h.mkAffine q hq
  let rowIn := h.mkRowInputs q hq
  let A_Z := h.sublatticeA q hq
  let ψ := h.psi q hq
  let C_Z := rowIn.P_perp_Z
  let c_b := h.cokerBound q hq
  have hc_b_pos : 0 < c_b := h.cokerBound_pos q hq
  -- Step 2: Apply Lemma 2.3 and lattice_inter_mod_prime
  rcases lemma_2_3_affine_kernel_proof Y rowIn with ⟨N_ker, hN_ker⟩
  rcases lattice_inter_mod_prime_proof A_Z C_Z with ⟨T₀, hT₀_pos, hT₀_inter⟩
  let N₀ : ℕ := max N_ker (max T₀ c_b + 1)
  refine ⟨N₀, fun ℓ hℓ_prime hℓ_ge f => ?_⟩
  have hℓ_ker : N_ker ≤ ℓ := le_trans (le_max_left _ _) hℓ_ge
  have hℓ_gt_T₀ : T₀ < ℓ := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _))
    (le_trans (le_max_right _ _) hℓ_ge)
  have hℓ_gt_cb : c_b < ℓ := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _))
    (le_trans (le_max_right _ _) hℓ_ge)
  have hcop_T₀ : Nat.Coprime ℓ T₀ :=
    hℓ_prime.coprime_iff_not_dvd.mpr (fun hd => not_le_of_gt hℓ_gt_T₀ (Nat.le_of_dvd hT₀_pos hd))
  have hcop_cb : Nat.Coprime ℓ c_b :=
    hℓ_prime.coprime_iff_not_dvd.mpr (fun hd => not_le_of_gt hℓ_gt_cb (Nat.le_of_dvd hc_b_pos hd))
  have hℓ_ge1 : 1 ≤ ℓ := hℓ_prime.one_lt.le
  constructor
  · -- Forward direction: f ∈ residualEqSubmodule → ∃ fZ ∈ integralEqSubmodule, reduce fZ = f
    intro hf_res
    let Δ := pullbackResidualSubmodule ℓ A_Z ψ (redImage ℓ)
    -- Show Δ is rowIn.rhoMod ℓ-stable via psi_mod_equivariant + redImage_mul
    have hΔ_stab : ∀ γ : rowIn.Gal, ∀ w ∈ Δ, rowIn.rhoMod ℓ γ w ∈ Δ := by
      rintro γ w ⟨v, hv_w, hv_res⟩
      rcases h.psi_mod_equivariant q hq ℓ hℓ_prime γ v with ⟨v', hv'_w, hv'_poly⟩
      refine ⟨v', ?_, ?_⟩
      · intro i
        have hcast : (fun j => (v.1 j : ZMod ℓ)) = w := funext hv_w
        rw [hv'_w i, hcast]
      · intro p hp_red
        change evalMatrixPair p.1 p.2 (reducePolyDegLe ℓ n D (ψ v')).1 = 0
        rw [hv'_poly, map_smul, smul_eq_mul, evalMatrixPair_rightTranslatePoly]
        let g := h.spec_gal_to_redImage q hq ℓ hℓ_prime γ
        have hmul_mem : (p.1 * g.1, g.2 * p.2) ∈ redImage ℓ :=
          h.redImage_mul ℓ hℓ_prime p g hp_red (h.spec_gal_mem_redImage q hq ℓ hℓ_prime γ)
        have h0 : evalMatrixPair (p.1 * g.1) (g.2 * p.2)
            (reducePolyDegLe ℓ n D (ψ v)).1 = 0 := hv_res (p.1 * g.1, g.2 * p.2) hmul_mem
        rw [h0, mul_zero]
    -- Show Δ is killed by rowIn.row mod ℓ via row_extends_eval + redImage_one
    have hΔ_row : ∀ w ∈ Δ, ∑ i : Fin Y.n, (rowIn.row i : ZMod ℓ) * w i = 0 := by
      rintro w ⟨v, hv_w, hv_res⟩
      have h1 : ∑ i : Fin Y.n, (rowIn.row i : ZMod ℓ) * w i =
          ((∑ i : Fin Y.n, rowIn.row i * v.1 i : ℤ) : ZMod ℓ) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul, hv_w i]
      rw [h1, h.row_extends_eval q hq v, evalIdentity_intCast_mod (ψ v)]
      exact hv_res ((1 : Matrix (Fin n) (Fin n) (ZMod ℓ)), (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)))
        (h.redImage_one ℓ hℓ_prime)
    -- Lift f to f_int ∈ P_D(ℤ), then lift via ψ using Nat.Coprime ℓ c_b!
    rcases exists_lift_polyDegLe hℓ_ge1 f with ⟨f_int, hf_int⟩
    rcases h.psi_coker_annih q hq f_int with ⟨v₀, hv₀⟩
    have : NeZero ℓ := ⟨by omega⟩
    have hcb_unit : IsUnit (c_b : ZMod ℓ) := (ZMod.isUnit_iff_coprime c_b ℓ).mpr hcop_cb.symm
    rcases hcb_unit with ⟨u_cb, hu_cb⟩
    obtain ⟨u_int, hu_int⟩ := ZMod.intCast_surjective ((u_cb⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)
    let v : A_Z := u_int • v₀
    have hv_red : reducePolyDegLe ℓ n D (ψ v) = f := by
      have h1 : reducePolyDegLe ℓ n D (ψ v) = u_int • reducePolyDegLe ℓ n D (ψ v₀) := by
        change reducePolyDegLe ℓ n D (ψ (u_int • v₀)) = _
        rw [map_zsmul, map_zsmul]
      rw [h1, hv₀, map_zsmul, hf_int]
      have h2 : u_int • ((c_b : ℤ) • f) = (u_int * (c_b : ℤ)) • f := by
        rw [mul_zsmul]
      rw [h2, ← Int.cast_smul_eq_zsmul (ZMod ℓ)]
      have hprod1 : ((u_int * (c_b : ℤ) : ℤ) : ZMod ℓ) = 1 := by
        rw [Int.cast_mul, hu_int, Int.cast_natCast, ← hu_cb, ← Units.val_mul, inv_mul_cancel,
          Units.val_one]
      rw [hprod1, one_smul]
    -- Apply Lemma 2.3 to w = (v.1 mod ℓ) ∈ Δ
    let w : Fin Y.n → ZMod ℓ := fun i => (v.1 i : ZMod ℓ)
    have hw_mem : w ∈ Δ := ⟨v, fun _ => rfl, hv_red.symm ▸ hf_res⟩
    rcases hN_ker ℓ hℓ_prime hℓ_ker Δ hΔ_stab hΔ_row w hw_mem with ⟨u, huC, huv⟩
    -- Apply lattice_inter_mod_prime to get z ∈ A_Z ⊓ C_Z with z ≡ v.1 (mod ℓ)
    rcases hT₀_inter ℓ hcop_T₀ v.1 v.2 u huC (fun i => (huv i).symm) with ⟨z, ⟨hzA, hzC⟩, hzv⟩
    let fZ : PolyDegLe ℤ n D := ψ ⟨z, hzA⟩
    refine ⟨fZ, ?_, ?_⟩
    · -- fZ ∈ integralEqSubmodule n D Gpts via dyadic_row_eval + dyadic_orbit_zariski_dense
      apply h.dyadic_orbit_zariski_dense q hq fZ
      intro γ
      have h0 : ∑ i : Fin Y.n, (rowIn.row i : rowIn.K2) *
          (rowIn.rho2 γ (fun j => (z j : rowIn.K2))) i = 0 := hzC γ
      rw [h.dyadic_row_eval q hq γ ⟨z, hzA⟩] at h0
      exact (mul_eq_zero.mp h0).resolve_left (h.dyadic_cyclotomic_ne_zero q hq γ)
    · -- reducePolyDegLe ℓ n D fZ = f using saturation of A_Z!
      have hdvd : ∀ i : Fin Y.n, (ℓ : ℤ) ∣ (z i - v.1 i) := by
        intro i
        have h0 : ((z i - v.1 i : ℤ) : ZMod ℓ) = 0 := by
          rw [Int.cast_sub, ← hzv i, sub_self]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      choose t ht using hdvd
      have hzv_eq : z - v.1 = ℓ • t := funext fun i => by
        simp [Pi.sub_apply, Pi.smul_apply, ht i]
      have htA : t ∈ A_Z :=
        h.sublatticeA_saturated q hq ℓ hℓ_prime.pos t (hzv_eq ▸ A_Z.sub_mem hzA v.2)
      have hsub_eq : (⟨z, hzA⟩ : A_Z) - v = ℓ • (⟨t, htA⟩ : A_Z) := Subtype.ext hzv_eq
      have hdiff_red : reducePolyDegLe ℓ n D fZ - reducePolyDegLe ℓ n D (ψ v) = 0 := by
        rw [← map_sub, ← map_sub, hsub_eq, map_nsmul, map_nsmul]
        apply Subtype.ext
        change ℓ • (reducePolyDegLe ℓ n D (ψ ⟨t, htA⟩)).1 = 0
        rw [nsmul_eq_mul]
        have hℓ0 : (ℓ : MvPolynomial (MatrixTwoVar n) (ZMod ℓ)) = 0 := by
          rw [← map_natCast (MvPolynomial.C (σ := MatrixTwoVar n)) ℓ, ZMod.natCast_self, map_zero]
        rw [hℓ0, zero_mul]
      rw [sub_eq_zero.mp hdiff_red, hv_red]
  · -- Converse direction: fZ ∈ integralEqSubmodule → reducePolyDegLe ℓ n D fZ ∈ residualEqSubmodule
    rintro ⟨fZ, hfZ_mem, rfl⟩ q_pt hq_red
    rcases h.redImage_local_lift ℓ hℓ_prime q_pt hq_red with ⟨gR, gInvR, hloc, hres1, hres2⟩
    let valR : h.R_loc ℓ :=
      evalMatrixPair gR gInvR (MvPolynomial.map (Int.castRingHom (h.R_loc ℓ)) fZ.1)
    have hfrac_zero : h.toFrac ℓ valR = 0 :=
      (ringHom_evalMatrixPair_intCast (h.toFrac ℓ) gR gInvR fZ.1).trans
        (h.integralEq_vanish_loc ℓ hℓ_prime fZ hfZ_mem
          (gR.map (h.toFrac ℓ), gInvR.map (h.toFrac ℓ)) hloc)
    have hvalR_zero : valR = 0 := h.toFrac_injective ℓ (by rw [hfrac_zero, map_zero])
    have hres_eq : h.toRes ℓ valR =
        evalMatrixPair q_pt.1 q_pt.2 (reducePolyDegLe ℓ n D fZ).1 := by
      have h1 := ringHom_evalMatrixPair_intCast (h.toRes ℓ) gR gInvR fZ.1
      rw [hres1, hres2] at h1
      exact h1
    change evalMatrixPair q_pt.1 q_pt.2 (reducePolyDegLe ℓ n D fZ).1 = 0
    rw [← hres_eq, hvalR_zero, map_zero]

/-- Proposition 2.1 (`prop:residual`): Over a fixed `F / K` as in Proposition 1.2 (independent of `D`),
for each fixed degree `D` and all sufficiently large primes `ℓ`, the equations in `P_D(𝔽_ℓ)` of the
reduced image over `F` are precisely the reductions of integral equations in `I_D(G)`. -/
theorem proposition_2_1_residual_proof {n D : ℕ}
    (Gpts : Set (Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ))
    (redImage : ∀ ℓ : ℕ, Set (Matrix (Fin n) (Fin n) (ZMod ℓ) × Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (h : ResidualDegreeInputs n D Gpts redImage) :
    ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
      ∀ f : PolyDegLe (ZMod ℓ) n D,
        f ∈ residualEqSubmodule ℓ n D (redImage ℓ) ↔
          ∃ fZ ∈ integralEqSubmodule n D Gpts, reducePolyDegLe ℓ n D fZ = f := by
  rcases kunneth_residual_equalization_proof h.initDeg h.initTwist with ⟨q, hq_all⟩
  exact proposition_2_1_residual_of_q Gpts redImage h q (fun i => ⟨(hq_all i).1, (hq_all i).2.1⟩)

end MixedMumfordTate
