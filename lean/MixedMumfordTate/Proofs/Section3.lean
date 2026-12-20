-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import MixedMumfordTate.Defs.AdelicTopology
public import MixedMumfordTate.Defs.MixedMotive
public import MixedMumfordTate.Defs.WeightAlgebra
public import MixedMumfordTate.Proofs.AdelicTopologyProofs
public import MixedMumfordTate.Proofs.WeightAlgebraProofs

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section

namespace MixedMumfordTate

/-! ### 1. Lemma 3.1 (`lem:graded`): Uniform positive bound on local graded indices -/

/-- Lemma 3.1 (`lem:graded`): Over any `F` as in Proposition 1.2, the local graded indices
`[R(ℤ_p) : π(Γ_p)]` are positive and uniformly bounded across all primes `p`.
At good primes `p ∉ badPrimes`, derives `[R(ℤ_p) : f_loc(P(ℤ_p))] ≤ compOrder` from the
torsor map + Lang's theorem (`torsor_lang_equiv`) + smooth fiber lifting (`smooth_lift`),
combines with `[P(ℤ_p) : Γ^P_p] ≤ C_P`, and takes the finite maximum over `badPrimes`. -/
theorem lemma_3_1_graded_proof (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (hG : GradedImageCitedInputs M F hF) :
    ∃ B : ℕ, ∀ p : Nat.Primes, HasPositiveBoundedIndex (M.πΓ_loc_in_RZ F hF p) B := by
  let B : ℕ := max (hG.compOrder * hG.C_P)
    (hG.badPrimes.sup (fun p : Nat.Primes => (M.πΓ_loc_in_RZ F hF p).index))
  refine ⟨B, fun p => ?_⟩
  by_cases hp : p ∈ hG.badPrimes
  · refine ⟨hG.bad_prime_finite p hp, ?_⟩
    exact le_trans
      (Finset.le_sup (f := fun q : Nat.Primes => (M.πΓ_loc_in_RZ F hF q).index) hp)
      (le_max_right _ _)
  · -- Good prime: p ∉ hG.badPrimes
    -- Step 1: Bound [R_F p : im_f_bar p] ≤ compOrder via torsorClass + torsor_lang_equiv
    let imBar : Subgroup (hG.R_F p hp) := hG.im_f_bar p hp
    let torsorQuot : (hG.R_F p hp ⧸ imBar) → Fin hG.compOrder :=
      fun q => hG.torsorClass p hp q.out
    have htorsor_inj : Function.Injective torsorQuot := by
      intro q₁ q₂ hq
      have hmem : q₁.out⁻¹ * q₂.out ∈ imBar := hG.torsor_lang_equiv p hp q₁.out q₂.out hq
      have hq_eq : (q₁.out : hG.R_F p hp ⧸ imBar) = (q₂.out : hG.R_F p hp ⧸ imBar) :=
        QuotientGroup.eq.mpr hmem
      simpa using hq_eq
    have hfin_RF : Finite (hG.R_F p hp ⧸ imBar) := Finite.of_injective torsorQuot htorsor_inj
    have hcard_RF : imBar.index ≤ hG.compOrder := by
      calc imBar.index = Nat.card (hG.R_F p hp ⧸ imBar) := rfl
        _ ≤ Nat.card (Fin hG.compOrder) := Nat.card_le_card_of_injective torsorQuot htorsor_inj
        _ = hG.compOrder := Nat.card_fin hG.compOrder
    -- Step 2: Pull back imBar along redR and use smooth_lift: imBar.comap redR ≤ f_loc.range
    set H_comap : Subgroup (M.R_Z p) := imBar.comap (hG.redR p hp)
    have hcomap_le_range : H_comap ≤ (hG.f_loc p hp).range := fun r hr => hG.smooth_lift p hp r hr
    let ψ : (M.R_Z p ⧸ H_comap) → (hG.R_F p hp ⧸ imBar) :=
      Quotient.lift (fun r : M.R_Z p => (hG.redR p hp r : hG.R_F p hp ⧸ imBar)) (by
        intro x y hxy
        have hxy' : x⁻¹ * y ∈ H_comap := (QuotientGroup.leftRel_apply).mp hxy
        apply Quotient.sound
        apply (QuotientGroup.leftRel_apply).mpr
        rw [← map_inv, ← map_mul]
        exact hxy')
    have hψ_inj : Function.Injective ψ := by
      intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun x y h => ?_) hq
      change (hG.redR p hp x : hG.R_F p hp ⧸ imBar) = (hG.redR p hp y : hG.R_F p hp ⧸ imBar) at h
      rw [QuotientGroup.eq] at h
      apply Quotient.sound
      apply (QuotientGroup.leftRel_apply).mpr
      rw [Subgroup.mem_comap, map_mul, map_inv]
      exact h
    have hfin_comap : Finite (M.R_Z p ⧸ H_comap) := Finite.of_injective ψ hψ_inj
    have hidx_comap_le : H_comap.index ≤ hG.compOrder := by
      have h1 : H_comap.index ≤ imBar.index := by
        simpa [Subgroup.index] using Nat.card_le_card_of_injective ψ hψ_inj
      exact le_trans h1 hcard_RF
    -- Since H_comap ≤ f_loc.range, f_loc.range has positive index ≤ compOrder
    let q_range : (M.R_Z p ⧸ H_comap) → (M.R_Z p ⧸ (hG.f_loc p hp).range) :=
      Quotient.lift (fun r : M.R_Z p => (r : M.R_Z p ⧸ (hG.f_loc p hp).range)) (by
        intro x y hxy
        apply Quotient.sound
        exact (QuotientGroup.leftRel_apply).mpr (hcomap_le_range ((QuotientGroup.leftRel_apply).mp hxy)))
    have hq_range_surj : Function.Surjective q_range := fun q =>
      Quotient.inductionOn q (fun r => ⟨(r : M.R_Z p ⧸ H_comap), rfl⟩)
    have hfin_range : Finite (M.R_Z p ⧸ (hG.f_loc p hp).range) :=
      Finite.of_surjective q_range hq_range_surj
    have hrange_pos : 0 < (hG.f_loc p hp).range.index :=
      Nat.pos_of_ne_zero (Subgroup.index_ne_zero_iff_finite.mpr hfin_range)
    have hrange_le : (hG.f_loc p hp).range.index ≤ hG.compOrder := by
      have hle : (hG.f_loc p hp).range.index ≤ H_comap.index := by
        simpa [Subgroup.index] using Nat.card_le_card_of_surjective q_range hq_range_surj
      exact le_trans hle hidx_comap_le
    -- Step 3: Bound [(f_loc p hp).range : (Γ_P p hp).map (f_loc p hp)] ≤ [P_Z : Γ_P] ≤ C_P
    set Γ_img : Subgroup (M.R_Z p) := (hG.Γ_P p hp).map (hG.f_loc p hp)
    have himg_le_range : Γ_img ≤ (hG.f_loc p hp).range := by
      rintro _ ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    have hΓP_bound := hG.proj_index_bound p hp
    have hfin_P : Finite (hG.P_Z p hp ⧸ hG.Γ_P p hp) :=
      Subgroup.index_ne_zero_iff_finite.mp (Nat.ne_of_gt hΓP_bound.1)
    set Γ_sub : Subgroup (hG.f_loc p hp).range := Γ_img.subgroupOf (hG.f_loc p hp).range
    let φ : (hG.P_Z p hp ⧸ hG.Γ_P p hp) → ((hG.f_loc p hp).range ⧸ Γ_sub) :=
      Quotient.lift (fun x : hG.P_Z p hp =>
        ((⟨hG.f_loc p hp x, ⟨x, rfl⟩⟩ : (hG.f_loc p hp).range) :
          (hG.f_loc p hp).range ⧸ Γ_sub)) (by
        intro a b hab
        have hab' : a⁻¹ * b ∈ hG.Γ_P p hp := (QuotientGroup.leftRel_apply).mp hab
        apply Quotient.sound
        apply (QuotientGroup.leftRel_apply).mpr
        change ((⟨hG.f_loc p hp a, _⟩ : (hG.f_loc p hp).range)⁻¹ *
          ⟨hG.f_loc p hp b, _⟩ : (hG.f_loc p hp).range).1 ∈ Γ_img
        refine ⟨a⁻¹ * b, hab', ?_⟩
        simp [map_mul, map_inv])
    have hφ_surj : Function.Surjective φ := by
      intro q
      refine Quotient.inductionOn q (fun r => ?_)
      rcases r.2 with ⟨x, hx⟩
      refine ⟨(x : hG.P_Z p hp ⧸ hG.Γ_P p hp), ?_⟩
      exact congrArg (fun u : (hG.f_loc p hp).range => (u : (hG.f_loc p hp).range ⧸ Γ_sub))
        (Subtype.ext hx)
    have hfin_rel : Finite ((hG.f_loc p hp).range ⧸ Γ_sub) := Finite.of_surjective φ hφ_surj
    have hrel_pos : 0 < Γ_img.relIndex (hG.f_loc p hp).range := by
      change 0 < Γ_sub.index
      exact Nat.pos_of_ne_zero (Subgroup.index_ne_zero_iff_finite.mpr hfin_rel)
    have hrel_le : Γ_img.relIndex (hG.f_loc p hp).range ≤ hG.C_P := by
      change Γ_sub.index ≤ hG.C_P
      have h1 : Γ_sub.index ≤ (hG.Γ_P p hp).index := by
        simpa [Subgroup.index] using Nat.card_le_card_of_surjective φ hφ_surj
      exact le_trans h1 hΓP_bound.2
    have hmul : Γ_img.relIndex (hG.f_loc p hp).range * (hG.f_loc p hp).range.index = Γ_img.index :=
      Subgroup.relIndex_mul_index himg_le_range
    have himg_pos : 0 < Γ_img.index := by
      rw [← hmul]
      exact Nat.mul_pos hrel_pos hrange_pos
    have himg_le : Γ_img.index ≤ hG.compOrder * hG.C_P := by
      rw [← hmul, mul_comm]
      exact Nat.mul_le_mul hrange_le hrel_le
    -- Step 4: Since Γ_img ≤ πΓ_loc_in_RZ F hF p, pass index bound up!
    have himg_le_πΓ : Γ_img ≤ M.πΓ_loc_in_RZ F hF p := hG.f_maps_into_πΓ p hp
    have hfin_img : Finite (M.R_Z p ⧸ Γ_img) :=
      Subgroup.index_ne_zero_iff_finite.mp (Nat.ne_of_gt himg_pos)
    let q_πΓ : (M.R_Z p ⧸ Γ_img) → (M.R_Z p ⧸ M.πΓ_loc_in_RZ F hF p) :=
      Quotient.lift (fun r : M.R_Z p => (r : M.R_Z p ⧸ M.πΓ_loc_in_RZ F hF p)) (by
        intro x y hxy
        apply Quotient.sound
        exact (QuotientGroup.leftRel_apply).mpr (himg_le_πΓ ((QuotientGroup.leftRel_apply).mp hxy)))
    have hq_πΓ_surj : Function.Surjective q_πΓ := fun q =>
      Quotient.inductionOn q (fun r => ⟨(r : M.R_Z p ⧸ Γ_img), rfl⟩)
    have hfin_πΓ : Finite (M.R_Z p ⧸ M.πΓ_loc_in_RZ F hF p) :=
      Finite.of_surjective q_πΓ hq_πΓ_surj
    refine ⟨Nat.pos_of_ne_zero (Subgroup.index_ne_zero_iff_finite.mpr hfin_πΓ), ?_⟩
    have hle1 : (M.πΓ_loc_in_RZ F hF p).index ≤ Γ_img.index := by
      simpa [Subgroup.index] using Nat.card_le_card_of_surjective q_πΓ hq_πΓ_surj
    exact le_trans hle1 (le_trans himg_le (le_max_left _ _))

/-! ### 2. Lemma 3.2 (`lem:logs`): Spanning of `u_{ℚ_p}` and `u_Z ⊗ 𝔽_p` by actual-kernel logs -/

/-- Helper: over a field `K`, if a submodule `W ≤ V` is not `⊤`, there exists a linear functional
`α : V →ₗ[K] K` vanishing on `W` that is nonzero on `V` (in fact `α v₀ = 1` for some `v₀ ∉ W`). -/
lemma exists_linearForm_vanish_of_ne_top {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} (hW : W ≠ ⊤) :
    ∃ α : V →ₗ[K] K, (∀ w ∈ W, α w = 0) ∧ α ≠ 0 := by
  have hex : ∃ v : V, v ∉ W := by
    by_contra hall
    push Not at hall
    apply hW
    ext v
    simp [hall v]
  rcases hex with ⟨v₀, hv₀⟩
  -- Extend from W ⊔ span{v₀} → K via a linear form on V ⧸ W sending [v₀] ≠ 0 to 1
  let qv₀ : V ⧸ W := Submodule.Quotient.mk v₀
  have hqv₀_ne : qv₀ ≠ 0 := by
    intro h0
    exact hv₀ ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let ψ : Submodule.span K {qv₀} →ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K (V ⧸ W) qv₀ hqv₀_ne).symm.toLinearMap
  obtain ⟨φ, hφ⟩ := ψ.exists_extend
  refine ⟨φ.comp (Submodule.mkQ W), fun w hw => ?_, ?_⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]
  · intro h0
    have h1 : (φ.comp (Submodule.mkQ W)) v₀ = 0 := by rw [h0]; rfl
    have h2 : φ qv₀ = 1 := by
      have hmem : qv₀ ∈ Submodule.span K {qv₀} := Submodule.subset_span rfl
      have h3 := LinearMap.congr_fun hφ ⟨qv₀, hmem⟩
      change φ qv₀ = ψ ⟨qv₀, hmem⟩ at h3
      rw [h3]
      exact (LinearEquiv.toSpanNonzeroSingleton K (V ⧸ W) qv₀ hqv₀_ne).symm_apply_eq.mpr
        (by simp)
    change φ qv₀ = 0 at h1
    rw [h2] at h1
    exact one_ne_zero h1

/-- Helper: extend a linear functional on a submodule `U ≤ V` over a field `K` to all of `V`. -/
lemma exists_linearForm_extend {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (α : U →ₗ[K] K) :
    ∃ α_ext : V →ₗ[K] K, ∀ u : U, α_ext u.1 = α u := by
  obtain ⟨α_ext, h⟩ := α.exists_extend
  exact ⟨α_ext, fun u => by simpa using LinearMap.congr_fun h u⟩

/-- Helper: if `n ≤ 1`, every strictly weight-lowering `n × n` matrix is `0`. -/
lemma eq_zero_of_isStrictlyWeightLowering_le_one {n : ℕ} (hn : n ≤ 1) {R : Type*} [Zero R]
    (wt : Fin n → ℤ) {X : Matrix (Fin n) (Fin n) R} (hX : IsStrictlyWeightLowering wt X) :
    X = 0 := by
  ext i j
  have hij : i = j := Fin.ext (by omega)
  subst hij
  exact hX i i (by omega)

/-- Lemma 3.2 (`lem:logs`): For `N_p = Γ_p ∩ U(ℚ_p)` (actual kernel before reduction),
the logarithms of `N_p` span `u_{ℚ_p}` at every prime `p`, and their reductions span
`u_Z ⊗ 𝔽_p` for all sufficiently large primes `p`.
Takes the Proposition 2.1 conclusion as an explicit parameter so `Proofs/` never imports `Statements.lean`. -/
theorem lemma_3_2_logs_proof (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (hCited : Theorem11CitedInputs M)
    (hProp21 : ∀ (D : ℕ), ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
      ∀ f : PolyDegLe (ZMod ℓ) M.n D,
        f ∈ residualEqSubmodule ℓ M.n D
            (if hℓ : Nat.Prime ℓ then M.redImage F hF ⟨ℓ, hℓ⟩ else ∅) ↔
          ∃ fZ ∈ integralEqSubmodule M.n D M.G_rat_pts, reducePolyDegLe ℓ M.n D fZ = f) :
    (∀ p : Nat.Primes,
      Submodule.span (M.K_loc p) (M.log_Q p '' (M.N_loc F hF p : Set (M.U_Q p))) = ⊤) ∧
    (∃ N₀ : ℕ, ∀ p : Nat.Primes, N₀ ≤ p.1 →
      Submodule.span (ZMod p.1) (M.log_F p '' (M.N_loc_in_UZ F hF p : Set (M.U_Z p))) = ⊤) := by
  -- Handle rank n ≤ 1 separately (strictly weight-lowering matrices vanish, so u_Q = u_F = ⊥)
  by_cases hn2 : M.n ≤ 1
  · constructor
    · intro p
      ext X
      simp only [Submodule.mem_top, iff_true]
      have hX0 : X = 0 := Subtype.ext
        (eq_zero_of_isStrictlyWeightLowering_le_one hn2 M.wt (M.u_Q_lowering p X.1 X.2))
      rw [hX0]
      exact Submodule.zero_mem _
    · refine ⟨2, fun p _ => ?_⟩
      ext X
      simp only [Submodule.mem_top, iff_true]
      have hX0 : X = 0 := Subtype.ext
        (eq_zero_of_isStrictlyWeightLowering_le_one hn2 M.wt (M.u_F_lowering p X.1 X.2))
      rw [hX0]
      exact Submodule.zero_mem _
  have hn : 2 ≤ M.n := by omega
  -- Get uniform graded index bound B from Lemma 3.1, set e = B! > 0
  rcases lemma_3_1_graded_proof M F hF (hCited.graded F hF) with ⟨B, hB⟩
  set e : ℕ := Nat.factorial B
  have he_pos : 0 < e := Nat.factorial_pos B
  -- Helper: at every prime p, there exists z ∈ Γ_loc F hF p (hence also in G_Z p) lifting weightBase^e
  have hlift_exists : ∀ p : Nat.Primes, ∃ z : M.G_Z p,
      z ∈ M.Γ_loc_in_GZ F hF p ∧ M.π_loc p z.1 = ((M.weightBase p : M.R_Q p) ^ e) := by
    intro p
    have hw_mem : (M.weightBase p) ^ e ∈ M.πΓ_loc_in_RZ F hF p :=
      coset_factorial_power_mem_proof (M.πΓ_loc_in_RZ F hF p) (hB p) (M.weightBase p)
    rcases hw_mem with ⟨z, hzΓ, hπz⟩
    have hzZ : z ∈ M.G_Z p := by
      rcases hzΓ with ⟨x, hxΓ, rfl⟩
      exact M.Γ_integral F hF x hxΓ p
    refine ⟨⟨z, hzZ⟩, hzΓ, ?_⟩
    simpa using hπz
  -- Helper: commutator z * g * z⁻¹ * g⁻¹ lies in N_loc F hF p whenever π_loc p z = weightBase^e
  have hcomm_mem_ker : ∀ (p : Nat.Primes) (z g : M.G_Q p),
      M.π_loc p z = ((M.weightBase p : M.R_Q p) ^ e) →
      z * g * z⁻¹ * g⁻¹ ∈ M.U_Q p := by
    intro p z g hπz
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hπz]
    have hpow_comm : ∀ k : ℕ, ((M.weightBase p : M.R_Q p) ^ k) * M.π_loc p g =
        M.π_loc p g * ((M.weightBase p : M.R_Q p) ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_assoc, M.weightBase_central p (M.π_loc p g), ← mul_assoc, ih, mul_assoc]
    rw [hpow_comm e]
    group
  constructor
  · -- Part 1: Over K_loc p for EVERY prime p
    intro p
    by_contra hne_top
    rcases exists_linearForm_vanish_of_ne_top hne_top with ⟨α_u, hα_van, hα_ne⟩
    rcases exists_linearForm_extend (M.u_Q p) α_u with ⟨α, hα_ext⟩
    rcases hlift_exists p with ⟨zZ, hzΓ, hπz⟩
    set z : M.G_Q p := zZ.1
    rcases M.weightLift_char0 p e z hπz with ⟨aUnit, haUnit, hGraded, hConj⟩
    set zMat : Matrix (Fin M.n) (Fin M.n) (M.K_loc p) := (M.matQ p z).1
    set zInv : Matrix (Fin M.n) (Fin M.n) (M.K_loc p) := (M.matQ p z⁻¹).1
    have hzMul1 : zMat * zInv = 1 := by
      change (M.matQ p z * M.matQ p z⁻¹).1 = 1
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have hzMul2 : zInv * zMat = 1 := by
      change (M.matQ p z⁻¹ * M.matQ p z).1 = 1
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    let f := commutatorTestPoly zMat zInv α
    -- f vanishes on Γ_loc F hF p
    have hf_van : ∀ g ∈ M.Γ_loc F hF p,
        evalMatrixPair (M.matQ p g).1 (M.matQ p g⁻¹).1 f = 0 := by
      intro g hg
      rw [(commutator_log_totalDegree_le_full zMat zInv).2 α |>.2.1]
      have hcomm_ker : z * g * z⁻¹ * g⁻¹ ∈ M.U_Q p := hcomm_mem_ker p z g hπz
      have hcomm_N : (⟨z * g * z⁻¹ * g⁻¹, hcomm_ker⟩ : M.U_Q p) ∈ M.N_loc F hF p := by
        change z * g * z⁻¹ * g⁻¹ ∈ M.Γ_loc F hF p
        exact (M.Γ_loc F hF p).mul_mem
          ((M.Γ_loc F hF p).mul_mem ((M.Γ_loc F hF p).mul_mem hzΓ hg)
            ((M.Γ_loc F hF p).inv_mem hzΓ))
          ((M.Γ_loc F hF p).inv_mem hg)
      have hmat_eq : zMat * (M.matQ p g).1 * zInv * (M.matQ p g⁻¹).1 =
          (M.matQ p (z * g * z⁻¹ * g⁻¹)).1 := by
        simp only [zMat, zInv, map_mul]
        rfl
      rw [hmat_eq, ← M.log_Q_cleared p ⟨z * g * z⁻¹ * g⁻¹, hcomm_ker⟩, map_smul, smul_eq_mul,
        hα_ext]
      have h0 : α_u (M.log_Q p ⟨z * g * z⁻¹ * g⁻¹, hcomm_ker⟩) = 0 :=
        hα_van _ (Submodule.subset_span ⟨⟨z * g * z⁻¹ * g⁻¹, hcomm_ker⟩, hcomm_N, rfl⟩)
      rw [h0, mul_zero]
    -- Apply Zariski-density tangent vanishing + dual-number derivative
    have hdiff_zero : ∀ X : M.u_Q p,
        α_u ⟨adMinusOne zMat zInv X.1, (M.u_Q p).sub_mem (hConj X.1 X.2) X.2⟩ = 0 := by
      intro X
      have htan := M.tangent_of_vanish_char0 F hF p f hf_van X.1 X.2
      rw [(commutator_log_totalDegree_le_full zMat zInv).2 α |>.2.2 hn hzMul1 X.1] at htan
      have hfac_ne : (((Nat.factorial (M.n - 1) : ℕ) : M.K_loc p)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hα0 : α (adMinusOne zMat zInv X.1) = 0 := (mul_eq_zero.mp htan).resolve_left hfac_ne
      rwa [← hα_ext ⟨adMinusOne zMat zInv X.1, (M.u_Q p).sub_mem (hConj X.1 X.2) X.2⟩]
    -- Invertibility of adMinusOne over char 0 field K_loc p
    have hUnit : ∀ d : ℕ, IsPositiveWeightDiff M.wt d →
        IsUnit (((aUnit⁻¹ ^ d : (M.K_loc p)ˣ) : M.K_loc p) - 1) := by
      intro d hd
      apply IsUnit.mk0
      intro h0
      have heq1 : ((aUnit⁻¹ ^ d : (M.K_loc p)ˣ) : M.K_loc p) = 1 := sub_eq_zero.mp h0
      have heq2 : ((aUnit ^ d : (M.K_loc p)ˣ) : M.K_loc p) = 1 := by
        have hmul : ((aUnit ^ d : (M.K_loc p)ˣ) : M.K_loc p) *
            ((aUnit⁻¹ ^ d : (M.K_loc p)ˣ) : M.K_loc p) = 1 := by
          rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
        rw [heq1, mul_one] at hmul
        exact hmul
      have hpow_nat : ((aUnit ^ d : (M.K_loc p)ˣ) : M.K_loc p) =
          ((((if p.1 = 2 then 3 else 2 : ℕ) ^ (e * d) : ℕ) : M.K_loc p)) := by
        rw [Units.val_pow_eq_pow_val, haUnit, ← Nat.cast_pow, ← pow_mul]
      rw [hpow_nat] at heq2
      have hnat : (if p.1 = 2 then 3 else 2 : ℕ) ^ (e * d) = 1 := by
        exact_mod_cast heq2
      have hbase : 2 ≤ (if p.1 = 2 then 3 else 2 : ℕ) := by split_ifs <;> omega
      have hgt1 : 1 < (if p.1 = 2 then 3 else 2 : ℕ) ^ (e * d) := by
        have hed : 1 ≤ e * d := Nat.mul_pos he_pos hd.1
        calc 1 < 2 := by omega
          _ ≤ (if p.1 = 2 then 3 else 2 : ℕ) := hbase
          _ = (if p.1 = 2 then 3 else 2 : ℕ) ^ 1 := (pow_one _).symm
          _ ≤ (if p.1 = 2 then 3 else 2 : ℕ) ^ (e * d) := Nat.pow_le_pow_right (by omega) hed
      omega
    have hbij := weight_ad_minus_one_bijective_proof M.wt aUnit zMat zInv hGraded hzMul1 hzMul2
      (M.u_Q p) (M.u_Q_lowering p) hConj hUnit
    apply hα_ne
    ext Y
    rcases hbij.2 Y with ⟨X, hXY⟩
    rw [← hXY]
    exact hdiff_zero X
  · -- Part 2: Over ZMod p for all sufficiently large primes p
    rcases hProp21 (2 * (M.n - 1)) with ⟨N_res, hN_res⟩
    let maxDiff : ℕ := (Finset.univ : Finset (Fin M.n × Fin M.n)).sup
      (fun pair => (M.wt pair.2 - M.wt pair.1).toNat)
    let N_bad : ℕ := M.badModelPrimes.sup (fun p : Nat.Primes => p.1) + 1
    let N_eig : ℕ := 2 ^ (e * maxDiff) + 1
    let N₀ : ℕ := max (max 3 M.n) (max (max N_res N_bad) N_eig)
    refine ⟨N₀, fun p hpN => ?_⟩
    have : Fact (Nat.Prime p.1) := ⟨p.2⟩
    have hp_ge3 : 3 ≤ p.1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
    have hp_ne2 : p.1 ≠ 2 := by omega
    have hp_ge_n : M.n ≤ p.1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
    have hp_ge_res : N_res ≤ p.1 :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hpN
    have hp_not_bad : p ∉ M.badModelPrimes := by
      intro hmem
      have hle : p.1 ≤ M.badModelPrimes.sup (fun q : Nat.Primes => q.1) :=
        Finset.le_sup (f := fun q : Nat.Primes => q.1) hmem
      have hge : N_bad ≤ p.1 :=
        le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hpN
      omega
    have hp_ge_eig : N_eig ≤ p.1 :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpN
    by_contra hne_top
    rcases exists_linearForm_vanish_of_ne_top hne_top with ⟨α_u, hα_van, hα_ne⟩
    rcases exists_linearForm_extend (M.u_F p) α_u with ⟨α, hα_ext⟩
    rcases hlift_exists p with ⟨zZ, hzΓ, hπz⟩
    rcases M.weightLift_mod p e zZ hp_not_bad hp_ne2 hπz with ⟨aUnit, haUnit, hGraded, hConj⟩
    set zBar : Matrix (Fin M.n) (Fin M.n) (ZMod p.1) := (M.matF p zZ).1
    set zBarInv : Matrix (Fin M.n) (Fin M.n) (ZMod p.1) := (M.matF p zZ⁻¹).1
    have hzMul1 : zBar * zBarInv = 1 := by
      change (M.matF p zZ * M.matF p zZ⁻¹).1 = 1
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have hzMul2 : zBarInv * zBar = 1 := by
      change (M.matF p zZ⁻¹ * M.matF p zZ).1 = 1
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    let f : PolyDegLe (ZMod p.1) M.n (2 * (M.n - 1)) :=
      ⟨commutatorTestPoly zBar zBarInv α,
        (commutator_log_totalDegree_le_full zBar zBarInv).2 α |>.1⟩
    -- f vanishes on redImage F hF p
    have hf_res : f ∈ residualEqSubmodule p.1 M.n (2 * (M.n - 1)) (M.redImage F hF p) := by
      rintro q ⟨gZ, hgZ, rfl⟩
      change evalMatrixPair (M.matF p gZ).1 (M.matF p gZ⁻¹).1 (commutatorTestPoly zBar zBarInv α) = 0
      rw [(commutator_log_totalDegree_le_full zBar zBarInv).2 α |>.2.1]
      have hcomm_ker : zZ.1 * gZ.1 * zZ.1⁻¹ * gZ.1⁻¹ ∈ M.U_Q p := hcomm_mem_ker p zZ.1 gZ.1 hπz
      have hcomm_Z : (⟨zZ.1 * gZ.1 * zZ.1⁻¹ * gZ.1⁻¹, hcomm_ker⟩ : M.U_Q p) ∈ M.U_Z p := by
        change zZ.1 * gZ.1 * zZ.1⁻¹ * gZ.1⁻¹ ∈ M.G_Z p
        exact (M.G_Z p).mul_mem
          ((M.G_Z p).mul_mem ((M.G_Z p).mul_mem zZ.2 gZ.2) ((M.G_Z p).inv_mem zZ.2))
          ((M.G_Z p).inv_mem gZ.2)
      let commUZ : M.U_Z p := ⟨⟨zZ.1 * gZ.1 * zZ.1⁻¹ * gZ.1⁻¹, hcomm_ker⟩, hcomm_Z⟩
      have hcomm_N : commUZ ∈ M.N_loc_in_UZ F hF p := by
        change zZ.1 * gZ.1 * zZ.1⁻¹ * gZ.1⁻¹ ∈ M.Γ_loc F hF p
        exact (M.Γ_loc F hF p).mul_mem
          ((M.Γ_loc F hF p).mul_mem ((M.Γ_loc F hF p).mul_mem hzΓ hgZ)
            ((M.Γ_loc F hF p).inv_mem hzΓ))
          ((M.Γ_loc F hF p).inv_mem hgZ)
      have hcomm_GZ : (⟨commUZ.1.1, commUZ.2⟩ : M.G_Z p) = zZ * gZ * zZ⁻¹ * gZ⁻¹ := by
        apply Subtype.ext
        rfl
      have hmat_eq : zBar * (M.matF p gZ).1 * zBarInv * (M.matF p gZ⁻¹).1 =
          (M.matF p ⟨commUZ.1.1, commUZ.2⟩).1 := by
        rw [hcomm_GZ]
        simp only [zBar, zBarInv, map_mul]
        rfl
      rw [hmat_eq, ← M.log_F_cleared p hp_not_bad hp_ge_n commUZ, map_smul, smul_eq_mul, hα_ext]
      have h0 : α_u (M.log_F p commUZ) = 0 :=
        hα_van _ (Submodule.subset_span ⟨commUZ, hcomm_N, rfl⟩)
      rw [h0, mul_zero]
    -- Apply Proposition 2.1 to lift f to fZ ∈ integralEqSubmodule!
    have hf_res' : f ∈ residualEqSubmodule p.1 M.n (2 * (M.n - 1))
        (if hℓ : Nat.Prime p.1 then M.redImage F hF ⟨p.1, hℓ⟩ else ∅) := by
      have hset : (if hℓ : Nat.Prime p.1 then M.redImage F hF ⟨p.1, hℓ⟩ else ∅) = M.redImage F hF p := by
        rcases p with ⟨pv, hpv⟩
        simp [hpv]
      rw [hset]
      exact hf_res
    rcases (hN_res p.1 p.2 hp_ge_res f).mp hf_res' with ⟨fZ, hfZ_mem, hfZ_red⟩
    -- Apply flat schematic closure tangent vanishing + dual-number derivative
    have hfac_ne : (((Nat.factorial (M.n - 1) : ℕ) : ZMod p.1)) ≠ 0 := by
      intro h0
      have hdvd : p.1 ∣ Nat.factorial (M.n - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hle : p.1 ≤ M.n - 1 := (p.2.dvd_factorial).mp hdvd
      omega
    have hdiff_zero : ∀ X : M.u_F p,
        α_u ⟨adMinusOne zBar zBarInv X.1, (M.u_F p).sub_mem (hConj X.1 X.2) X.2⟩ = 0 := by
      intro X
      have htan := M.tangent_of_vanish_mod p hp_not_bad (2 * (M.n - 1)) fZ hfZ_mem X.1 X.2
      rw [hfZ_red] at htan
      change evalDualTangent X.1 (commutatorTestPoly zBar zBarInv α) = 0 at htan
      rw [(commutator_log_totalDegree_le_full zBar zBarInv).2 α |>.2.2 hn hzMul1 X.1] at htan
      have hα0 : α (adMinusOne zBar zBarInv X.1) = 0 := (mul_eq_zero.mp htan).resolve_left hfac_ne
      rwa [← hα_ext ⟨adMinusOne zBar zBarInv X.1, (M.u_F p).sub_mem (hConj X.1 X.2) X.2⟩]
    -- Invertibility of adMinusOne mod p since p > 2^(e * maxDiff)
    have hUnit : ∀ d : ℕ, IsPositiveWeightDiff M.wt d →
        IsUnit (((aUnit⁻¹ ^ d : (ZMod p.1)ˣ) : ZMod p.1) - 1) := by
      intro d hd
      apply IsUnit.mk0
      intro h0
      have heq1 : ((aUnit⁻¹ ^ d : (ZMod p.1)ˣ) : ZMod p.1) = 1 := sub_eq_zero.mp h0
      have heq2 : ((aUnit ^ d : (ZMod p.1)ˣ) : ZMod p.1) = 1 := by
        have hmul : ((aUnit ^ d : (ZMod p.1)ˣ) : ZMod p.1) *
            ((aUnit⁻¹ ^ d : (ZMod p.1)ˣ) : ZMod p.1) = 1 := by
          rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
        rw [heq1, mul_one] at hmul
        exact hmul
      have hpow_nat : ((aUnit ^ d : (ZMod p.1)ˣ) : ZMod p.1) =
          (((2 ^ (e * d) : ℕ) : ZMod p.1)) := by
        rw [Units.val_pow_eq_pow_val, haUnit, ← Nat.cast_pow, ← pow_mul]
      rw [hpow_nat] at heq2
      have hsub0 : (((2 ^ (e * d) - 1 : ℕ) : ZMod p.1)) = 0 := by
        have h1le : 1 ≤ 2 ^ (e * d) := Nat.one_le_pow _ _ (by omega)
        rw [Nat.cast_sub h1le, Nat.cast_one, heq2, sub_self]
      have hdvd : p.1 ∣ (2 ^ (e * d) - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hsub0
      rcases hd.2 with ⟨i, j, hij⟩
      have hd_le : d ≤ maxDiff := by
        have h1 : (M.wt j - M.wt i).toNat ≤ maxDiff :=
          Finset.le_sup (f := fun pair : Fin M.n × Fin M.n => (M.wt pair.2 - M.wt pair.1).toNat)
            (Finset.mem_univ (i, j))
        omega
      have hpow_pos : 0 < 2 ^ (e * d) - 1 := by
        have hed : 1 ≤ e * d := Nat.mul_pos he_pos hd.1
        have h2 : 2 ≤ 2 ^ (e * d) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (e * d) := Nat.pow_le_pow_right (by omega) hed
        omega
      have hple : p.1 ≤ 2 ^ (e * d) - 1 := Nat.le_of_dvd hpow_pos hdvd
      have hpow_le : 2 ^ (e * d) ≤ 2 ^ (e * maxDiff) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left e hd_le)
      omega
    have hbij := weight_ad_minus_one_bijective_proof M.wt aUnit zBar zBarInv hGraded hzMul1 hzMul2
      (M.u_F p) (M.u_F_lowering p) hConj hUnit
    apply hα_ne
    ext Y
    rcases hbij.2 Y with ⟨X, hXY⟩
    rw [← hXY]
    exact hdiff_zero X

/-! ### 3. Lemma 3.3 (`lem:lift`): Local openness and large-prime equality `N_p = U(ℤ_p)` -/

/-- Lemma 3.3 (`lem:lift`): The local unipotent kernel `N_p = Γ_p ∩ U(ℚ_p)` is open in
`U(ℚ_p)` at every prime `p`, and equals `U(ℤ_p)` at all sufficiently large primes `p`. -/
theorem lemma_3_3_lift_proof (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (hCited : Theorem11CitedInputs M)
    (hProp21 : ∀ (D : ℕ), ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
      ∀ f : PolyDegLe (ZMod ℓ) M.n D,
        f ∈ residualEqSubmodule ℓ M.n D
            (if hℓ : Nat.Prime ℓ then M.redImage F hF ⟨ℓ, hℓ⟩ else ∅) ↔
          ∃ fZ ∈ integralEqSubmodule M.n D M.G_rat_pts, reducePolyDegLe ℓ M.n D fZ = f) :
    (∀ p : Nat.Primes, IsOpen (M.N_loc F hF p : Set (M.U_Q p))) ∧
    (∃ N₀ : ℕ, ∀ p : Nat.Primes, N₀ ≤ p.1 → M.N_loc_in_UZ F hF p = ⊤) := by
  rcases lemma_3_2_logs_proof M F hF hCited hProp21 with ⟨hSpanQ, N_log, hSpanF⟩
  constructor
  · -- Part 1: Open at every prime p via actual finite basis + M.exp_prod_open_of_basis
    intro p
    have : Module.Finite (M.K_loc p) (M.u_Q p) := inferInstance
    obtain ⟨s, hs_sub, hspan_eq, hli_s⟩ :=
      exists_linearIndependent (M.K_loc p) (M.log_Q p '' (M.N_loc F hF p : Set (M.U_Q p)))
    have hs_span : Submodule.span (M.K_loc p) s = ⊤ := hspan_eq.trans (hSpanQ p)
    have hs_fin : Finite s := hli_s.finite
    let : Fintype s := Fintype.ofFinite s
    let m : ℕ := Fintype.card s
    let eS : Fin m ≃ s := (Fintype.equivFin s).symm
    have hpre : ∀ j : Fin m, ∃ u : M.U_Q p, u ∈ M.N_loc F hF p ∧ M.log_Q p u = (eS j).1 :=
      fun j => hs_sub (eS j).2
    choose u hu_mem hu_log using hpre
    have hfun_eq : (fun j : Fin m => M.log_Q p (u j)) = fun j => (eS j).1 := funext hu_log
    have hli_u : LinearIndependent (M.K_loc p) (fun j : Fin m => M.log_Q p (u j)) := by
      rw [hfun_eq]
      exact hli_s.comp eS eS.injective
    have hrange_eq : Set.range (fun j : Fin m => M.log_Q p (u j)) = s := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩
        rw [hu_log j]
        exact (eS j).2
      · intro hx
        refine ⟨eS.symm ⟨x, hx⟩, ?_⟩
        rw [hu_log, Equiv.apply_symm_apply]
    refine M.exp_prod_open_of_basis p (M.N_loc F hF p) (M.N_loc_closed_in_UQ F hF p)
      m u hu_mem hli_u ?_
    rw [hrange_eq]
    exact hs_span
  · -- Part 2: Equal to U(ℤ_p) at all sufficiently large primes p via unipotent_congruence_lift_proof
    let N_bad : ℕ := M.badModelPrimes.sup (fun p : Nat.Primes => p.1) + 1
    refine ⟨max N_log N_bad, fun p hp => ?_⟩
    have hp_log : N_log ≤ p.1 := le_trans (le_max_left _ _) hp
    have hp_not_bad : p ∉ M.badModelPrimes := by
      intro hmem
      have hle : p.1 ≤ M.badModelPrimes.sup (fun q : Nat.Primes => q.1) :=
        Finset.le_sup (f := fun q : Nat.Primes => q.1) hmem
      have hge : N_bad ≤ p.1 := le_trans (le_max_right _ _) hp
      omega
    have hClosed_UZ : IsClosed (M.N_loc_in_UZ F hF p : Set (M.U_Z p)) :=
      (M.N_loc_closed_in_UQ F hF p).preimage continuous_subtype_val
    have hSpan' : Submodule.span (ZMod p.1)
        ((fun u => (M.unipotentCong p hp_not_bad).modPrime.exp.symm
          ((M.unipotentCong p hp_not_bad).red u)) '' (M.N_loc_in_UZ F hF p : Set (M.U_Z p))) = ⊤ := by
      have hfun : (fun u => (M.unipotentCong p hp_not_bad).modPrime.exp.symm
          ((M.unipotentCong p hp_not_bad).red u)) = M.log_F p :=
        funext fun u => (M.log_F_eq_red p hp_not_bad u).symm
      rw [hfun]
      exact hSpanF p hp_log
    exact unipotent_congruence_lift_proof (M.unipotentCong p hp_not_bad)
      (M.N_loc_in_UZ F hF p) hClosed_UZ hSpan'

/-! ### 4. Theorem 1.1 (`thm:main`): Joint statement + Parts (1), (2), (3) with persistence -/

/-- Helper: an open subgroup of a compact topological group has positive finite index. -/
lemma hasPositiveFiniteIndex_of_isOpen_compact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    0 < H.index := by
  have hcover : (Set.univ : Set G) ⊆ ⋃ g : G, (fun x : G => g⁻¹ * x) ⁻¹' (H : Set G) := by
    intro g _
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨g, by simp⟩
  have hopen : ∀ g : G, IsOpen ((fun x : G => g⁻¹ * x) ⁻¹' (H : Set G)) :=
    fun g => hH.preimage (continuous_const.mul continuous_id)
  rcases isCompact_univ.elim_finite_subcover _ hopen hcover with ⟨S, hS⟩
  have hsurj : Function.Surjective (fun g : S => (g.1 : G ⧸ H)) := by
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    have hx := hS (Set.mem_univ x)
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe] at hx
    rcases hx with ⟨g, hgS, hgx⟩
    refine ⟨⟨g, hgS⟩, ?_⟩
    exact QuotientGroup.eq.mpr hgx
  have hfin : Finite (G ⧸ H) := Finite.of_surjective _ hsurj
  exact Nat.pos_of_ne_zero (Subgroup.index_ne_zero_iff_finite.mpr hfin)

/-- Helper: `RestrictedProduct` of T2 spaces is T2. -/
lemma t2Space_finiteAdeles {G : Nat.Primes → Type*} [∀ p, Group (G p)]
    [∀ p, TopologicalSpace (G p)] [∀ p, T2Space (G p)]
    (K : ∀ p, Subgroup (G p)) :
    T2Space (FiniteAdeles G K) :=
  T2Space.of_injective_continuous DFunLike.coe_injective RestrictedProduct.continuous_coe

/-- Helper: finite set of primes strictly below `N`. -/
private def primesBelow (N : ℕ) : Finset Nat.Primes :=
  (Finset.range N).attach.filterMap
    (fun k => if hk : Nat.Prime k.1 then some ⟨k.1, hk⟩ else none)
    (fun a b c ha hb => by
      split_ifs at ha hb with hka hkb
      · injection ha with ha'
        injection hb with hb'
        have hval : a.1 = b.1 := congrArg (fun p : Nat.Primes => p.1) (ha'.trans hb'.symm)
        exact Subtype.ext hval
      · cases hb
      · cases ha
      · cases ha)

private lemma mem_primesBelow_iff (N : ℕ) (p : Nat.Primes) :
    p ∈ primesBelow N ↔ p.1 < N := by
  simp only [primesBelow, Finset.mem_filterMap, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨k, hk⟩, h⟩
    split_ifs at h with hkp
    · injection h with hEq
      have : p.1 = k := congrArg Subtype.val hEq.symm
      rw [this]
      exact Finset.mem_range.mp hk
  · intro hp
    rcases p with ⟨pv, hpv⟩
    refine ⟨⟨pv, Finset.mem_range.mpr hp⟩, ?_⟩
    simp [hpv]

/-- Theorem 1.1 (`thm:main`, joint statement with persistence):
There is ONE single finite extension `F / K` such that all three conclusions (1), (2), (3) of
Theorem 1.1 hold at `F` AND persist after every further finite extension `F' ≥ F`. -/
theorem theorem_1_1_joint_proof (M : MixedMotiveData) (hCited : Theorem11CitedInputs M)
    (hProp12 : ∃ F : M.tower.Ext, ∀ F' : M.tower.Ext, F ≤ F' →
      ∀ p : Nat.Primes,
        M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p)
    (hProp21 : ∀ (F : M.tower.Ext)
      (hF : ∀ p : Nat.Primes,
        M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
      (D : ℕ), ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
        ∀ f : PolyDegLe (ZMod ℓ) M.n D,
          f ∈ residualEqSubmodule ℓ M.n D
              (if hℓ : Nat.Prime ℓ then M.redImage F hF ⟨ℓ, hℓ⟩ else ∅) ↔
            ∃ fZ ∈ integralEqSubmodule M.n D M.G_rat_pts, reducePolyDegLe ℓ M.n D fZ = f) :
    ∃ (F : M.tower.Ext),
      ∀ (F' : M.tower.Ext), F ≤ F' →
        ∃ hF' : (∀ p : Nat.Primes,
          M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p),
          Theorem11AtField M F' hF' := by
  have : Fact (∀ p : Nat.Primes, IsOpen (M.G_Z p : Set (M.G_Q p))) := ⟨M.G_Z_open⟩
  have : Fact (∀ p : Nat.Primes, IsOpen (M.R_Z p : Set (M.R_Q p))) := ⟨M.R_Z_open⟩
  have hUZ_open : ∀ p : Nat.Primes, IsOpen (M.U_Z p : Set (M.U_Q p)) :=
    fun p => (M.G_Z_open p).preimage continuous_subtype_val
  have : Fact (∀ p : Nat.Primes, IsOpen (M.U_Z p : Set (M.U_Q p))) := ⟨hUZ_open⟩
  have : T2Space M.R_Af := t2Space_finiteAdeles M.R_Z
  rcases hProp12 with ⟨F₀, hF₀⟩
  refine ⟨F₀, fun F' hle => ?_⟩
  have hF' := hF₀ F' hle
  refine ⟨hF', ?_⟩
  -- Part (1): integral + uniformly bounded positive local index
  have hpart1_int : ∀ x ∈ M.Γ F' hF', ∀ p : Nat.Primes, x p ∈ M.G_Z p := M.Γ_integral F' hF'
  have hpart1_idx : ∃ B : ℕ, ∀ p : Nat.Primes, HasPositiveBoundedIndex (M.Γ_loc_in_GZ F' hF' p) B := by
    rcases lemma_3_1_graded_proof M F' hF' (hCited.graded F' hF') with ⟨B_R, hB_R⟩
    rcases lemma_3_3_lift_proof M F' hF' hCited (hProp21 F' hF') with ⟨hN_open, N_U, hN_top⟩
    let badU : Finset Nat.Primes := primesBelow N_U
    have hbadU_mem : ∀ p : Nat.Primes, p.1 < N_U → p ∈ badU :=
      fun p hp => (mem_primesBelow_iff N_U p).mpr hp
    -- At every prime p, U_Z p is compact (closed subset of compact G_Z p), so open N_loc_in_UZ has positive finite index
    have hNU_pos : ∀ p : Nat.Primes, 0 < (M.N_loc_in_UZ F' hF' p).index := by
      intro p
      have hUQ_closed : IsClosed (M.U_Q p : Set (M.G_Q p)) :=
        isClosed_singleton.preimage (M.π_loc_cont p)
      have hUZ_comp_G : IsCompact ((M.G_Z p : Set (M.G_Q p)) ∩ (M.U_Q p : Set (M.G_Q p))) :=
        (M.G_Z_compact p).inter_right hUQ_closed
      -- Homeomorphic to U_Z p via Subtype.val ∘ Subtype.val
      have hcomp_UZ : CompactSpace (M.U_Z p) := by
        rw [← isCompact_univ_iff]
        have hemb : Topology.IsInducing (fun u : M.U_Z p => u.1.1) :=
          Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
        rw [hemb.isCompact_iff]
        have himg : (fun u : M.U_Z p => u.1.1) '' Set.univ =
            (M.G_Z p : Set (M.G_Q p)) ∩ (M.U_Q p : Set (M.G_Q p)) := by
          ext x
          simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_inter_iff, SetLike.mem_coe]
          constructor
          · rintro ⟨⟨⟨x, hxU⟩, hxG⟩, rfl⟩
            exact ⟨hxG, hxU⟩
          · rintro ⟨hxG, hxU⟩
            exact ⟨⟨⟨x, hxU⟩, hxG⟩, rfl⟩
        rw [himg]
        exact hUZ_comp_G
      have hopen_UZ : IsOpen (M.N_loc_in_UZ F' hF' p : Set (M.U_Z p)) :=
        (hN_open p).preimage continuous_subtype_val
      exact hasPositiveFiniteIndex_of_isOpen_compact (M.N_loc_in_UZ F' hF' p) hopen_UZ
    let B_U : ℕ := max 1 (badU.sup (fun p : Nat.Primes => (M.N_loc_in_UZ F' hF' p).index))
    have hB_U : ∀ p : Nat.Primes, HasPositiveBoundedIndex (M.N_loc_in_UZ F' hF' p) B_U := by
      intro p
      refine ⟨hNU_pos p, ?_⟩
      by_cases hp : N_U ≤ p.1
      · rw [hN_top p hp, Subgroup.index_top]
        exact le_max_left _ _
      · have hmem : p ∈ badU := hbadU_mem p (by omega)
        exact le_trans
          (Finset.le_sup (f := fun q : Nat.Primes => (M.N_loc_in_UZ F' hF' q).index) hmem)
          (le_max_right _ _)
    refine ⟨B_R * B_U, fun p => ?_⟩
    -- Restricted homomorphism π_Z : G_Z p →* R_Z p
    let π_Z : M.G_Z p →* M.R_Z p :=
      { toFun := fun g => ⟨M.π_loc p g.1, M.π_loc_maps_Z p g.2⟩
        map_one' := Subtype.ext (map_one (M.π_loc p))
        map_mul' := fun a b => Subtype.ext (map_mul (M.π_loc p) a.1 b.1) }
    have hmap_eq : (M.Γ_loc_in_GZ F' hF' p).map π_Z = M.πΓ_loc_in_RZ F' hF' p := by
      ext r
      simp only [Subgroup.mem_map, MixedMotiveData.πΓ_loc_in_RZ, Subgroup.mem_comap,
        Subgroup.coe_subtype, MixedMotiveData.Γ_loc_in_GZ]
      constructor
      · rintro ⟨g, hg, hr⟩
        exact ⟨g.1, hg, congrArg Subtype.val hr⟩
      · rintro ⟨g, hg, hr⟩
        have hgZ : g ∈ M.G_Z p := by
          rcases hg with ⟨x, hxΓ, rfl⟩
          exact hpart1_int x hxΓ p
        exact ⟨⟨g, hgZ⟩, hg, Subtype.ext hr⟩
    -- Equivalence between ker π_Z and U_Z p preserving Γ_loc_in_GZ
    let eKer : π_Z.ker ≃* M.U_Z p :=
      { toFun := fun g => ⟨⟨g.1.1, by
          have : (π_Z g.1).1 = 1 := congrArg Subtype.val g.2
          exact this⟩, g.1.2⟩
        invFun := fun u => ⟨⟨u.1.1, u.2⟩, Subtype.ext u.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    have hker_map : ((M.Γ_loc_in_GZ F' hF' p).comap π_Z.ker.subtype).map eKer.toMonoidHom =
        M.N_loc_in_UZ F' hF' p := by
      ext u
      simp only [Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · intro hu
        exact ⟨eKer.symm u, hu, eKer.apply_symm_apply u⟩
    have hker_idx_eq : ((M.Γ_loc_in_GZ F' hF' p).comap π_Z.ker.subtype).index =
        (M.N_loc_in_UZ F' hF' p).index := by
      rw [← hker_map]
      exact (Subgroup.index_map_equiv _ eKer).symm
    have hR' : HasPositiveBoundedIndex ((M.Γ_loc_in_GZ F' hF' p).map π_Z) B_R := by
      rw [hmap_eq]
      exact hB_R p
    have hU' : HasPositiveBoundedIndex ((M.Γ_loc_in_GZ F' hF' p).comap π_Z.ker.subtype) B_U := by
      rw [HasPositiveBoundedIndex, hker_idx_eq]
      exact hB_U p
    exact subgroup_index_product_bound_proof π_Z (M.Γ_loc_in_GZ F' hF' p) hR' hU'
  -- Part (2): Residual equations at every degree D
  have hpart2 : ∀ D : ℕ, ∃ N₀ : ℕ, ∀ p : Nat.Primes, N₀ ≤ p.1 →
      ∀ f : PolyDegLe (ZMod p.1) M.n D,
        f ∈ residualEqSubmodule p.1 M.n D (M.redImage F' hF' p) ↔
          ∃ fZ ∈ integralEqSubmodule M.n D M.G_rat_pts,
            reducePolyDegLe p.1 M.n D fZ = f := by
    intro D
    rcases hProp21 F' hF' D with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun p hp f => ?_⟩
    have hset : (if hℓ : Nat.Prime p.1 then M.redImage F' hF' ⟨p.1, hℓ⟩ else ∅) =
        M.redImage F' hF' p := by
      rcases p with ⟨pv, hpv⟩
      simp [hpv]
    have h := hN₀ p.1 p.2 hp f
    rwa [hset] at h
  -- Part (3): Simultaneous kernel openness + integral tail + relative openness + Levi equivalence
  -- Step 3.1: Künneth single-scheme + Gajda–Petersen ambient independence + subquotient descent
  rcases kunneth_gp_single_scheme_proof hCited.gp.pieceDeg hCited.gp.pieceTwist with
    ⟨b_gp, q_gp, hq_gp, hgp_cond⟩
  rcases hCited.gp.ambient_independence b_gp q_gp hq_gp hgp_cond F' hF' with
    ⟨F'', hF'_le_F'', hF'', G_amb_Q, instG_amb, G_amb_Z, Γ_amb, sq_loc, hsqZ,
      hamb_prod, hamb_int, hΓ_eq_map⟩
  have hF''_prod : ∀ x : M.G_Af, (∀ p : Nat.Primes, x p ∈ M.Γ_loc F'' hF'' p) → x ∈ M.Γ F'' hF'' := by
    refine gp_subquotient_descent_proof sq_loc hsqZ Γ_amb (M.Γ F'' hF'') hamb_prod ?_ ?_
    · intro y hy
      rw [hΓ_eq_map]
      exact ⟨y, hy, rfl⟩
    · intro p g hg
      rcases hg with ⟨x, hx, rfl⟩
      rw [hΓ_eq_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact ⟨y p, ⟨y, hy, rfl⟩, hamb_int y hy p, rfl⟩
  -- Step 3.2: Apply Lemma 3.3 over F''
  rcases lemma_3_3_lift_proof M F'' hF'' hCited (hProp21 F'' hF'') with ⟨hN''_open, N_tail, hN''_top⟩
  let S : Finset Nat.Primes := primesBelow N_tail
  have hS_iff : ∀ p : Nat.Primes, p ∈ S ↔ p.1 < N_tail := mem_primesBelow_iff N_tail
  -- Build a single open neighborhood W_G of 1 in M.G_Af whose intersection with ker π_Af lies in Γ(F')!
  have hex_O : ∀ p : Nat.Primes, ∃ O : Set (M.G_Q p),
      IsOpen O ∧ (M.U_Q p).subtype ⁻¹' O = (M.N_loc F'' hF'' p : Set (M.U_Q p)) := by
    intro p
    exact isOpen_induced_iff.mp (hN''_open p)
  choose O_loc hO_open hO_eq using hex_O
  have h1O : ∀ p : Nat.Primes, (1 : M.G_Q p) ∈ O_loc p := by
    intro p
    have h1 : (1 : M.U_Q p) ∈ (M.U_Q p).subtype ⁻¹' O_loc p := by
      rw [hO_eq p]
      exact (M.N_loc F'' hF'' p).one_mem
    exact h1
  let W_G : Set M.G_Af :=
    {x : M.G_Af | (∀ p ∈ S, x p ∈ O_loc p) ∧ (∀ p ∉ S, x p ∈ M.G_Z p)}
  have hWG_open : IsOpen W_G := by
    have h1 : IsOpen {x : M.G_Af | ∀ p ∈ S, x p ∈ O_loc p} := by
      have heq : {x : M.G_Af | ∀ p ∈ S, x p ∈ O_loc p} =
          ⋂ p ∈ S, (fun x : M.G_Af => x p) ⁻¹' O_loc p := by
        ext x; simp
      rw [heq]
      refine isOpen_biInter_finset (fun p _ => ?_)
      exact (hO_open p).preimage ((continuous_apply p).comp RestrictedProduct.continuous_coe)
    have h2 : IsOpen {x : M.G_Af | ∀ p : Nat.Primes, p ∉ S → x p ∈ (M.G_Z p : Set (M.G_Q p))} :=
      RestrictedProduct.isOpen_forall_imp_mem M.G_Z_open
    exact h1.inter h2
  have h1WG : (1 : M.G_Af) ∈ W_G :=
    ⟨fun p _ => h1O p, fun p _ => (M.G_Z p).one_mem⟩
  -- Key inclusion: any x ∈ W_G with x ∈ ker π_Af lies in M.Γ F'' hF'' ≤ M.Γ F' hF'!
  have hWG_ker_sub : ∀ x : M.G_Af, x ∈ W_G → x ∈ M.π_Af.ker → x ∈ M.Γ F' hF' := by
    intro x hxWG hxker
    have hx_in_F'' : x ∈ M.Γ F'' hF'' := by
      apply hF''_prod x
      intro p
      have hxp_U : x p ∈ M.U_Q p := by
        have h := congrFun (congrArg DFunLike.coe hxker) p
        exact h
      by_cases hpS : p ∈ S
      · have hxO : (⟨x p, hxp_U⟩ : M.U_Q p) ∈ (M.U_Q p).subtype ⁻¹' O_loc p := hxWG.1 p hpS
        rw [hO_eq p] at hxO
        exact hxO
      · have hge : N_tail ≤ p.1 := by
          have := (hS_iff p).not.mp hpS
          omega
        have hxGZ : x p ∈ M.G_Z p := hxWG.2 p hpS
        have hxUZ : (⟨⟨x p, hxp_U⟩, hxGZ⟩ : M.U_Z p) ∈ M.N_loc_in_UZ F'' hF'' p := by
          rw [hN''_top p hge]
          trivial
        exact hxUZ
    exact M.Γ_antitone hF' hF'' hF'_le_F'' hx_in_F''
  -- Part (3a): Γ ∩ U(𝔸_f) is open in U(𝔸_f)
  have hιU_cont : Continuous M.ι_U :=
    RestrictedProduct.mapAlong_continuous (fun p => M.U_Q p) M.G_Q id Filter.tendsto_id
      (fun p => (M.U_Q p).subtype) (Filter.Eventually.of_forall (fun _ _ hx => hx))
      (fun _ => continuous_subtype_val)
  have hpart3_open : IsOpen (M.Γ_inter_U_Af F' hF' : Set M.U_Af) := by
    have hpre_open : IsOpen (M.ι_U ⁻¹' W_G) := hWG_open.preimage hιU_cont
    have h1pre : (1 : M.U_Af) ∈ M.ι_U ⁻¹' W_G := by
      change M.ι_U 1 ∈ W_G
      rw [map_one]
      exact h1WG
    have hpre_sub : M.ι_U ⁻¹' W_G ⊆ (M.Γ_inter_U_Af F' hF' : Set M.U_Af) := by
      intro u hu
      apply hWG_ker_sub (M.ι_U u) hu
      rw [MonoidHom.mem_ker]
      ext p
      exact (u p).2
    exact subgroup_isOpen_of_mem_nhds_one (M.Γ_inter_U_Af F' hF')
      (Filter.mem_of_superset (hpre_open.mem_nhds h1pre) hpre_sub)
  -- Part (3b): Γ ∩ U(𝔸_f) contains ∏_{p ∉ S} U(ℤ_p) embedded with 1 at S
  have hpart3_tail : ∃ S : Finset Nat.Primes, ContainsIntegralTail (M.Γ_inter_U_Af F' hF') S := by
    refine ⟨S, fun u huS huNotS => ?_⟩
    apply hWG_ker_sub (M.ι_U u)
    · refine ⟨fun p hpS => ?_, fun p hpNotS => huNotS p hpNotS⟩
      change (u p).1 ∈ O_loc p
      rw [huS p hpS]
      exact h1O p
    · rw [MonoidHom.mem_ker]
      ext p
      exact (u p).2
  -- Parts (3c) & (3d): Apply topological_group_relative_and_full_openness_proof to M.π_Af
  have hπAf_cont : Continuous M.π_Af :=
    RestrictedProduct.mapAlong_continuous M.G_Q M.R_Q id Filter.tendsto_id
      (fun p => M.π_loc p) (Filter.Eventually.of_forall (fun p _ hx => M.π_loc_maps_Z p hx))
      M.π_loc_cont
  have hKer_open : IsOpen (((M.Γ F' hF').comap M.π_Af.ker.subtype : Subgroup M.π_Af.ker) :
      Set M.π_Af.ker) := by
    have hpre_open : IsOpen (M.π_Af.ker.subtype ⁻¹' W_G) := hWG_open.preimage continuous_subtype_val
    have h1pre : (1 : M.π_Af.ker) ∈ M.π_Af.ker.subtype ⁻¹' W_G := h1WG
    have hpre_sub : M.π_Af.ker.subtype ⁻¹' W_G ⊆
        ((M.Γ F' hF').comap M.π_Af.ker.subtype : Subgroup M.π_Af.ker) :=
      fun u hu => hWG_ker_sub u.1 hu u.2
    exact subgroup_isOpen_of_mem_nhds_one ((M.Γ F' hF').comap M.π_Af.ker.subtype)
      (Filter.mem_of_superset (hpre_open.mem_nhds h1pre) hpre_sub)
  have htop := topological_group_relative_and_full_openness_proof
    M.π_Af hπAf_cont M.π_Af_open (M.Γ F' hF') (M.Γ_compact F' hF') hKer_open
  exact ⟨hpart1_int, hpart1_idx, hpart2, hpart3_open, hpart3_tail, htop.1, htop.2⟩

/-- Theorem 1.1(1) (`thm:main` part 1), derived from `theorem_1_1_joint_proof`. -/
theorem theorem_1_1_part1_proof (M : MixedMotiveData) (hCited : Theorem11CitedInputs M)
    (hProp12 : ∃ F : M.tower.Ext, ∀ F' : M.tower.Ext, F ≤ F' →
      ∀ p : Nat.Primes,
        M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p)
    (hProp21 : ∀ (F : M.tower.Ext)
      (hF : ∀ p : Nat.Primes,
        M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
      (D : ℕ), ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
        ∀ f : PolyDegLe (ZMod ℓ) M.n D,
          f ∈ residualEqSubmodule ℓ M.n D
              (if hℓ : Nat.Prime ℓ then M.redImage F hF ⟨ℓ, hℓ⟩ else ∅) ↔
            ∃ fZ ∈ integralEqSubmodule M.n D M.G_rat_pts, reducePolyDegLe ℓ M.n D fZ = f) :
    ∃ (F : M.tower.Ext),
      ∀ (F' : M.tower.Ext), F ≤ F' →
        ∃ hF' : (∀ p : Nat.Primes,
          M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p),
          (∀ x ∈ M.Γ F' hF', ∀ p : Nat.Primes, x p ∈ M.G_Z p) ∧
          (∃ B : ℕ, ∀ p : Nat.Primes, HasPositiveBoundedIndex (M.Γ_loc_in_GZ F' hF' p) B) := by
  rcases theorem_1_1_joint_proof M hCited hProp12 hProp21 with ⟨F, hF⟩
  refine ⟨F, fun F' hle => ?_⟩
  rcases hF F' hle with ⟨hF', hT⟩
  exact ⟨hF', hT.part1_integral, hT.part1_bounded_index⟩

/-- Theorem 1.1(2) (`thm:main` part 2), derived from `theorem_1_1_joint_proof`. -/
theorem theorem_1_1_part2_proof (M : MixedMotiveData) (hCited : Theorem11CitedInputs M)
    (hProp12 : ∃ F : M.tower.Ext, ∀ F' : M.tower.Ext, F ≤ F' →
      ∀ p : Nat.Primes,
        M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p)
    (hProp21 : ∀ (F : M.tower.Ext)
      (hF : ∀ p : Nat.Primes,
        M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
      (D : ℕ), ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
        ∀ f : PolyDegLe (ZMod ℓ) M.n D,
          f ∈ residualEqSubmodule ℓ M.n D
              (if hℓ : Nat.Prime ℓ then M.redImage F hF ⟨ℓ, hℓ⟩ else ∅) ↔
            ∃ fZ ∈ integralEqSubmodule M.n D M.G_rat_pts, reducePolyDegLe ℓ M.n D fZ = f) :
    ∃ (F : M.tower.Ext),
      ∀ (F' : M.tower.Ext), F ≤ F' →
        ∃ hF' : (∀ p : Nat.Primes,
          M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p),
          ∀ D : ℕ, ∃ N₀ : ℕ, ∀ p : Nat.Primes, N₀ ≤ p.1 →
            ∀ f : PolyDegLe (ZMod p.1) M.n D,
              f ∈ residualEqSubmodule p.1 M.n D (M.redImage F' hF' p) ↔
                ∃ fZ ∈ integralEqSubmodule M.n D M.G_rat_pts,
                  reducePolyDegLe p.1 M.n D fZ = f := by
  rcases theorem_1_1_joint_proof M hCited hProp12 hProp21 with ⟨F, hF⟩
  refine ⟨F, fun F' hle => ?_⟩
  rcases hF F' hle with ⟨hF', hT⟩
  exact ⟨hF', hT.part2_residual_eq⟩

/-- Theorem 1.1(3) (`thm:main` part 3), derived from `theorem_1_1_joint_proof`. -/
theorem theorem_1_1_part3_proof (M : MixedMotiveData) (hCited : Theorem11CitedInputs M)
    (hProp12 : ∃ F : M.tower.Ext, ∀ F' : M.tower.Ext, F ≤ F' →
      ∀ p : Nat.Primes,
        M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p)
    (hProp21 : ∀ (F : M.tower.Ext)
      (hF : ∀ p : Nat.Primes,
        M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
      (D : ℕ), ∃ N₀ : ℕ, ∀ ℓ : ℕ, Nat.Prime ℓ → N₀ ≤ ℓ →
        ∀ f : PolyDegLe (ZMod ℓ) M.n D,
          f ∈ residualEqSubmodule ℓ M.n D
              (if hℓ : Nat.Prime ℓ then M.redImage F hF ⟨ℓ, hℓ⟩ else ∅) ↔
            ∃ fZ ∈ integralEqSubmodule M.n D M.G_rat_pts, reducePolyDegLe ℓ M.n D fZ = f) :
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
            IsOpen (((M.Γ F' hF').map M.π_Af : Subgroup M.R_Af) : Set M.R_Af)) := by
  rcases theorem_1_1_joint_proof M hCited hProp12 hProp21 with ⟨F, hF⟩
  refine ⟨F, fun F' hle => ?_⟩
  rcases hF F' hle with ⟨hF', hT⟩
  exact ⟨hF', hT.part3_unipotent_open, hT.part3_contains_tail, hT.part3_relatively_open, hT.part3_open_iff⟩

end MixedMumfordTate
