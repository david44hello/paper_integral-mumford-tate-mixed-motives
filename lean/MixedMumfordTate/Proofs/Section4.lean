-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import MixedMumfordTate.Defs.AbelJacobi
public import MixedMumfordTate.Defs.MixedMotive
public import MixedMumfordTate.Proofs.LatticeSmithProofs

import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic

@[expose] public section

namespace MixedMumfordTate

/-! ### 1. Two-weight smallest support criterion -/

/-- Helper: characterizing `ext.translationMap e he u` via `ext.ι`. -/
lemma translationMap_spec {r : ℕ} (ext : TwoWeightExtension r)
    (e : ext.E) (he : ext.q e = 1) (u : ext.U) :
    ext.ι (ext.translationMap e he u) = ext.act u.1 e - e :=
  Classical.choose_spec (show ext.act u.1 e - e ∈ LinearMap.range ext.ι by
    rw [← ext.exact_ker_range, LinearMap.mem_ker, map_sub, ext.act_q, he, sub_self])

/-- Two-weight smallest support criterion used in Theorem 4.1(a):
the translation map `τ(u) = ι⁻¹(u • e - e)` is independent of the lift `e`, is a group
homomorphism `U →+ H`, satisfies `τ(g u g⁻¹) = g • τ(u)`, and its image `W` is the unique
smallest rational support of `ext`. -/
theorem two_weight_smallest_support_proof {r : ℕ} (ext : TwoWeightExtension r)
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
    (∀ B : Submodule ℚ (Fin r → ℚ), ext.IsSupport B → ext.supportSubspace e he ≤ B) := by
  -- (1) Independence of lift e
  have hindep : ∀ (e' : ext.E) (he' : ext.q e' = 1) (u : ext.U),
      ext.translationMap e' he' u = ext.translationMap e he u := by
    intro e' he' u
    have hdiff_ker : e' - e ∈ LinearMap.ker ext.q := by
      rw [LinearMap.mem_ker, map_sub, he', he, sub_self]
    rw [ext.exact_ker_range] at hdiff_ker
    rcases hdiff_ker with ⟨h, hh⟩
    have he'_eq : e' = e + ext.ι h := eq_add_of_sub_eq' hh.symm
    apply ext.ι_injective
    rw [translationMap_spec, translationMap_spec, he'_eq, map_add, ext.act_ι, ext.U_trivial_H]
    abel
  -- (2) Homomorphism U →+ H
  have hhom : ∀ (u₁ u₂ : ext.U),
      ext.translationMap e he (u₁ * u₂) =
        ext.translationMap e he u₁ + ext.translationMap e he u₂ := by
    intro u₁ u₂
    apply ext.ι_injective
    rw [translationMap_spec, map_add, translationMap_spec, translationMap_spec]
    have htriv : ext.act u₁.1 (ext.act u₂.1 e - e) = ext.act u₂.1 e - e := by
      rw [← translationMap_spec ext e he u₂, ext.act_ι, ext.U_trivial_H]
    have hmul : ext.act (u₁ * u₂).1 e = ext.act u₁.1 (ext.act u₂.1 e) := by
      change ext.act (u₁.1 * u₂.1) e = _
      rw [map_mul]; rfl
    have hsub : ext.act u₁.1 (ext.act u₂.1 e - e) =
        ext.act u₁.1 (ext.act u₂.1 e) - ext.act u₁.1 e := map_sub (ext.act u₁.1) _ _
    rw [hmul]
    calc ext.act u₁.1 (ext.act u₂.1 e) - e
        = (ext.act u₁.1 (ext.act u₂.1 e) - ext.act u₁.1 e) + (ext.act u₁.1 e - e) := by abel
      _ = ext.act u₁.1 (ext.act u₂.1 e - e) + (ext.act u₁.1 e - e) := by rw [← hsub]
      _ = (ext.act u₂.1 e - e) + (ext.act u₁.1 e - e) := by rw [htriv]
      _ = (ext.act u₁.1 e - e) + (ext.act u₂.1 e - e) := add_comm _ _
  -- (3) G-equivariance τ(g u g⁻¹) = g • τ(u)
  have hequiv : ∀ (g : ext.G) (u : ext.U),
      ext.translationMap e he ⟨g * u.1 * g⁻¹, Subgroup.Normal.conj_mem ext.instNormalU u.1 u.2 g⟩ =
        ext.act_H g (ext.translationMap e he u) := by
    intro g u
    let e' : ext.E := ext.act g⁻¹ e
    have he' : ext.q e' = 1 := (ext.act_q g⁻¹ e).trans he
    rw [← hindep e' he' u]
    apply ext.ι_injective
    rw [translationMap_spec, ← ext.act_ι, translationMap_spec, map_sub]
    have h1 : ext.act (g * u.1 * g⁻¹) e = ext.act g (ext.act u.1 e') := by
      simp only [e', map_mul]
      rfl
    have h2 : ext.act g e' = e := by
      have : ext.act g (ext.act g⁻¹ e) = ext.act (g * g⁻¹) e := by rw [map_mul]; rfl
      rw [this, mul_inv_cancel, map_one]
      rfl
    rw [h1, h2]
  -- (4) IsSupport (supportSubspace e he)
  have hG_stab : ∀ (g : ext.G), ∀ h ∈ ext.supportSubspace e he, ext.act_H g h ∈ ext.supportSubspace e he := by
    rintro g _ ⟨u, rfl⟩
    exact ⟨⟨g * u.1 * g⁻¹, Subgroup.Normal.conj_mem ext.instNormalU u.1 u.2 g⟩, hequiv g u⟩
  have hsupp : ext.IsSupport (ext.supportSubspace e he) := by
    refine ⟨hG_stab, ext.reductive_splitting (ext.supportSubspace e he) hG_stab ?_⟩
    intro u e' he' h hh
    have heq : h = ext.translationMap e' he' u := by
      apply ext.ι_injective
      rw [hh, translationMap_spec]
    rw [heq, hindep e' he' u]
    exact ⟨u, rfl⟩
  -- (5) Minimality: supportSubspace e he ≤ B for any support B
  have hmin : ∀ B : Submodule ℚ (Fin r → ℚ), ext.IsSupport B → ext.supportSubspace e he ≤ B := by
    rintro B ⟨_, e₀, he₀, hfix⟩ _ ⟨u, rfl⟩
    rcases hfix u.1 with ⟨b, hbB, hb_eq⟩
    have heq : ext.translationMap e he u = b := by
      rw [← hindep e₀ he₀ u]
      apply ext.ι_injective
      rw [translationMap_spec, hb_eq]
    rwa [heq]
  exact ⟨hindep, hhom, hequiv, hsupp, hmin⟩

/-! ### 2. Theorem 4.1(a): Smallest support, lattice inclusions, and openness in `W(𝔸_f)` -/

/-- Helper: characterizing `A.ajHom σ` via `A.ι_hat`. -/
lemma ajHom_spec {r : ℕ} (A : AbelJacobiSetup r) (σ : A.G_L) :
    A.ρ_E σ.1 A.e_hat - A.e_hat = A.ι_hat (Multiplicative.toAdd (A.ajHom σ)) :=
  Classical.choose_spec (A.ρ_E_disp σ.1)

/-- Theorem 4.1(a) (`thm:cycles`, support and adelic image):
There is a smallest rational Hodge support `W ⊆ H` of the joint cycle extension `ξ`;
for `T_W = T ∩ W`, there exists `m ≥ 1` such that `m • (T_W ⊗ ℤ̂) ⊆ c(G_L) ⊆ T_W ⊗ ℤ̂`
over the exact field `L` cut out by `T ⊗ ℤ̂` (`G_L = ker ρ_T`), and in particular `c(G_L)`
is open in `W(𝔸_f)`.
Takes the Theorem 1.1 joint conclusion as an explicit parameter so `Proofs/` never imports `Statements.lean`. -/
theorem theorem_4_1_a_support_and_image_proof {r : ℕ} (A : AbelJacobiSetup r)
    (hThm11 : ∃ (F : A.motive.tower.Ext),
      ∀ (F' : A.motive.tower.Ext), F ≤ F' →
        ∃ hF' : (∀ p : Nat.Primes,
          A.motive.prop12Inputs.PreservesLattice F' p ∧
          A.motive.prop12Inputs.ZariskiClosureEqG F' p),
          Theorem11AtField A.motive F' hF') :
    ∃ W : Submodule ℚ (Fin r → ℚ),
      A.ext.IsSupport W ∧
      (∀ B : Submodule ℚ (Fin r → ℚ), A.ext.IsSupport B → W ≤ B) ∧
      (∃ m : ℕ, 0 < m ∧
        (∀ w ∈ A.T_W_hat W, m • w ∈ A.ajImage) ∧
        A.ajImage ≤ A.T_W_hat W ∧
        IsOpen (A.embed_W_Af W '' {w : A.T_W_hat W | (w : A.T_hat) ∈ A.ajImage})) := by
  set W : Submodule ℚ (Fin r → ℚ) := A.ext.supportSubspace A.liftE A.liftE_q
  have h2wt := two_weight_smallest_support_proof A.ext A.liftE A.liftE_q
  have hW_supp : A.ext.IsSupport W := h2wt.2.2.2.1
  have hW_min : ∀ B : Submodule ℚ (Fin r → ℚ), A.ext.IsSupport B → W ≤ B := h2wt.2.2.2.2
  rcases hThm11 with ⟨F, hF_all⟩
  rcases hF_all F le_rfl with ⟨hF, hT11⟩
  -- Step 1: Upper inclusion A.ajImage ≤ A.T_W_hat W (using cleared splitting lift + positive power into G_F + saturation)
  rcases A.cleared_splitting_lift F hF W hW_supp with ⟨d, e₀_hat, diff, hd_pos, hdiff_eq, he₀_disp⟩
  have h_in_GF : ∀ (σ : A.G_L), σ.1 ∈ A.G_F F →
      Multiplicative.toAdd (A.ajHom σ) ∈ A.T_W_hat W := by
    intro σ hσF
    rcases he₀_disp σ.1 hσF with ⟨b, hbW, hb_eq⟩
    have hde : d • A.e_hat = e₀_hat + A.ι_hat diff := eq_add_of_sub_eq' hdiff_eq
    have hfix_diff : A.ρ_E σ.1 (A.ι_hat diff) = A.ι_hat diff := by
      rw [A.ρ_intertwine]
      have hker : A.ρ_T σ.1 = 1 := σ.2
      rw [hker]; rfl
    have hι_eq : A.ι_hat (d • Multiplicative.toAdd (A.ajHom σ)) = A.ι_hat b := by
      rw [map_nsmul, ← ajHom_spec A σ, smul_sub, ← map_nsmul, hde, map_add, hfix_diff]
      calc (A.ρ_E σ.1 e₀_hat + A.ι_hat diff) - (e₀_hat + A.ι_hat diff)
          = A.ρ_E σ.1 e₀_hat - e₀_hat := by abel
        _ = A.ι_hat b := hb_eq
    have hd_eq : d • Multiplicative.toAdd (A.ajHom σ) = b := A.ι_hat_injective hι_eq
    exact A.T_W_hat_saturated W d hd_pos _ (hd_eq ▸ hbW)
  have h_upper : A.ajImage ≤ A.T_W_hat W := by
    rintro _ ⟨σ, rfl⟩
    have hGF_ne : (A.G_F F).index ≠ 0 := Nat.ne_of_gt (A.G_F_finite_index F)
    rcases (A.G_F F).exists_pow_mem_of_index_ne_zero hGF_ne σ.1 with ⟨k, hk_pos, _, hk_mem⟩
    have hk_in_TW : Multiplicative.toAdd (A.ajHom (σ ^ k)) ∈ A.T_W_hat W :=
      h_in_GF (σ ^ k) hk_mem
    have hpow_eq : Multiplicative.toAdd (A.ajHom (σ ^ k)) = k • Multiplicative.toAdd (A.ajHom σ) := by
      rw [map_pow, toAdd_pow]
    rw [hpow_eq] at hk_in_TW
    exact A.T_W_hat_saturated W k hk_pos _ hk_in_TW
  -- Step 2: Lower inclusion m • (T_W ⊗ ℤ̂) ⊆ A.ajImage via Theorem 1.1(3) openness + sec_Af + galToMotive
  let U_W : Set (A.W_Af W) :=
    A.sec_Af ⁻¹' (A.motive.Γ_inter_U_Af F hF : Set A.motive.U_Af)
  have hUW_open : IsOpen U_W := hT11.part3_unipotent_open.preimage A.sec_Af_cont
  have h0UW : (0 : A.W_Af W) ∈ U_W := by
    change A.sec_Af 0 ∈ A.motive.Γ_inter_U_Af F hF
    rw [A.sec_Af_zero]
    exact (A.motive.Γ_inter_U_Af F hF).one_mem
  rcases A.W_Af_nhds_contains_multiple W U_W hUW_open h0UW with ⟨m, hm_pos, hm_sub⟩
  have h_lower : ∀ w ∈ A.T_W_hat W, m • w ∈ A.ajImage := by
    intro w hw
    let u : A.motive.U_Af := A.sec_Af (A.embed_W_Af W (m • ⟨w, hw⟩))
    have hu_mem : u ∈ A.motive.Γ_inter_U_Af F hF := hm_sub ⟨w, hw⟩
    have hιu_mem : A.motive.ι_U u ∈ A.motive.Γ F hF := hu_mem
    rcases A.galToMotive_surj F hF ⟨A.motive.ι_U u, hιu_mem⟩ with ⟨σ, hσ_eq⟩
    have hgal_eq : (A.galToMotive F hF σ : A.motive.G_Af) = A.motive.ι_U u :=
      congrArg Subtype.val hσ_eq
    have hσL : σ.1 ∈ A.G_L := A.galToMotive_unipotent_fixes_T F hF σ u hgal_eq
    let t : A.T_hat := Multiplicative.toAdd (A.ajHom ⟨σ.1, hσL⟩)
    have ht_aj : t ∈ A.ajImage := ⟨⟨σ.1, hσL⟩, rfl⟩
    have ht_TW : t ∈ A.T_W_hat W := h_upper ht_aj
    have hdisp : A.ρ_E σ.1 A.e_hat - A.e_hat = A.ι_hat t := ajHom_spec A ⟨σ.1, hσL⟩
    have hemb_eq : A.embed_W_Af W ⟨t, ht_TW⟩ = A.embed_W_Af W (m • ⟨w, hw⟩) := by
      rw [A.galToMotive_unipotent_disp F hF σ u hgal_eq t ht_TW hdisp]
      exact A.tau_sec (A.embed_W_Af W (m • ⟨w, hw⟩))
    have hsub_eq : (⟨t, ht_TW⟩ : A.T_W_hat W) = m • ⟨w, hw⟩ :=
      A.embed_W_Af_injective W hemb_eq
    have hval_eq : t = m • w := congrArg Subtype.val hsub_eq
    rwa [← hval_eq]
  -- Step 3: Openness in W(𝔸_f)
  have h_open : IsOpen (A.embed_W_Af W '' {w : A.T_W_hat W | (w : A.T_hat) ∈ A.ajImage}) :=
    A.embed_W_Af_open_of_multiple W A.ajImage h_upper m hm_pos h_lower
  exact ⟨W, hW_supp, hW_min, m, hm_pos, h_lower, h_upper, h_open⟩

/-! ### 3. Theorem 4.1(b): Common-target relations and independence modulo coprime `n` -/

/-- Helper: integer-to-rational cast on `Fin r → ℤ`. -/
def castIntToRat {r : ℕ} (v : Fin r → ℤ) : Fin r → ℚ := fun i => (v i : ℚ)

/-- Helper: clearing denominators of any vector in `W` produces a vector in `saturatedLattice W`. -/
lemma exists_pos_clear_denom_saturated {r : ℕ} (W : Submodule ℚ (Fin r → ℚ))
    (h : Fin r → ℚ) (hh : h ∈ W) :
    ∃ (D : ℕ) (v : saturatedLattice W), 0 < D ∧ (D : ℚ) • h = castIntToRat v.1 := by
  let D : ℕ := ∏ i : Fin r, (h i).den
  have hD_pos : 0 < D :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (h i).den_nz)
  have hdiv : ∀ i : Fin r, ((h i).den : ℕ) ∣ D :=
    fun i => Finset.dvd_prod_of_mem (fun j : Fin r => (h j).den) (Finset.mem_univ i)
  choose q hq using hdiv
  let v : Fin r → ℤ := fun i => (q i : ℤ) * (h i).num
  have hv_eq : (D : ℚ) • h = castIntToRat v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, castIntToRat, v, Int.cast_mul, Int.cast_natCast]
    have hD_i : (D : ℚ) = ((h i).den : ℚ) * (q i : ℚ) := by
      exact_mod_cast hq i
    rw [hD_i, mul_assoc, mul_comm (q i : ℚ), ← mul_assoc, mul_comm ((h i).den : ℚ),
      Rat.mul_den_eq_num, mul_comm]
  have hv_mem : v ∈ saturatedLattice W := by
    change castIntToRat v ∈ W
    rw [← hv_eq]
    exact W.smul_mem (D : ℚ) hh
  exact ⟨D, ⟨v, hv_mem⟩, hD_pos, hv_eq⟩

/-- Theorem 4.1(b) (`thm:cycles`, common-target relations and independence):
In the common-target case `(X_i, r_i) = (X, r)` with common torsion-free lattice `T_0`,
there exists `b ≥ 1` such that for EVERY integer `n ≥ 1` coprime to `b` (including composite `n`),
the kernel of `(ZMod n)^s → H^1(G_L, T_0 / n T_0)` equals the reduction of `D` (`torsionRelationSet`)
modulo `n`; in particular, independence modulo torsion over `ℤ` (`D = {0}`) implies independence
over `ZMod n` for all such `n`. -/
theorem theorem_4_1_b_relations_and_independence_proof {s d₀ : ℕ} (C : CommonTargetSetup s d₀)
    (hThm11 : ∃ (F : C.base.motive.tower.Ext),
      ∀ (F' : C.base.motive.tower.Ext), F ≤ F' →
        ∃ hF' : (∀ p : Nat.Primes,
          C.base.motive.prop12Inputs.PreservesLattice F' p ∧
          C.base.motive.prop12Inputs.ZariskiClosureEqG F' p),
          Theorem11AtField C.base.motive F' hF') :
    ∃ b : ℕ, 0 < b ∧ ∀ (n : ℕ) (hn : 1 ≤ n), Nat.Coprime n b →
      (∀ a : Fin s → ZMod n,
        (∀ σ : C.base.G_L, C.commonTargetCohomologyEval n hn a σ = 1) ↔
          ∃ aZ ∈ C.torsionRelationSet, ∀ i : Fin s, (aZ i : ZMod n) = a i) ∧
      (C.torsionRelationSet = {0} → ∀ a : Fin s → ZMod n,
        (∀ σ : C.base.G_L, C.commonTargetCohomologyEval n hn a σ = 1) → a = 0) := by
  -- Step 1: Apply Theorem 4.1(a) to get smallest support W and multiplier m > 0
  rcases theorem_4_1_a_support_and_image_proof C.base hThm11 with
    ⟨W, hW_supp, hW_min, m, hm_pos, h_lower, h_upper, _⟩
  -- Step 2: Prove torsionRelationSet a ↔ IsSupport (sumProjKernel a) by clearing denominators!
  have htors_iff_supp : ∀ a : Fin s → ℤ,
      a ∈ C.torsionRelationSet ↔ C.base.ext.IsSupport (C.sumProjKernel a) := by
    intro a
    have hiff_split :
        (∃ v : Fin d₀ → ℚ,
          ∑ i : Fin s, (a i : ℚ) • C.griffithsClass i =
            ∑ j : Fin d₀, v j • C.latticeToJ (Pi.single j 1)) ↔
        C.base.ext.IsSupport (C.sumProjKernel a) := by
      convert C.griffiths_rat_split_iff a
      rfl
    rw [← hiff_split]
    -- Helper: latticeToJ t = ∑ j, (t j : ℚ) • latticeToJ (Pi.single j 1)
    have hlat_expand : ∀ t : Fin d₀ → ℤ,
        C.latticeToJ t = ∑ j : Fin d₀, (t j : ℚ) • C.latticeToJ (Pi.single j 1) := by
      intro t
      have ht : t = ∑ j : Fin d₀, t j • Pi.single j (1 : ℤ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [ht]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_zsmul, Int.cast_smul_eq_zsmul ℚ]
    have hsum_cast : ∑ i : Fin s, (a i : ℚ) • C.griffithsClass i =
        ∑ i : Fin s, a i • C.griffithsClass i := by
      refine Finset.sum_congr rfl (fun i _ => Int.cast_smul_eq_zsmul ℚ (a i) _)
    constructor
    · rintro ⟨k, t, hk_pos, hk_eq⟩
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
      refine ⟨fun j => (t j : ℚ) / (k : ℚ), ?_⟩
      rw [hsum_cast]
      have hq : (k : ℚ) • (∑ i : Fin s, a i • C.griffithsClass i) = C.latticeToJ t := by
        rw [← Int.cast_natCast k, Int.cast_smul_eq_zsmul ℚ]
        exact hk_eq
      calc ∑ i : Fin s, a i • C.griffithsClass i
          = (k : ℚ)⁻¹ • ((k : ℚ) • ∑ i : Fin s, a i • C.griffithsClass i) := by
            rw [smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
        _ = (k : ℚ)⁻¹ • C.latticeToJ t := by rw [hq]
        _ = (k : ℚ)⁻¹ • ∑ j : Fin d₀, (t j : ℚ) • C.latticeToJ (Pi.single j 1) := by
            rw [hlat_expand t]
        _ = ∑ j : Fin d₀, ((t j : ℚ) / (k : ℚ)) • C.latticeToJ (Pi.single j 1) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [smul_smul, div_eq_inv_mul]
    · rintro ⟨v, hv_eq⟩
      let k : ℕ := ∏ j : Fin d₀, (v j).den
      have hk_pos : 0 < k :=
        Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (v j).den_nz)
      have hdiv : ∀ j : Fin d₀, (v j).den ∣ k :=
        fun j => Finset.dvd_prod_of_mem (fun j' : Fin d₀ => (v j').den) (Finset.mem_univ j)
      choose q hq using hdiv
      let t : Fin d₀ → ℤ := fun j => (q j : ℤ) * (v j).num
      refine ⟨k, t, hk_pos, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, ← hsum_cast, hv_eq, Finset.smul_sum,
        hlat_expand t]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [smul_smul]
      congr 1
      have hk_j : (k : ℚ) = ((v j).den : ℚ) * (q j : ℚ) := by exact_mod_cast hq j
      simp only [t, Int.cast_mul, Int.cast_natCast]
      rw [hk_j, mul_assoc, mul_comm (q j : ℚ), ← mul_assoc, mul_comm ((v j).den : ℚ),
        Rat.mul_den_eq_num, mul_comm]
  -- Step 3: Prove IsSupport (sumProjKernel a) ↔ W ≤ sumProjKernel a
  have hsupp_iff_le : ∀ a : Fin s → ℤ,
      C.base.ext.IsSupport (C.sumProjKernel a) ↔ W ≤ C.sumProjKernel a := by
    intro a
    constructor
    · exact hW_min (C.sumProjKernel a)
    · intro hWle
      refine ⟨C.common_target_G_equivariant a, ?_⟩
      rcases hW_supp.2 with ⟨e₀, he₀, hfix⟩
      refine ⟨e₀, he₀, fun g => ?_⟩
      rcases hfix g with ⟨w, hwW, hw_eq⟩
      exact ⟨w, hWle hwW, hw_eq⟩
  -- Step 4: Extract finite ℤ-basis bW of saturatedLattice W via Submodule.basisOfPid
  obtain ⟨r_W, bW⟩ := (saturatedLattice W).basisOfPid (Pi.basisFun ℤ (Fin (s * d₀)))
  -- Coordinate equivalence Fin (r_W * d₀) ≃ Fin r_W × Fin d₀
  let idxEquiv : Fin (r_W * d₀) ≃ Fin r_W × Fin d₀ := finProdFinEquiv.symm
  -- Build the ℤ-linear map P : (Fin s → ℤ) →ₗ[ℤ] (Fin (r_W * d₀) → ℤ)
  let P : (Fin s → ℤ) →ₗ[ℤ] (Fin (r_W * d₀) → ℤ) :=
    { toFun := fun a idx =>
        ∑ i : Fin s, a i * (bW (idxEquiv idx).1).1 (C.coordEquiv.symm (i, (idxEquiv idx).2))
      map_add' := fun a₁ a₂ => by
        ext idx
        simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext idx
        simp [Pi.smul_apply, Finset.mul_sum, mul_assoc] }
  -- Prove a ∈ LinearMap.ker P ↔ W ≤ sumProjKernel a ↔ a ∈ torsionRelationSet!
  have hkerP_iff : ∀ a : Fin s → ℤ, a ∈ LinearMap.ker P ↔ a ∈ C.torsionRelationSet := by
    intro a
    rw [htors_iff_supp a, hsupp_iff_le a]
    constructor
    · intro hker h hhW j
      rcases exists_pos_clear_denom_saturated W h hhW with ⟨D, v, hD_pos, hv_eq⟩
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
      -- Expand v in basis bW
      have hv_sum : v = ∑ k : Fin r_W, bW.repr v k • bW k := (bW.sum_repr v).symm
      have hInt_zero : ∑ i : Fin s, a i * v.1 (C.coordEquiv.symm (i, j)) = 0 := by
        have hv1 : ∀ x : Fin (s * d₀), v.1 x = ∑ k : Fin r_W, bW.repr v k * (bW k).1 x := by
          intro x
          have hsub := congrFun (congrArg Subtype.val hv_sum) x
          simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
            smul_eq_mul] using hsub
        simp_rw [hv1, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro k _
        have hPk : P a (idxEquiv.symm (k, j)) = 0 :=
          congrFun (LinearMap.mem_ker.mp hker) (idxEquiv.symm (k, j))
        simp only [P, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply] at hPk
        calc ∑ i : Fin s, a i * (bW.repr v k * (bW k).1 (C.coordEquiv.symm (i, j)))
            = bW.repr v k * ∑ i : Fin s, a i * (bW k).1 (C.coordEquiv.symm (i, j)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hPk, mul_zero]
      have hRat_zero : (D : ℚ) * ∑ i : Fin s, (a i : ℚ) * h (C.coordEquiv.symm (i, j)) = 0 := by
        rw [Finset.mul_sum]
        have hstep : ∀ i : Fin s,
            (D : ℚ) * ((a i : ℚ) * h (C.coordEquiv.symm (i, j))) =
              ((a i * v.1 (C.coordEquiv.symm (i, j)) : ℤ) : ℚ) := by
          intro i
          have hvi := congrFun hv_eq (C.coordEquiv.symm (i, j))
          change (D : ℚ) * h (C.coordEquiv.symm (i, j)) = (v.1 (C.coordEquiv.symm (i, j)) : ℚ) at hvi
          push_cast
          rw [← hvi]
          ring
        simp_rw [hstep, ← Int.cast_sum, hInt_zero, Int.cast_zero]
      exact (mul_eq_zero.mp hRat_zero).resolve_left hD_ne
    · intro hWle
      rw [LinearMap.mem_ker]
      ext idx
      have hk_mem : castIntToRat (bW (idxEquiv idx).1).1 ∈ W := (bW (idxEquiv idx).1).2
      have h0 := hWle hk_mem (idxEquiv idx).2
      have hcast : ((P a idx : ℤ) : ℚ) = 0 := by
        simpa [P, castIntToRat] using h0
      exact Int.cast_eq_zero.mp hcast
  -- Step 5: Apply pid_kernel_mod_coprime_proof P -> b_P > 0, set b = m * b_P!
  rcases pid_kernel_mod_coprime_proof P with ⟨b_P, hb_P_pos, hP_mod⟩
  refine ⟨m * b_P, Nat.mul_pos hm_pos hb_P_pos, fun n hn hcop => ?_⟩
  have hcop_m : Nat.Coprime n m := hcop.coprime_dvd_right (dvd_mul_right m b_P)
  have hcop_P : Nat.Coprime n b_P := hcop.coprime_dvd_right (dvd_mul_left b_P m)
  have hneZero : NeZero n := ⟨by omega⟩
  have hmain : ∀ a : Fin s → ZMod n,
      (∀ σ : C.base.G_L, C.commonTargetCohomologyEval n hn a σ = 1) ↔
        ∃ aZ ∈ C.torsionRelationSet, ∀ i : Fin s, (aZ i : ZMod n) = a i := by
    intro a
    -- First show RHS ↔ P(a) ≡ 0 (mod n) via hP_mod and hkerP_iff
    have hrhs_iff : (∃ aZ ∈ C.torsionRelationSet, ∀ i : Fin s, (aZ i : ZMod n) = a i) ↔
        (∀ idx : Fin (r_W * d₀), ∑ i : Fin s, a i * (P (Pi.single i 1) idx : ZMod n) = 0) := by
      rw [hP_mod n hn hcop_P a]
      simp_rw [hkerP_iff]
    rw [hrhs_iff]
    -- Simplify P (Pi.single i 1) idx = (bW (idxEquiv idx).1).1 (C.coordEquiv.symm (i, (idxEquiv idx).2))
    have hP_single : ∀ (i : Fin s) (idx : Fin (r_W * d₀)),
        P (Pi.single i 1) idx = (bW (idxEquiv idx).1).1 (C.coordEquiv.symm (i, (idxEquiv idx).2)) := by
      intro i idx
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hP_single]
    -- Now prove equivalence between vanishing on G_L and vanishing on all bW k!
    constructor
    · intro hvan idx
      set k := (idxEquiv idx).1
      set j := (idxEquiv idx).2
      rcases C.redMod_TW_surj W n hn (bW k) with ⟨x, hxTW, hx_red⟩
      have hmx_aj : m • x ∈ C.base.ajImage := h_lower x hxTW
      rcases hmx_aj with ⟨σ, hσ_eq⟩
      have hσ_van := hvan σ
      have hadd0 : (fun j' => ∑ i : Fin s,
          a i * C.redMod n hn (Multiplicative.toAdd (C.base.ajHom σ)) i j') = 0 := by
        simpa [CommonTargetSetup.commonTargetCohomologyEval] using congrArg Multiplicative.toAdd hσ_van
      have hj0 := congrFun hadd0 j
      dsimp only at hσ_eq
      rw [hσ_eq, map_nsmul] at hj0
      simp only [Pi.zero_apply, Pi.smul_apply] at hj0
      have hfact : (m : ZMod n) * ∑ i : Fin s, a i * ((bW k).1 (C.coordEquiv.symm (i, j)) : ZMod n) = 0 := by
        rw [Finset.mul_sum]
        have heq : ∀ i : Fin s,
            (m : ZMod n) * (a i * ((bW k).1 (C.coordEquiv.symm (i, j)) : ZMod n)) =
              a i * (m • C.redMod n hn x i j) := by
          intro i
          rw [hx_red i j, nsmul_eq_mul]
          ring
        simp_rw [heq]
        exact hj0
      have hm_unit : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop_m.symm
      exact hm_unit.mul_right_eq_zero.mp hfact
    · intro hbasis σ
      apply Multiplicative.toAdd.injective
      ext j
      change ∑ i : Fin s, a i * C.redMod n hn (Multiplicative.toAdd (C.base.ajHom σ)) i j = 0
      have hσ_TW : Multiplicative.toAdd (C.base.ajHom σ) ∈ C.base.T_W_hat W :=
        h_upper ⟨σ, rfl⟩
      rcases C.redMod_TW_subset W n hn _ hσ_TW with ⟨w, hw_red⟩
      simp_rw [hw_red]
      -- Expand w in basis bW
      have hw_sum : w = ∑ k : Fin r_W, bW.repr w k • bW k := (bW.sum_repr w).symm
      have hw1 : ∀ x : Fin (s * d₀), (w.1 x : ZMod n) =
          ∑ k : Fin r_W, (bW.repr w k : ZMod n) * ((bW k).1 x : ZMod n) := by
        intro x
        have := congrFun (congrArg Subtype.val hw_sum) x
        simp only [Submodule.coe_sum, Finset.sum_apply] at this
        rw [this, Int.cast_sum]
        refine Finset.sum_congr rfl fun k _ => by simp
      simp_rw [hw1, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      have hbk := hbasis (idxEquiv.symm (k, j))
      simp only [Equiv.apply_symm_apply] at hbk
      calc ∑ i : Fin s, a i * ((bW.repr w k : ZMod n) * ((bW k).1 (C.coordEquiv.symm (i, j)) : ZMod n))
          = (bW.repr w k : ZMod n) * ∑ i : Fin s, a i * ((bW k).1 (C.coordEquiv.symm (i, j)) : ZMod n) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hbk, mul_zero]
  refine ⟨hmain, fun hD0 a hvan => ?_⟩
  rcases (hmain a).mp hvan with ⟨aZ, haZ_D, haZ_eq⟩
  rw [hD0, Set.mem_singleton_iff] at haZ_D
  ext i
  rw [← haZ_eq i, haZ_D]
  simp

end MixedMumfordTate
