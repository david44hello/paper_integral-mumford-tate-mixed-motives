-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import MixedMumfordTate.Defs.AdelicTopology

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

namespace MixedMumfordTate

/-- Helper: a subgroup of a topological group containing an open neighborhood of `1` is open. -/
lemma subgroup_isOpen_of_mem_nhds_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (h1 : (H : Set G) ∈ nhds (1 : G)) :
    IsOpen (H : Set G) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have htr : (fun x : G => g⁻¹ * x) ⁻¹' (H : Set G) = (H : Set G) := by
    ext x
    simp [H.mul_mem_cancel_left (H.inv_mem hg)]
  rw [← htr]
  have hcont : ContinuousAt (fun x : G => g⁻¹ * x) g :=
    (continuous_const.mul continuous_id).continuousAt
  rw [ContinuousAt, inv_mul_cancel] at hcont
  exact hcont h1

/-- Coset-permutation factorial power lemma used in Lemma 3.2:
if `K ≤ H` has positive finite index at most `B`, then `x ^ (B!) ∈ K` for every `x ∈ H`. -/
theorem coset_factorial_power_mem_proof {H : Type*} [Group H] (K : Subgroup H) {B : ℕ}
    (hK : HasPositiveBoundedIndex K B) (x : H) :
    x ^ (Nat.factorial B) ∈ K := by
  have hne : K.index ≠ 0 := Nat.ne_of_gt hK.1
  exact K.pow_mem_of_index_ne_zero_of_dvd hne x
    (fun m hpos hle => Nat.dvd_factorial hpos (le_trans hle hK.2))

/-- Exact positive finite index product bound for a homomorphism `π : G →* R` (Theorem 1.1(1)):
if `[R : π(Γ)] ≤ B_R` (positive) and `[ker π : Γ ∩ ker π] ≤ B_U` (positive), then
`0 < [G : Γ] ≤ B_R * B_U`. -/
theorem subgroup_index_product_bound_proof {G R : Type*} [Group G] [Group R]
    (π : G →* R) (Γ : Subgroup G) {B_R B_U : ℕ}
    (hR : HasPositiveBoundedIndex (Γ.map π) B_R)
    (hU : HasPositiveBoundedIndex (Γ.comap π.ker.subtype) B_U) :
    HasPositiveBoundedIndex Γ (B_R * B_U) := by
  set H : Subgroup G := (Γ.map π).comap π with hH_def
  have hle : Γ ≤ H := fun g hg => ⟨g, hg, rfl⟩
  have h_mul : Γ.relIndex H * H.index = Γ.index := Subgroup.relIndex_mul_index hle
  have hR_fin : Finite (R ⧸ (Γ.map π)) := Subgroup.index_ne_zero_iff_finite.mp (Nat.ne_of_gt hR.1)
  -- Injection ψ : G ⧸ H ↪ R ⧸ (Γ.map π) via π gives both Finite (G ⧸ H) and H.index ≤ (Γ.map π).index
  let ψ : G ⧸ H → R ⧸ (Γ.map π) :=
    Quotient.lift (fun g : G => (π g : R ⧸ (Γ.map π))) (by
      intro a b hab
      have hab' : a⁻¹ * b ∈ H := (QuotientGroup.leftRel_apply).mp hab
      apply Quotient.sound
      apply (QuotientGroup.leftRel_apply).mpr
      rw [← map_inv, ← map_mul]
      exact hab')
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b h => ?_) hq
    change (π a : R ⧸ (Γ.map π)) = (π b : R ⧸ (Γ.map π)) at h
    rw [QuotientGroup.eq] at h
    apply Quotient.sound
    apply (QuotientGroup.leftRel_apply).mpr
    rw [hH_def, Subgroup.mem_comap, map_mul, map_inv]
    exact h
  have hH_fin : Finite (G ⧸ H) := Finite.of_injective ψ hψ_inj
  have hH_pos : 0 < H.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_iff_finite.mpr hH_fin)
  have hH_le_R : H.index ≤ (Γ.map π).index := by
    simpa [Subgroup.index] using Nat.card_le_card_of_injective ψ hψ_inj
  -- Surjection φ : π.ker ⧸ K_ker → H ⧸ Γ_H
  have hU_fin : Finite (π.ker ⧸ (Γ.comap π.ker.subtype)) :=
    Subgroup.index_ne_zero_iff_finite.mp (Nat.ne_of_gt hU.1)
  set K_ker : Subgroup π.ker := Γ.comap π.ker.subtype
  set Γ_H : Subgroup H := Γ.subgroupOf H
  let φ : π.ker ⧸ K_ker → H ⧸ Γ_H :=
    Quotient.lift (fun k : π.ker =>
      ((⟨k.1, by
        rw [hH_def, Subgroup.mem_comap, k.2]
        exact (Γ.map π).one_mem⟩ : H) : H ⧸ Γ_H)) (by
      intro a b hab
      have hab' : a⁻¹ * b ∈ K_ker := (QuotientGroup.leftRel_apply).mp hab
      apply Quotient.sound
      exact (QuotientGroup.leftRel_apply).mpr hab')
  have hφ_surj : Function.Surjective φ := by
    intro q
    refine Quotient.inductionOn q (fun h => ?_)
    have hh : π h.1 ∈ Γ.map π := h.2
    rcases hh with ⟨γ, hγ, hπγ⟩
    have hk : h.1 * γ⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπγ, mul_inv_cancel]
    have hkH : h.1 * γ⁻¹ ∈ H := by
      change π (h.1 * γ⁻¹) ∈ Γ.map π
      rw [hk]
      exact (Γ.map π).one_mem
    refine ⟨(⟨h.1 * γ⁻¹, hk⟩ : π.ker), ?_⟩
    change ((⟨h.1 * γ⁻¹, hkH⟩ : H) : H ⧸ Γ_H) = (h : H ⧸ Γ_H)
    rw [QuotientGroup.eq]
    change ((⟨h.1 * γ⁻¹, hkH⟩ : H)⁻¹ * h : H).1 ∈ Γ
    have hval : ((⟨h.1 * γ⁻¹, hkH⟩ : H)⁻¹ * h : H).1 = γ := by
      change (h.1 * γ⁻¹)⁻¹ * h.1 = γ
      group
    rw [hval]
    exact hγ
  have hRel_fin : Finite (H ⧸ Γ_H) := Finite.of_surjective φ hφ_surj
  have hRel_pos : 0 < Γ.relIndex H := by
    change 0 < Γ_H.index
    exact Nat.pos_of_ne_zero (Subgroup.index_ne_zero_iff_finite.mpr hRel_fin)
  have hRel_le_U : Γ.relIndex H ≤ K_ker.index := by
    change Γ_H.index ≤ K_ker.index
    simpa [Subgroup.index] using Nat.card_le_card_of_surjective φ hφ_surj
  refine ⟨?_, ?_⟩
  · rw [← h_mul]
    exact Nat.mul_pos hRel_pos hH_pos
  · rw [← h_mul, mul_comm]
    exact Nat.mul_le_mul (le_trans hH_le_R hR.2) (le_trans hRel_le_U hU.2)

/-- Künneth single-scheme arithmetic lemma used in Theorem 1.1(3) for Gajda–Petersen independence:
given finitely many pairs `(d_i, b_i)`, there exist a single twist `b` and single degree `q > 0`
such that `c_i = b - b_i ≥ 0` and `d_i + c_i ≤ q ≤ d_i + 2 c_i` for every `i`. -/
theorem kunneth_gp_single_scheme_proof {k : ℕ} (d b_init : Fin k → ℤ) :
    ∃ b q : ℤ, 0 < q ∧ ∀ i : Fin k,
      0 ≤ b - b_init i ∧
      d i + (b - b_init i) ≤ q ∧
      q ≤ d i + 2 * (b - b_init i) := by
  by_cases hk : k = 0
  · subst hk
    exact ⟨0, 1, by omega, fun i => Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
    set Bmax : ℤ := Finset.univ.sup' hne b_init
    set Lmax : ℤ := Finset.univ.sup' hne (fun i => d i - b_init i)
    set Rmin : ℤ := Finset.univ.inf' hne (fun i => d i - 2 * b_init i)
    set b : ℤ := max (max Bmax (Lmax - Rmin)) (1 - Lmax)
    have h1 : 1 - Lmax ≤ b := le_max_right _ _
    have hb2 : Bmax ≤ b := le_trans (le_max_left _ _) (le_max_left _ _)
    have hgap : Lmax - Rmin ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
    have hbi_all : ∀ i : Fin k, b_init i ≤ Bmax := fun i => Finset.le_sup' b_init (Finset.mem_univ i)
    have hl_all : ∀ i : Fin k, d i - b_init i ≤ Lmax :=
      fun i => Finset.le_sup' (fun j => d j - b_init j) (Finset.mem_univ i)
    have hr_all : ∀ i : Fin k, Rmin ≤ d i - 2 * b_init i :=
      fun i => Finset.inf'_le (fun j => d j - 2 * b_init j) (Finset.mem_univ i)
    clear_value Bmax Lmax Rmin b
    refine ⟨b, Lmax + b, by omega, fun i => ?_⟩
    have hb1 := hbi_all i
    have hl := hl_all i
    have hr := hr_all i
    omega

/-- Helper: a surjective continuous group homomorphism from a compact topological group to a
Hausdorff topological group is an open map. -/
lemma isOpenMap_of_compact_t2_hom {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (f : G →* H) (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    IsOpenMap f := by
  have hclosed : IsClosedMap f := fun s hs =>
    IsCompact.isClosed (IsCompact.image (IsClosed.isCompact hs) hf_cont)
  intro U hU
  -- f⁻¹(f(U)) = ⋃ k ∈ ker f, (· * k)⁻¹' U is open in G
  have hsat : f ⁻¹' (f '' U) = ⋃ k : f.ker, (fun g : G => g * k.1) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, hfu⟩
      refine ⟨⟨x⁻¹ * u, ?_⟩, ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_inv, hfu, inv_mul_cancel]
      · simpa [mul_assoc] using hu
    · rintro ⟨k, hx⟩
      refine ⟨x * k.1, hx, ?_⟩
      rw [map_mul, k.2, mul_one]
  have hpre_open : IsOpen (f ⁻¹' (f '' U)) := by
    rw [hsat]
    exact isOpen_iUnion (fun k => hU.preimage (continuous_id.mul continuous_const))
  -- Complement (f '' U)ᶜ = f '' (f ⁻¹' (f '' U))ᶜ is closed since f is closed and surjective!
  have hcompl_eq : (f '' U)ᶜ = f '' (f ⁻¹' (f '' U))ᶜ := by
    ext y
    rcases hf_surj y with ⟨x, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_preimage]
    constructor
    · intro hy
      exact ⟨x, hy, rfl⟩
    · rintro ⟨x', hx', hfx⟩
      rwa [← hfx]
  rw [← isClosed_compl_iff, hcompl_eq]
  exact hclosed _ hpre_open.isClosed_compl

/-- Topological group relative-openness and Levi-equivalence lemma used in Theorem 1.1(3):
for a continuous homomorphism `π : G_A →* R_A` into a Hausdorff group `R_A` and a compact
subgroup `Γ ≤ G_A`, if `Γ ∩ ker π` is open in `ker π` then `Γ` is open in `π⁻¹(π Γ)`,
and if `π` is an open map then `Γ` is open in `G_A` iff `π Γ` is open in `R_A`. -/
theorem topological_group_relative_and_full_openness_proof
    {G_A R_A : Type*} [Group G_A] [TopologicalSpace G_A] [IsTopologicalGroup G_A]
    [Group R_A] [TopologicalSpace R_A] [IsTopologicalGroup R_A] [T2Space R_A]
    (π : G_A →* R_A) (hπ_cont : Continuous π) (hπ_open : IsOpenMap π)
    (Γ : Subgroup G_A) (hΓ_comp : IsCompact (Γ : Set G_A))
    (hKer_open : IsOpen ((Γ.comap π.ker.subtype : Subgroup π.ker) : Set π.ker)) :
    IsOpen ((Γ.comap ((Γ.map π).comap π).subtype : Subgroup ((Γ.map π).comap π)) :
      Set ((Γ.map π).comap π)) ∧
    (IsOpen (Γ : Set G_A) ↔ IsOpen ((Γ.map π : Subgroup R_A) : Set R_A)) := by
  set P : Subgroup G_A := (Γ.map π).comap π
  have hrel : IsOpen ((Γ.comap P.subtype : Subgroup P) : Set P) := by
    -- Pick an open U ⊆ G_A with Subtype.val ⁻¹' U = Γ ∩ ker π
    rw [isOpen_induced_iff] at hKer_open
    rcases hKer_open with ⟨U, hU_open, hU_eq⟩
    have h1U : (1 : G_A) ∈ U := by
      have h1 : (1 : π.ker) ∈ (Subtype.val ⁻¹' U : Set π.ker) := by
        rw [hU_eq]
        exact Γ.one_mem
      exact h1
    -- Pick an open neighborhood O of 1 with O * O⁻¹ ⊆ U
    have hmul_cont : Continuous (fun p : G_A × G_A => p.1 * p.2⁻¹) :=
      continuous_fst.mul continuous_snd.inv
    have hpre : IsOpen ((fun p : G_A × G_A => p.1 * p.2⁻¹) ⁻¹' U) := hU_open.preimage hmul_cont
    have h11 : ((1 : G_A), (1 : G_A)) ∈ (fun p : G_A × G_A => p.1 * p.2⁻¹) ⁻¹' U := by
      simpa using h1U
    rcases isOpen_prod_iff.mp hpre 1 1 h11 with ⟨O₁, O₂, hO₁, hO₂, h1O₁, h1O₂, hO_sub⟩
    set O : Set G_A := O₁ ∩ O₂
    have hO_open : IsOpen O := hO₁.inter hO₂
    have h1O : (1 : G_A) ∈ O := ⟨h1O₁, h1O₂⟩
    have hOO : ∀ x ∈ O, ∀ y ∈ O, x * y⁻¹ ∈ U := fun x hx y hy =>
      hO_sub (Set.mk_mem_prod hx.1 hy.2)
    -- The restriction f : Γ →* Γ.map π is continuous, surjective, compact → T2, hence open!
    have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ_comp
    let f : Γ →* (Γ.map π) :=
      { toFun := fun g => ⟨π g.1, ⟨g.1, g.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
    have hf_cont : Continuous f := (hπ_cont.comp continuous_subtype_val).subtype_mk _
    have hf_surj : Function.Surjective f := by
      rintro ⟨r, g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
    have hf_open : IsOpenMap f := isOpenMap_of_compact_t2_hom f hf_cont hf_surj
    -- V = O ∩ Γ is open in Γ, so f '' V is open in Γ.map π
    set V : Set Γ := Subtype.val ⁻¹' O
    have hV_open : IsOpen V := hO_open.preimage continuous_subtype_val
    have hfV_open : IsOpen (f '' V) := hf_open V hV_open
    -- Pull back to P: W = {g : P | g.1 ∈ O ∧ ⟨π g.1, g.2⟩ ∈ f '' V} is open in P
    let πP : P → (Γ.map π) := fun g => ⟨π g.1, g.2⟩
    have hπP_cont : Continuous πP := (hπ_cont.comp continuous_subtype_val).subtype_mk _
    set W : Set P := (Subtype.val ⁻¹' O) ∩ (πP ⁻¹' (f '' V))
    have hW_open : IsOpen W :=
      (hO_open.preimage continuous_subtype_val).inter (hfV_open.preimage hπP_cont)
    have h1W : (1 : P) ∈ W := by
      refine ⟨h1O, ⟨(1 : Γ), h1O, Subtype.ext rfl⟩⟩
    have hW_sub : W ⊆ (Γ.comap P.subtype : Subgroup P) := by
      intro g ⟨hgO, h, hhO, hfh⟩
      have hπeq : π h.1 = π g.1 := congrArg Subtype.val hfh
      have hker : g.1 * h.1⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hπeq, mul_inv_cancel]
      have hUmem : (⟨g.1 * h.1⁻¹, hker⟩ : π.ker) ∈ (Subtype.val ⁻¹' U : Set π.ker) :=
        hOO g.1 hgO h.1 hhO
      rw [hU_eq] at hUmem
      have hgh : g.1 * h.1⁻¹ ∈ Γ := hUmem
      have hgΓ : g.1 ∈ Γ := by
        have := Γ.mul_mem hgh h.2
        simpa [mul_assoc] using this
      exact hgΓ
    exact subgroup_isOpen_of_mem_nhds_one (Γ.comap P.subtype)
      (Filter.mem_of_superset (hW_open.mem_nhds h1W) hW_sub)
  refine ⟨hrel, ?_⟩
  constructor
  · intro hΓ_open
    have himg : (Γ.map π : Set R_A) = π '' (Γ : Set G_A) := rfl
    rw [himg]
    exact hπ_open _ hΓ_open
  · intro hmap_open
    have hP_open : IsOpen (P : Set G_A) := hmap_open.preimage hπ_cont
    have hrel_img : IsOpen (Subtype.val '' ((Γ.comap P.subtype : Subgroup P) : Set P)) :=
      hP_open.isOpenMap_subtype_val _ hrel
    have heq : Subtype.val '' ((Γ.comap P.subtype : Subgroup P) : Set P) = (Γ : Set G_A) := by
      ext x
      simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_comap, Subgroup.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨⟨x, hx, rfl⟩, hx⟩⟩
    rwa [heq] at hrel_img

/-- Squares subgroup in any commutative group. -/
private def squaresSubgroup (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {x | ∃ y : G, y ^ 2 = x}
  mul_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ * y₂, mul_pow y₁ y₂ 2⟩
  one_mem' := ⟨1, one_pow 2⟩
  inv_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨y⁻¹, inv_pow y 2⟩

private lemma index_squares_zmod_eight : (squaresSubgroup (ZMod 8)ˣ).index = 4 := by
  have hsq_bot : squaresSubgroup (ZMod 8)ˣ = ⊥ := by
    ext x
    simp only [Subgroup.mem_bot]
    constructor
    · rintro ⟨y, rfl⟩
      have hsq1 : ∀ u : (ZMod 8)ˣ, u ^ 2 = 1 := by decide
      exact hsq1 y
    · intro hx; rw [hx]; exact (squaresSubgroup (ZMod 8)ˣ).one_mem
  rw [hsq_bot, Subgroup.index_bot, Nat.card_eq_fintype_card]
  decide

private lemma index_squares_zmod_odd_prime (q : ℕ) (hq : Nat.Prime q) (h2 : q ≠ 2) :
    (squaresSubgroup (ZMod q)ˣ).index = 2 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  let sq : (ZMod q)ˣ →* (ZMod q)ˣ :=
    { toFun := fun u => u ^ 2
      map_one' := one_pow 2
      map_mul' := fun a b => mul_pow a b 2 }
  have hrange : squaresSubgroup (ZMod q)ˣ = sq.range := by
    ext x; rfl
  rw [hrange]
  have hker_card : Nat.card sq.ker = 2 := by
    have hset : (sq.ker : Set (ZMod q)ˣ) = {1, -1} := by
      ext u
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff]
      change u ^ 2 = 1 ↔ u = 1 ∨ u = -1
      constructor
      · intro h
        have hval : (u : ZMod q) ^ 2 = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
        rcases sq_eq_one_iff.mp hval with h1 | hm1
        · left; exact Units.ext h1
        · right; exact Units.ext hm1
      · rintro (rfl | rfl) <;> simp
    have hne : (1 : (ZMod q)ˣ) ≠ -1 := by
      intro h
      have hval : (1 : ZMod q) = -1 := congrArg Units.val h
      have h2z : (2 : ZMod q) = 0 := by
        calc (2 : ZMod q) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [← hval]
        _ = 0 := by ring
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
      exact h2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hq.two_le)
    change Nat.card (sq.ker : Set (ZMod q)ˣ) = 2
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hne]
  have h1 : Nat.card sq.range * Nat.card sq.ker = Nat.card (ZMod q)ˣ := by
    have h := Subgroup.card_mul_index sq.ker
    have hq' : Nat.card ((ZMod q)ˣ ⧸ sq.ker) = Nat.card sq.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange sq).toEquiv
    rw [Subgroup.index, hq', mul_comm] at h
    exact h
  have h2' : Nat.card sq.range * sq.range.index = Nat.card (ZMod q)ˣ :=
    Subgroup.card_mul_index sq.range
  have hpos : 0 < Nat.card sq.range := Nat.card_pos
  have heq : Nat.card sq.range * sq.range.index = Nat.card sq.range * 2 := by
    rw [h2', ← h1, hker_card]
  exact Nat.eq_of_mul_eq_mul_left hpos heq

private lemma index_squares_ite_neg {P : Prop} [instDec : Decidable P]
    (A B : Type) [CommGroup A] [CommGroup B] :
    letI : CommGroup (if P then A else B) := by split_ifs <;> infer_instance
    ∀ (H : Subgroup (if P then A else B)),
      (∀ x, x ∈ H ↔ ∃ y : if P then A else B, y ^ 2 = x) → ¬ P →
      H.index = (squaresSubgroup B).index := by
  cases instDec with
  | isTrue h => exact fun _ _ hP => absurd h hP
  | isFalse _ =>
    intro H hH _
    exact congrArg (@Subgroup.index B _) (@Subgroup.ext B _ H (squaresSubgroup B) hH)

/-- Exact local index of squares in `CyclotomicUnitLocal p`: `4` at `p = 2`, `2` at odd primes `p`. -/
lemma cyclotomicSquareLocal_index_two (p : Nat.Primes) (hp : p.1 = 2) :
    (cyclotomicSquareLocal p).index = 4 := by
  rcases p with ⟨pv, hp_prime⟩
  dsimp only at hp
  subst hp
  exact index_squares_zmod_eight

lemma cyclotomicSquareLocal_index_odd (p : Nat.Primes) (hp : p.1 ≠ 2) :
    (cyclotomicSquareLocal p).index = 2 := by
  have : NeZero p.1 := ⟨p.2.ne_zero⟩
  have h1 := index_squares_ite_neg (P := p.1 = 2) (ZMod 8)ˣ (ZMod p.1)ˣ
    (cyclotomicSquareLocal p) (fun _ => Iff.rfl) hp
  exact h1.trans (index_squares_zmod_odd_prime p.1 p.2 hp)

/-- Section 1 squared-cyclotomic caveat (`ℚ(2)`):
The product of local unit squares `∏_p (ℤ_p^×)^2` has exact local index `4` at `p = 2` and
exact local index `2` at every odd prime `p` (uniformly bounded by `4`), yet EVERY subgroup
`H ≤ ∏_p (ℤ_p^×)^2` (covering the actual `ℚ(2)` image over any base field or further finite
extension) has empty interior and is NOT open in `CyclotomicAdeles`. -/
theorem section_1_squared_cyclotomic_not_open_proof :
    (∀ p : Nat.Primes,
      (p.1 = 2 → (cyclotomicSquareLocal p).index = 4) ∧
      (p.1 ≠ 2 → (cyclotomicSquareLocal p).index = 2) ∧
      HasPositiveBoundedIndex (cyclotomicSquareLocal p) 4) ∧
    (∀ H : Subgroup CyclotomicAdeles, H ≤ cyclotomicSquareAdelic →
      interior (H : Set CyclotomicAdeles) = ∅ ∧ ¬ IsOpen (H : Set CyclotomicAdeles)) := by
  have hAopen : ∀ p : Nat.Primes, IsOpen (cyclotomicLocalUnits p : Set (CyclotomicLocalGroup p)) :=
    fun _ => isOpen_discrete _
  have : Fact (∀ p : Nat.Primes, IsOpen (cyclotomicLocalUnits p : Set (CyclotomicLocalGroup p))) :=
    ⟨hAopen⟩
  constructor
  · intro p
    refine ⟨cyclotomicSquareLocal_index_two p, cyclotomicSquareLocal_index_odd p, ?_⟩
    by_cases hp : p.1 = 2
    · rw [HasPositiveBoundedIndex, cyclotomicSquareLocal_index_two p hp]
      omega
    · rw [HasPositiveBoundedIndex, cyclotomicSquareLocal_index_odd p hp]
      omega
  · intro H hH
    have hnot_open : ¬ IsOpen (H : Set CyclotomicAdeles) := by
      intro hOpen
      let ι : (∀ p : Nat.Primes, (cyclotomicLocalUnits p : Set (CyclotomicLocalGroup p))) →
          CyclotomicAdeles :=
        RestrictedProduct.structureMap (fun p => CyclotomicLocalGroup p)
          (fun p => (cyclotomicLocalUnits p : Set (CyclotomicLocalGroup p))) Filter.cofinite
      have hι_cont : Continuous ι := (RestrictedProduct.isOpenEmbedding_structureMap hAopen).continuous
      have hpre_open : IsOpen (ι ⁻¹' (H : Set CyclotomicAdeles)) := hOpen.preimage hι_cont
      let oneTuple : ∀ p : Nat.Primes, (cyclotomicLocalUnits p : Set (CyclotomicLocalGroup p)) :=
        fun p => ⟨1, (cyclotomicLocalUnits p).one_mem⟩
      have hι1 : ι oneTuple = 1 := by
        ext p
        · rfl
        · rfl
      have h1_pre : oneTuple ∈ ι ⁻¹' (H : Set CyclotomicAdeles) := by
        change ι oneTuple ∈ H
        rw [hι1]
        exact H.one_mem
      rw [isOpen_pi_iff] at hpre_open
      rcases hpre_open oneTuple h1_pre with ⟨S, u, hu_open, hsub⟩
      -- Choose an odd prime q ∉ S
      let M : ℕ := max 3 (S.sup (fun p : Nat.Primes => p.1) + 1)
      rcases Nat.exists_infinite_primes M with ⟨q_nat, hq_ge, hq_prime⟩
      let q : Nat.Primes := ⟨q_nat, hq_prime⟩
      have hq_not_S : q ∉ S := by
        intro hqS
        have hle : q.1 ≤ S.sup (fun p : Nat.Primes => p.1) :=
          Finset.le_sup (f := fun p : Nat.Primes => p.1) hqS
        have : S.sup (fun p : Nat.Primes => p.1) + 1 ≤ q.1 := le_trans (le_max_right _ _) hq_ge
        omega
      have hq_odd : q.1 ≠ 2 := by
        have : 3 ≤ q.1 := le_trans (le_max_left _ _) hq_ge
        omega
      have hq_idx : (cyclotomicSquareLocal q).index = 2 := cyclotomicSquareLocal_index_odd q hq_odd
      have hne_top : cyclotomicSquareLocal q ≠ ⊤ := by
        intro htop
        rw [htop, Subgroup.index_top] at hq_idx
        omega
      have hex : ∃ v : CyclotomicUnitLocal q, v ∉ cyclotomicSquareLocal q := by
        by_contra hall
        push Not at hall
        apply hne_top
        ext v
        simp [hall v]
      rcases hex with ⟨v, hv⟩
      classical
      let y : ∀ p : Nat.Primes, (cyclotomicLocalUnits p : Set (CyclotomicLocalGroup p)) :=
        fun p => if h : p = q then ⟨(1, h ▸ v), rfl⟩ else oneTuple p
      have hy_mem : y ∈ Set.pi (S : Set Nat.Primes) u := by
        intro p hpS
        have hpq : p ≠ q := fun h => hq_not_S (h ▸ hpS)
        have hyp : y p = oneTuple p := by simp [y, hpq]
        rw [hyp]
        exact (hu_open p hpS).2
      have hyH : ι y ∈ H := hsub hy_mem
      have hySq := hH hyH q
      have hyq : (ι y q).2 = v := by
        change (y q).1.2 = v
        simp [y]
      rw [hyq] at hySq
      exact hv hySq.2
    refine ⟨?_, hnot_open⟩
    by_contra hne
    rw [Set.eq_empty_iff_forall_notMem] at hne
    push Not at hne
    rcases hne with ⟨x, hx⟩
    have hxH : x ∈ H := interior_subset hx
    have hOpen : IsOpen (H : Set CyclotomicAdeles) := by
      have hnhds : (H : Set CyclotomicAdeles) ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
      have h1 : (H : Set CyclotomicAdeles) ∈ nhds (1 : CyclotomicAdeles) := by
        have htr : (fun g => x * g) ⁻¹' (H : Set CyclotomicAdeles) = (H : Set CyclotomicAdeles) := by
          ext g
          simp [H.mul_mem_cancel_left hxH]
        rw [← htr]
        have hcont : ContinuousAt (fun g => x * g) 1 := (continuous_const.mul continuous_id).continuousAt
        rw [ContinuousAt, mul_one] at hcont
        exact hcont hnhds
      exact subgroup_isOpen_of_mem_nhds_one H h1
    exact hnot_open hOpen

/-- Open-surjection transfer of squared-cyclotomic non-openness (requires no `IsTopologicalGroup`
on `G_A`!): for ANY group `G_A` with a topology and an open homomorphism
`red : G_A →* CyclotomicAdeles`, any subgroup `H ≤ G_A` with `H.map red ≤ cyclotomicSquareAdelic`
has empty interior and is NOT open in `G_A`. -/
theorem open_surjection_not_open_of_image_le_squares_proof
    {G_A : Type*} [Group G_A] [TopologicalSpace G_A]
    (red : G_A →* CyclotomicAdeles) (hred_open : IsOpenMap red)
    (H : Subgroup G_A) (hH : H.map red ≤ cyclotomicSquareAdelic) :
    interior (H : Set G_A) = ∅ ∧ ¬ IsOpen (H : Set G_A) := by
  have hint_empty : interior (H : Set G_A) = ∅ := by
    have hopen_img : IsOpen (red '' interior (H : Set G_A)) := hred_open _ isOpen_interior
    have hsub_img : red '' interior (H : Set G_A) ⊆ (H.map red : Set CyclotomicAdeles) :=
      Set.image_mono interior_subset
    have hsub_int : red '' interior (H : Set G_A) ⊆ interior (H.map red : Set CyclotomicAdeles) :=
      interior_maximal hsub_img hopen_img
    have hempty := (section_1_squared_cyclotomic_not_open_proof.2 (H.map red) hH).1
    rw [hempty, Set.subset_empty_iff, Set.image_eq_empty] at hsub_int
    exact hsub_int
  refine ⟨hint_empty, ?_⟩
  intro hOpen
  have h1 : (1 : G_A) ∈ interior (H : Set G_A) := by
    rw [hOpen.interior_eq]
    exact H.one_mem
  rw [hint_empty] at h1
  exact h1

/-- Combined squared-cyclotomic caveat (`section_1_squared_cyclotomic_not_open`) with all 3 parts. -/
theorem section_1_squared_cyclotomic_not_open_full :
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
  ⟨section_1_squared_cyclotomic_not_open_proof.1,
   section_1_squared_cyclotomic_not_open_proof.2,
   fun red hred H hH => open_surjection_not_open_of_image_le_squares_proof red hred H hH⟩

/-- Good-prime torsor/Lang + smooth-lifting index bound for Lemma 3.1:
given `f_Z : P_Z →* R_Z`, reductions `red_P : P_Z →* P_F` and `red_R : R_Z →* R_F`,
`f_F : P_F →* R_F` commuting with reductions, smooth lifting on fibers (any `r ∈ R_Z` whose
reduction lies in `f_F.range` lies in `f_Z.range`), and an injection of cosets `R_F ⧸ f_F.range`
into a finite set of cardinality at most `b > 0` (the Frobenius torsor classes bounded by
`|N / N⁰| = b` via Lang's theorem on twisted `N⁰`), we obtain `HasPositiveBoundedIndex f_Z.range b`. -/
theorem lang_torsor_coset_index_bound_proof
    {P_Z R_Z P_F R_F T : Type*}
    [Group P_Z] [Group R_Z] [Group P_F] [Group R_F] [Fintype T]
    (f_Z : P_Z →* R_Z) (f_F : P_F →* R_F) (red_R : R_Z →* R_F)
    (h_smooth_lift : ∀ r : R_Z, red_R r ∈ f_F.range → r ∈ f_Z.range)
    (h_comm : ∀ p : P_Z, red_R (f_Z p) ∈ f_F.range)
    (torsorMap : R_F ⧸ f_F.range → T)
    (htorsor_inj : Function.Injective torsorMap)
    {b : ℕ} (hb : Fintype.card T ≤ b) :
    HasPositiveBoundedIndex f_Z.range b := by
  have hfin_RF : Finite (R_F ⧸ f_F.range) := Finite.of_injective torsorMap htorsor_inj
  have hcard_RF : Nat.card (R_F ⧸ f_F.range) ≤ b := by
    calc Nat.card (R_F ⧸ f_F.range)
        ≤ Nat.card T := Nat.card_le_card_of_injective torsorMap htorsor_inj
      _ = Fintype.card T := Nat.card_eq_fintype_card
      _ ≤ b := hb
  have hcomap : f_Z.range = f_F.range.comap red_R := by
    ext r
    simp only [Subgroup.mem_comap]
    constructor
    · rintro ⟨p, rfl⟩
      exact h_comm p
    · exact h_smooth_lift r
  rw [hcomap]
  let ψ : R_Z ⧸ (f_F.range.comap red_R) → R_F ⧸ f_F.range :=
    Quotient.lift (fun r : R_Z => (red_R r : R_F ⧸ f_F.range)) (by
      intro x y hxy
      have hxy' : x⁻¹ * y ∈ f_F.range.comap red_R := (QuotientGroup.leftRel_apply).mp hxy
      apply Quotient.sound
      apply (QuotientGroup.leftRel_apply).mpr
      rw [← map_inv, ← map_mul]
      exact hxy')
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y h => ?_) hq
    change (red_R x : R_F ⧸ f_F.range) = (red_R y : R_F ⧸ f_F.range) at h
    rw [QuotientGroup.eq] at h
    apply Quotient.sound
    apply (QuotientGroup.leftRel_apply).mpr
    rw [Subgroup.mem_comap, map_mul, map_inv]
    exact h
  have hfin_RZ : Finite (R_Z ⧸ (f_F.range.comap red_R)) := Finite.of_injective ψ hψ_inj
  refine ⟨Nat.pos_of_ne_zero (Subgroup.index_ne_zero_iff_finite.mpr hfin_RZ), ?_⟩
  have hle : (f_F.range.comap red_R).index ≤ f_F.range.index := by
    simpa [Subgroup.index] using Nat.card_le_card_of_injective ψ hψ_inj
  exact le_trans hle hcard_RF

/-- Gajda–Petersen ambient-to-subquotient descent (Theorem 1.1(3)):
given an ambient adelic Galois image `Γ_amb ≤ FiniteAdeles A_Q A_Z` that equals the full product
of its local images `Γ_amb_p`, and componentwise homomorphisms `sq_p : A_Q p →* G_Q p` mapping
`A_Z p` into `G_Z p` such that `sq_Af '' Γ_amb ≤ Γ_M` and each local projection `Γ_M_p` is
covered by `sq_p '' (Γ_amb_p ∩ A_Z p)` (with integral preimages when `x_p ∈ G_Z p`),
the subquotient adelic image `Γ_M` also equals the product of its local images on integral elements. -/
theorem gp_subquotient_descent_proof
    {A_Q G_Q : Nat.Primes → Type*}
    [∀ p, Group (A_Q p)] [∀ p, Group (G_Q p)]
    {A_Z : ∀ p, Subgroup (A_Q p)} {G_Z : ∀ p, Subgroup (G_Q p)}
    (sq_loc : ∀ p : Nat.Primes, A_Q p →* G_Q p)
    (hsq_Z : ∀ p {a : A_Q p}, a ∈ A_Z p → sq_loc p a ∈ G_Z p)
    (Γ_amb : Subgroup (FiniteAdeles A_Q A_Z))
    (Γ_M : Subgroup (FiniteAdeles G_Q G_Z))
    (h_prod : ∀ y : FiniteAdeles A_Q A_Z,
      (∀ p : Nat.Primes, y p ∈ Γ_amb.map (RestrictedProduct.evalMonoidHom A_Q p)) → y ∈ Γ_amb)
    (h_compat : ∀ y ∈ Γ_amb,
      RestrictedProduct.mapAlongMonoidHom (R₁ := A_Q) (R₂ := G_Q)
        (B₁ := A_Z) (B₂ := G_Z) (𝓕₁ := Filter.cofinite) (𝓕₂ := Filter.cofinite)
        id Filter.tendsto_id sq_loc (Filter.Eventually.of_forall (fun p _ ha => hsq_Z p ha)) y ∈ Γ_M)
    (h_surj_loc : ∀ (p : Nat.Primes) (g : G_Q p),
      g ∈ Γ_M.map (RestrictedProduct.evalMonoidHom G_Q p) →
      ∃ a ∈ Γ_amb.map (RestrictedProduct.evalMonoidHom A_Q p),
        a ∈ A_Z p ∧ sq_loc p a = g) :
    ∀ x : FiniteAdeles G_Q G_Z,
      (∀ p : Nat.Primes, x p ∈ Γ_M.map (RestrictedProduct.evalMonoidHom G_Q p)) → x ∈ Γ_M := by
  intro x hx
  choose y hy_mem hy_Z hsq_y using fun p => h_surj_loc p (x p) (hx p)
  let y_Af : FiniteAdeles A_Q A_Z :=
    ⟨y, Filter.Eventually.of_forall (fun p => hy_Z p)⟩
  have hy_Af_mem : y_Af ∈ Γ_amb := h_prod y_Af hy_mem
  have hmap_mem := h_compat y_Af hy_Af_mem
  have heq : RestrictedProduct.mapAlongMonoidHom (R₁ := A_Q) (R₂ := G_Q)
      (B₁ := A_Z) (B₂ := G_Z) (𝓕₁ := Filter.cofinite) (𝓕₂ := Filter.cofinite)
      id Filter.tendsto_id sq_loc
      (Filter.Eventually.of_forall (fun p _ ha => hsq_Z p ha)) y_Af = x := by
    ext p
    exact hsq_y p
  rwa [heq] at hmap_mem

end MixedMumfordTate
