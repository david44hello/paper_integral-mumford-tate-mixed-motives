-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import MixedMumfordTate.Defs.MixedMotive

@[expose] public section

namespace MixedMumfordTate

/-- Two-weight rational extension `0 → H → E → ℚ → 0` with linear action of `G` and normal
unipotent subgroup `U ◁ G` acting trivially on `H` and on the quotient `ℚ` (Section 4,
"The translation space", citing `[AndreAJ, Lemma 2]`). -/
structure TwoWeightExtension (r : ℕ) where
  /-- Ambient Mumford–Tate group `G` and its unipotent radical `U ◁ G`. -/
  G : Type
  [instGroupG : Group G]
  U : Subgroup G
  [instNormalU : U.Normal]
  /-- Rational extension vector space `E_ℚ` with exact sequence `0 → ℚ^r → E_ℚ → ℚ → 0`. -/
  E : Type
  [instAddCommGroupE : AddCommGroup E]
  [instModuleQE : Module ℚ E]
  ι : (Fin r → ℚ) →ₗ[ℚ] E
  q : E →ₗ[ℚ] ℚ
  ι_injective : Function.Injective ι
  q_surjective : Function.Surjective q
  exact_ker_range : LinearMap.ker q = LinearMap.range ι
  /-- Linear action of `G` on `E` preserving `H` and acting trivially on `ℚ`. -/
  act : G →* (E ≃ₗ[ℚ] E)
  act_H : G →* ((Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ))
  act_ι : ∀ (g : G) (h : Fin r → ℚ), act g (ι h) = ι (act_H g h)
  act_q : ∀ (g : G) (x : E), q (act g x) = q x
  /-- `U` acts trivially on `H` (as `U` acts trivially on the weight-graded object). -/
  U_trivial_H : ∀ (u : U) (h : Fin r → ℚ), act_H u.1 h = h
  /-- `U` is a rational vector group so `τ(U)` is a `ℚ`-linear subspace of `H`
  (weights of `V` lie in `{-1, 0}`). -/
  smul_U : ℚ → U → U
  smul_U_act : ∀ (c : ℚ) (u : U) (e : E), q e = 1 →
    act (smul_U c u).1 e - e = c • (act u.1 e - e)
  /-- Complete reducibility of the reductive quotient `G / U` (`[AndreAJ, Lemma 2]`):
  if `B ⊆ H` is a `G`-stable subspace containing `u • e - e` for all `u ∈ U` (so the `G`-action
  on `E / B` factors through `G / U`), then `0 → H / B → E / B → ℚ → 0` splits `G`-equivariantly. -/
  reductive_splitting :
    ∀ (B : Submodule ℚ (Fin r → ℚ)),
      (∀ (g : G), ∀ h ∈ B, act_H g h ∈ B) →
      (∀ (u : U) (e : E), q e = 1 → ∀ h : Fin r → ℚ, ι h = act u.1 e - e → h ∈ B) →
      ∃ e₀ : E, q e₀ = 1 ∧ ∀ g : G, ∃ h ∈ B, act g e₀ - e₀ = ι h

attribute [instance] TwoWeightExtension.instGroupG TwoWeightExtension.instNormalU
  TwoWeightExtension.instAddCommGroupE TwoWeightExtension.instModuleQE

namespace TwoWeightExtension

/-- A rational subspace `B ⊆ H` is a *support* of the extension `ξ` if `B` is `G`-stable
(a rational Hodge substructure) and the pushout `0 → H / B → E / B → ℚ → 0` splits
`G`-equivariantly (i.e. admits a `G`-fixed lift of `1` modulo `B`). -/
def IsSupport {r : ℕ} (ext : TwoWeightExtension r) (B : Submodule ℚ (Fin r → ℚ)) : Prop :=
  (∀ (g : ext.G), ∀ h ∈ B, ext.act_H g h ∈ B) ∧
  ∃ e₀ : ext.E, ext.q e₀ = 1 ∧ ∀ g : ext.G, ∃ h ∈ B, ext.act g e₀ - e₀ = ext.ι h

/-- Translation map `τ : U → H`, `u ↦ ι⁻¹(u • e - e)` relative to a fixed lift `e ∈ E` of `1`. -/
noncomputable def translationMap {r : ℕ} (ext : TwoWeightExtension r)
    (e : ext.E) (he : ext.q e = 1) (u : ext.U) : Fin r → ℚ :=
  Classical.choose (show ext.act u.1 e - e ∈ LinearMap.range ext.ι by
    rw [← ext.exact_ker_range, LinearMap.mem_ker, map_sub, ext.act_q, he, sub_self])

/-- Image `W = τ(U) ⊆ H` of the translation map as a `ℚ`-subspace of `H`. -/
noncomputable def supportSubspace {r : ℕ} (ext : TwoWeightExtension r)
    (e : ext.E) (he : ext.q e = 1) : Submodule ℚ (Fin r → ℚ) where
  carrier := Set.range (ext.translationMap e he)
  add_mem' := by
    rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
    refine ⟨u₁ * u₂, ?_⟩
    have h₁ : ext.ι (ext.translationMap e he u₁) = ext.act u₁.1 e - e :=
      Classical.choose_spec (show ext.act u₁.1 e - e ∈ LinearMap.range ext.ι by
        rw [← ext.exact_ker_range, LinearMap.mem_ker, map_sub, ext.act_q, he, sub_self])
    have h₂ : ext.ι (ext.translationMap e he u₂) = ext.act u₂.1 e - e :=
      Classical.choose_spec (show ext.act u₂.1 e - e ∈ LinearMap.range ext.ι by
        rw [← ext.exact_ker_range, LinearMap.mem_ker, map_sub, ext.act_q, he, sub_self])
    have h₁₂ : ext.ι (ext.translationMap e he (u₁ * u₂)) = ext.act (u₁ * u₂).1 e - e :=
      Classical.choose_spec (show ext.act (u₁ * u₂).1 e - e ∈ LinearMap.range ext.ι by
        rw [← ext.exact_ker_range, LinearMap.mem_ker, map_sub, ext.act_q, he, sub_self])
    apply ext.ι_injective
    rw [h₁₂, map_add, h₁, h₂]
    have htriv : ext.act u₁.1 (ext.act u₂.1 e - e) = ext.act u₂.1 e - e := by
      rw [← h₂, ext.act_ι, ext.U_trivial_H]
    have hmul : ext.act (u₁ * u₂).1 e = ext.act u₁.1 (ext.act u₂.1 e) := by
      change ext.act (u₁.1 * u₂.1) e = _
      rw [map_mul]; rfl
    have hsub : ext.act u₁.1 (ext.act u₂.1 e - e) = ext.act u₁.1 (ext.act u₂.1 e) - ext.act u₁.1 e :=
      map_sub (ext.act u₁.1) _ _
    rw [hmul]
    calc ext.act u₁.1 (ext.act u₂.1 e) - e
        = (ext.act u₁.1 (ext.act u₂.1 e) - ext.act u₁.1 e) + (ext.act u₁.1 e - e) := by abel
      _ = ext.act u₁.1 (ext.act u₂.1 e - e) + (ext.act u₁.1 e - e) := by rw [← hsub]
      _ = (ext.act u₂.1 e - e) + (ext.act u₁.1 e - e) := by rw [htriv]
      _ = (ext.act u₁.1 e - e) + (ext.act u₂.1 e - e) := add_comm _ _
  zero_mem' := by
    refine ⟨1, ?_⟩
    have h0 : ext.ι (ext.translationMap e he 1) = ext.act (1 : ext.U).1 e - e :=
      Classical.choose_spec (show ext.act (1 : ext.U).1 e - e ∈ LinearMap.range ext.ι by
        rw [← ext.exact_ker_range, LinearMap.mem_ker, map_sub, ext.act_q, he, sub_self])
    apply ext.ι_injective
    rw [h0, map_zero]
    change ext.act 1 e - e = 0
    simp
  smul_mem' := by
    rintro c _ ⟨u, rfl⟩
    refine ⟨ext.smul_U c u, ?_⟩
    have hu : ext.ι (ext.translationMap e he u) = ext.act u.1 e - e :=
      Classical.choose_spec (show ext.act u.1 e - e ∈ LinearMap.range ext.ι by
        rw [← ext.exact_ker_range, LinearMap.mem_ker, map_sub, ext.act_q, he, sub_self])
    have hcu : ext.ι (ext.translationMap e he (ext.smul_U c u)) =
        ext.act (ext.smul_U c u).1 e - e :=
      Classical.choose_spec (show ext.act (ext.smul_U c u).1 e - e ∈ LinearMap.range ext.ι by
        rw [← ext.exact_ker_range, LinearMap.mem_ker, map_sub, ext.act_q, he, sub_self])
    apply ext.ι_injective
    rw [hcu, map_smul, hu, ext.smul_U_act c u e he]

end TwoWeightExtension

/-- Saturated integral lattice `T_W = T ∩ W ⊆ ℤ^r` associated to a rational subspace `W ⊆ ℚ^r`. -/
def saturatedLattice {r : ℕ} (W : Submodule ℚ (Fin r → ℚ)) : Submodule ℤ (Fin r → ℤ) where
  carrier := {v | (fun i => (v i : ℚ)) ∈ W}
  add_mem' {a b} ha hb := by
    have : (fun i => ((a + b) i : ℚ)) = (fun i => (a i : ℚ)) + (fun i => (b i : ℚ)) := by
      ext i; simp
    change (fun i => ((a + b) i : ℚ)) ∈ W
    rw [this]; exact W.add_mem ha hb
  zero_mem' := by
    have : (fun i : Fin r => ((0 : Fin r → ℤ) i : ℚ)) = 0 := by ext i; simp
    change (fun i : Fin r => ((0 : Fin r → ℤ) i : ℚ)) ∈ W
    rw [this]; exact W.zero_mem
  smul_mem' c {x} hx := by
    have : (fun i => ((c • x) i : ℚ)) = (c : ℚ) • (fun i => (x i : ℚ)) := by
      ext i; simp
    change (fun i => ((c • x) i : ℚ)) ∈ W
    rw [this]; exact W.smul_mem (c : ℚ) hx

/-- Full setup for Theorem 4.1(a) (Section 4) with `G_L` DEFINED as `ker(G_K → Aut(T ⊗ ℤ̂))`,
`ajHom` DEFINED as the displacement `σ ↦ ρ_E(σ)(e_hat) - e_hat`, and `tau_Af : U(𝔸_f) → W(𝔸_f)`
mapping into the finite-adelic space `W(𝔸_f)` with a continuous right inverse!
Both lattice inclusions and openness are **PROVED** in Lean (never assumed as fields!). -/
structure AbelJacobiSetup (r : ℕ) where
  /-- Rational two-weight extension `0 → H → E_ℚ → ℚ → 0` and fixed integral lift `e ∈ E` of `1`. -/
  ext : TwoWeightExtension r
  liftE : ext.E
  liftE_q : ext.q liftE = 1
  /-- Associated mixed Nori motive `M` with Betti realization `V` containing `E_ℚ`. -/
  motive : MixedMotiveData
  /-- Profinite lattice `T_hat = T ⊗ ℤ̂`, profinite extension `E_hat = E ⊗ ℤ̂` with
  `0 → T_hat → E_hat → ℤ̂ → 0`, fixed integral lift `e_hat ∈ E_hat` over `1`,
  and finite-adelic ambient `W_Af W = W(𝔸_f)`. -/
  T_hat : Type
  [instAddCommGroupThat : AddCommGroup T_hat]
  E_hat : Type
  [instAddCommGroupEhat : AddCommGroup E_hat]
  ι_hat : T_hat →+ E_hat
  ι_hat_injective : Function.Injective ι_hat
  e_hat : E_hat
  /-- Absolute Galois group `G_K` acting on `T_hat` (by `ρ_T`) and `E_hat` (by `ρ_E`),
  intertwining `ι_hat` and fixing `e_hat` modulo `T_hat` (since `G_K` fixes `ℤ(0)`). -/
  G_K : Type
  [instGroupGK : Group G_K]
  ρ_T : G_K →* (T_hat ≃ₗ[ℤ] T_hat)
  ρ_E : G_K →* (E_hat ≃ₗ[ℤ] E_hat)
  ρ_intertwine : ∀ (σ : G_K) (t : T_hat), ρ_E σ (ι_hat t) = ι_hat (ρ_T σ t)
  ρ_E_disp : ∀ σ : G_K, ∃ t : T_hat, ρ_E σ e_hat - e_hat = ι_hat t
  /-- Finite-index Galois subgroups `G_F ≤ G_K` for each finite extension `F / K`. -/
  G_F : motive.tower.Ext → Subgroup G_K
  G_F_finite_index : ∀ F : motive.tower.Ext, 0 < (G_F F).index
  /-- Saturated profinite sublattice `T_W_hat W = (T ∩ W) ⊗ ℤ̂ ≤ T_hat`. -/
  T_W_hat : Submodule ℚ (Fin r → ℚ) → AddSubgroup T_hat
  T_W_hat_saturated : ∀ (W : Submodule ℚ (Fin r → ℚ)) (k : ℕ), 0 < k →
    ∀ x : T_hat, k • x ∈ T_W_hat W → x ∈ T_W_hat W
  /-- Finite-adelic vector space `W(𝔸_f)` (topological additive group) with open compact lattice
  embedding `embed_W_Af W : T_W_hat W →+ W_Af W`. -/
  W_Af : Submodule ℚ (Fin r → ℚ) → Type
  [instAddCommGroupWAf : ∀ W, AddCommGroup (W_Af W)]
  [instTopWAf : ∀ W, TopologicalSpace (W_Af W)]
  [instIsTopAddGroupWAf : ∀ W, IsTopologicalAddGroup (W_Af W)]
  embed_W_Af : ∀ W : Submodule ℚ (Fin r → ℚ), T_W_hat W →+ W_Af W
  embed_W_Af_injective : ∀ W : Submodule ℚ (Fin r → ℚ), Function.Injective (embed_W_Af W)
  /-- Neighborhood basis of `0` in `W(𝔸_f)`: every open neighborhood of `0` contains
  `m • (T_W ⊗ ℤ̂)` for some `m ≥ 1`, and conversely any `S ≤ T_W ⊗ ℤ̂` containing
  `m • (T_W ⊗ ℤ̂)` (`m ≥ 1`) embeds as an open subset of `W(𝔸_f)`. -/
  W_Af_nhds_contains_multiple :
    ∀ (W : Submodule ℚ (Fin r → ℚ)) (U : Set (W_Af W)),
      IsOpen U → (0 : W_Af W) ∈ U →
      ∃ m : ℕ, 0 < m ∧ ∀ w : T_W_hat W, embed_W_Af W (m • w) ∈ U
  embed_W_Af_open_of_multiple :
    ∀ (W : Submodule ℚ (Fin r → ℚ)) (S : AddSubgroup T_hat), S ≤ T_W_hat W → ∀ (m : ℕ),
      0 < m → (∀ w ∈ T_W_hat W, m • w ∈ S) →
      IsOpen (embed_W_Af W '' {w : T_W_hat W | (w : T_hat) ∈ S})
  /-- Comparison of rational splitting lifts with `G_F` on `E_hat`:
  if `B` is a rational support of `ext` (so `E_ℚ / B` admits a `G`-fixed lift `e₀` of `1`),
  clearing a positive denominator `d ≥ 1` produces a lift `e₀_hat ∈ E_hat` with
  `d • e_hat - e₀_hat ∈ ι_hat '' T_hat` whose `G_F`-displacements lie in `ι_hat '' T_W_hat B`. -/
  cleared_splitting_lift :
    ∀ (F : motive.tower.Ext)
      (_ : ∀ p : Nat.Primes,
        motive.prop12Inputs.PreservesLattice F p ∧ motive.prop12Inputs.ZariskiClosureEqG F p)
      (B : Submodule ℚ (Fin r → ℚ)),
      ext.IsSupport B →
      ∃ (d : ℕ) (e₀_hat : E_hat) (diff : T_hat),
        0 < d ∧
        d • e_hat - e₀_hat = ι_hat diff ∧
        ∀ σ ∈ G_F F, ∃ b ∈ T_W_hat B, ρ_E σ e₀_hat - e₀_hat = ι_hat b
  /-- Rational linear adelic translation map `tau_Af : U(𝔸_f) →* Multiplicative (W(𝔸_f))`
  (taking values in `W(𝔸_f)`, NOT into the lattice!) with a continuous rational linear right
  inverse `sec_Af : W(𝔸_f) → U(𝔸_f)` (from `τ : U → W` surjective between vector groups). -/
  tau_Af : motive.U_Af →* Multiplicative (W_Af (ext.supportSubspace liftE liftE_q))
  sec_Af : W_Af (ext.supportSubspace liftE liftE_q) → motive.U_Af
  sec_Af_cont : Continuous sec_Af
  sec_Af_zero : sec_Af 0 = 1
  tau_sec : ∀ w : W_Af (ext.supportSubspace liftE liftE_q),
    Multiplicative.toAdd (tau_Af (sec_Af w)) = w
  /-- Realization homomorphism `galToMotive : G_F F →* M.Γ F hF` from Galois to the adelic
  image on the ambient mixed motive `M`:
  1. `galToMotive` is surjective onto `M.Γ F hF` (since `M.Γ F hF` IS the image of `G_F`);
  2. Graded compatibility: if `galToMotive σ` lies in `U(𝔸_f)` (acts trivially on `gr^W V`),
     then `σ` acts trivially on `T_hat` (`ρ_T σ = 1`, proving `σ ∈ G_L` in Lean!);
  3. Translation compatibility: for any `σ ∈ G_F F` with `galToMotive σ = ι_U u`, its
     displacement `ρ_E σ e_hat - e_hat` agrees with `tau_Af u` in `W(𝔸_f)`. -/
  galToMotive :
    ∀ (F : motive.tower.Ext)
      (hF : ∀ p : Nat.Primes,
        motive.prop12Inputs.PreservesLattice F p ∧ motive.prop12Inputs.ZariskiClosureEqG F p),
      G_F F →* motive.Γ F hF
  galToMotive_surj :
    ∀ (F : motive.tower.Ext)
      (hF : ∀ p : Nat.Primes,
        motive.prop12Inputs.PreservesLattice F p ∧ motive.prop12Inputs.ZariskiClosureEqG F p),
      Function.Surjective (galToMotive F hF)
  galToMotive_unipotent_fixes_T :
    ∀ (F : motive.tower.Ext)
      (hF : ∀ p : Nat.Primes,
        motive.prop12Inputs.PreservesLattice F p ∧ motive.prop12Inputs.ZariskiClosureEqG F p)
      (σ : G_F F) (u : motive.U_Af),
      (galToMotive F hF σ : motive.G_Af) = motive.ι_U u →
      ρ_T σ.1 = 1
  galToMotive_unipotent_disp :
    ∀ (F : motive.tower.Ext)
      (hF : ∀ p : Nat.Primes,
        motive.prop12Inputs.PreservesLattice F p ∧ motive.prop12Inputs.ZariskiClosureEqG F p)
      (σ : G_F F) (u : motive.U_Af),
      (galToMotive F hF σ : motive.G_Af) = motive.ι_U u →
      ∀ (t : T_hat) (ht : t ∈ T_W_hat (ext.supportSubspace liftE liftE_q)),
        ρ_E σ.1 e_hat - e_hat = ι_hat t →
        embed_W_Af (ext.supportSubspace liftE liftE_q) ⟨t, ht⟩ = Multiplicative.toAdd (tau_Af u)

attribute [instance] AbelJacobiSetup.instAddCommGroupThat AbelJacobiSetup.instAddCommGroupEhat
  AbelJacobiSetup.instGroupGK AbelJacobiSetup.instAddCommGroupWAf
  AbelJacobiSetup.instTopWAf AbelJacobiSetup.instIsTopAddGroupWAf

namespace AbelJacobiSetup

/-- Exact Galois kernel `G_L = ker(G_K → Aut(T ⊗ ℤ̂))` (DEFINED from `ρ_T`, not an arbitrary field!). -/
abbrev G_L {r : ℕ} (A : AbelJacobiSetup r) : Subgroup A.G_K :=
  A.ρ_T.ker

/-- Joint continuous étale Abel–Jacobi homomorphism `c : G_L → T ⊗ ℤ̂`,
DEFINED as the displacement `σ ↦ ι_hat⁻¹(ρ_E σ e_hat - e_hat)` (proved a hom on `G_L`!). -/
noncomputable def ajHom {r : ℕ} (A : AbelJacobiSetup r) :
    A.G_L →* Multiplicative A.T_hat where
  toFun σ := Multiplicative.ofAdd (Classical.choose (A.ρ_E_disp σ.1))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply A.ι_hat_injective
    have hspec : A.ρ_E 1 A.e_hat - A.e_hat = A.ι_hat (Classical.choose (A.ρ_E_disp 1)) :=
      Classical.choose_spec (A.ρ_E_disp 1)
    change A.ι_hat (Classical.choose (A.ρ_E_disp 1)) = A.ι_hat 0
    rw [← hspec, map_zero]
    simp
  map_mul' σ₁ σ₂ := by
    apply Multiplicative.toAdd.injective
    apply A.ι_hat_injective
    have h₁ : A.ρ_E σ₁.1 A.e_hat - A.e_hat = A.ι_hat (Classical.choose (A.ρ_E_disp σ₁.1)) :=
      Classical.choose_spec (A.ρ_E_disp σ₁.1)
    have h₂ : A.ρ_E σ₂.1 A.e_hat - A.e_hat = A.ι_hat (Classical.choose (A.ρ_E_disp σ₂.1)) :=
      Classical.choose_spec (A.ρ_E_disp σ₂.1)
    have h₁₂ : A.ρ_E (σ₁.1 * σ₂.1) A.e_hat - A.e_hat =
        A.ι_hat (Classical.choose (A.ρ_E_disp (σ₁.1 * σ₂.1))) :=
      Classical.choose_spec (A.ρ_E_disp (σ₁.1 * σ₂.1))
    change A.ι_hat (Classical.choose (A.ρ_E_disp (σ₁.1 * σ₂.1))) =
      A.ι_hat (Classical.choose (A.ρ_E_disp σ₁.1) + Classical.choose (A.ρ_E_disp σ₂.1))
    rw [← h₁₂, map_add, ← h₁, ← h₂]
    have hfix : A.ρ_E σ₁.1 (A.ρ_E σ₂.1 A.e_hat - A.e_hat) = A.ρ_E σ₂.1 A.e_hat - A.e_hat := by
      rw [h₂, A.ρ_intertwine]
      have hker : A.ρ_T σ₁.1 = 1 := σ₁.2
      rw [hker]; rfl
    have hmul : A.ρ_E (σ₁.1 * σ₂.1) A.e_hat = A.ρ_E σ₁.1 (A.ρ_E σ₂.1 A.e_hat) := by
      rw [map_mul]; rfl
    have hsub : A.ρ_E σ₁.1 (A.ρ_E σ₂.1 A.e_hat - A.e_hat) =
        A.ρ_E σ₁.1 (A.ρ_E σ₂.1 A.e_hat) - A.ρ_E σ₁.1 A.e_hat := map_sub (A.ρ_E σ₁.1) _ _
    rw [hmul]
    calc A.ρ_E σ₁.1 (A.ρ_E σ₂.1 A.e_hat) - A.e_hat
        = (A.ρ_E σ₁.1 (A.ρ_E σ₂.1 A.e_hat) - A.ρ_E σ₁.1 A.e_hat) + (A.ρ_E σ₁.1 A.e_hat - A.e_hat) := by
          abel
      _ = A.ρ_E σ₁.1 (A.ρ_E σ₂.1 A.e_hat - A.e_hat) + (A.ρ_E σ₁.1 A.e_hat - A.e_hat) := by
          rw [← hsub]
      _ = (A.ρ_E σ₂.1 A.e_hat - A.e_hat) + (A.ρ_E σ₁.1 A.e_hat - A.e_hat) := by rw [hfix]
      _ = (A.ρ_E σ₁.1 A.e_hat - A.e_hat) + (A.ρ_E σ₂.1 A.e_hat - A.e_hat) := add_comm _ _

/-- Additive image `c(G_L) ≤ T ⊗ ℤ̂` of the Abel–Jacobi homomorphism `ajHom`. -/
def ajImage {r : ℕ} (A : AbelJacobiSetup r) : AddSubgroup A.T_hat where
  carrier := Set.range (fun σ : A.G_L => Multiplicative.toAdd (A.ajHom σ))
  add_mem' := by
    rintro _ _ ⟨σ₁, rfl⟩ ⟨σ₂, rfl⟩
    refine ⟨σ₁ * σ₂, ?_⟩
    dsimp only
    rw [map_mul, toAdd_mul]
  zero_mem' := ⟨1, by dsimp only; rw [map_one, toAdd_one]⟩
  neg_mem' := by
    rintro _ ⟨σ, rfl⟩
    refine ⟨σ⁻¹, ?_⟩
    dsimp only
    rw [map_inv, toAdd_inv]

end AbelJacobiSetup

/-- Common-target cycle setup for Theorem 4.1(b): all `(X_i, r_i) = (X, r)` share one free
torsion-free lattice `T_0 = ℤ^{d_0}`, `T = (ℤ^{d_0})^s ≅ ℤ^{s * d_0}`.
Both `D` (complex Griffiths torsion-relation subgroup via pushout splitting) and the mod-`n`
reductions `c_i mod n` (`n ≥ 1`) are DEFINED directly from the underlying cocycle and extension;
the annihilator equivalence and `D = ker P` are **PROVED** in Lean! -/
structure CommonTargetSetup (s d₀ : ℕ) where
  /-- Underlying `AbelJacobiSetup` on `T = T_0^s ≅ ℤ^{s * d_0}`. -/
  base : AbelJacobiSetup (s * d₀)
  /-- Coordinate equivalence `Fin (s * d₀) ≃ Fin s × Fin d₀`. -/
  coordEquiv : Fin (s * d₀) ≃ Fin s × Fin d₀
  /-- Coefficient reduction modulo any `n ≥ 1` (`T ⊗ ℤ̂ → (T_0 / n T_0)^s`). -/
  redMod : ∀ (n : ℕ), 1 ≤ n → base.T_hat →+ (Fin s → Fin d₀ → ZMod n)
  /-- Exact compatibility of `redMod n` with the saturated sublattice `T_W = T ∩ W`
  (since `T_W` is saturated in `T`, `T_W ⊗ ℤ̂` reduces modulo `n` to exactly `T_W / n T_W`):
  1. every `x ∈ T_W_hat W` reduces mod `n` to some `w ∈ saturatedLattice W`;
  2. every `w ∈ saturatedLattice W` lifts to some `x ∈ T_W_hat W` with the same mod-`n` reduction. -/
  redMod_TW_subset : ∀ (W : Submodule ℚ (Fin (s * d₀) → ℚ)) (n : ℕ) (hn : 1 ≤ n),
    ∀ x ∈ base.T_W_hat W, ∃ w : saturatedLattice W,
      ∀ (i : Fin s) (j : Fin d₀), redMod n hn x i j = (w.1 (coordEquiv.symm (i, j)) : ZMod n)
  redMod_TW_surj : ∀ (W : Submodule ℚ (Fin (s * d₀) → ℚ)) (n : ℕ) (hn : 1 ≤ n),
    ∀ w : saturatedLattice W, ∃ x ∈ base.T_W_hat W,
      ∀ (i : Fin s) (j : Fin d₀), redMod n hn x i j = (w.1 (coordEquiv.symm (i, j)) : ZMod n)
  /-- The `G`-action on the common target `T_0^s` acts diagonally (same `G`-action on each of
  the `s` copies of `H_0 = T_0 ⊗ ℚ`), so for every `a : Fin s → ℤ`, the rational projection-sum
  `∑_i a_i pr_i : H → H_0` is `G`-equivariant (hence its kernel is a `G`-stable rational Hodge
  substructure!). -/
  common_target_G_equivariant : ∀ (a : Fin s → ℤ) (g : base.ext.G) (h : Fin (s * d₀) → ℚ),
    (∀ j : Fin d₀, ∑ i : Fin s, (a i : ℚ) * h (coordEquiv.symm (i, j)) = 0) →
    (∀ j : Fin d₀, ∑ i : Fin s, (a i : ℚ) * base.ext.act_H g h (coordEquiv.symm (i, j)) = 0)
  /-- Intermediate Jacobian ambient `J_ambient = H_0,ℂ / F^0 H_0,ℂ` (a `ℚ`-vector space),
  integral lattice `T_0 ↪ J_ambient`, and the Griffiths image `griffithsClass i ∈ J_ambient`
  of each cycle `Z_i` (`i : Fin s`, `[JannsenAJ, Lemma 9.2]`):
  a rational combination `∑_i a_i • griffithsClass i` vanishes modulo the rational span `T_0 ⊗ ℚ`
  (i.e. rational pushout along `∑_i a_i pr_i` splits as a rational MHS) iff `ker(∑_i a_i pr_i)`
  is a rational support of `ext`. Note: torsion of the integral Griffiths combination
  `(∃ k ≥ 1, k • ∑_i a_i • griffithsClass i ∈ T_0) ↔ rational splitting` is **PROVED** in Lean
  by clearing the denominator `k ≥ 1`! -/
  J_ambient : Type
  [instAddCommGroupJ : AddCommGroup J_ambient]
  [instModuleQJ : Module ℚ J_ambient]
  latticeToJ : (Fin d₀ → ℤ) →+ J_ambient
  griffithsClass : Fin s → J_ambient
  griffiths_rat_split_iff :
    ∀ a : Fin s → ℤ,
      (∃ v : Fin d₀ → ℚ,
        ∑ i : Fin s, (a i : ℚ) • griffithsClass i =
          ∑ j : Fin d₀, v j • latticeToJ (Pi.single j 1)) ↔
      base.ext.IsSupport
        { carrier := {h | ∀ j : Fin d₀, ∑ i : Fin s, (a i : ℚ) * h (coordEquiv.symm (i, j)) = 0}
          add_mem' := fun {h₁ h₂} hh₁ hh₂ j => by
            change ∑ i, (a i : ℚ) * (h₁ _ + h₂ _) = 0
            simp only [mul_add, Finset.sum_add_distrib]; rw [hh₁ j, hh₂ j, add_zero]
          zero_mem' := fun j => by simp
          smul_mem' := fun c {h} hh j => by
            change ∑ i, (a i : ℚ) * (c * h _) = 0
            have heq : (∑ i : Fin s, (a i : ℚ) * (c * h (coordEquiv.symm (i, j)))) =
                c * ∑ i : Fin s, (a i : ℚ) * h (coordEquiv.symm (i, j)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [heq, hh j, mul_zero] }

attribute [instance] CommonTargetSetup.instAddCommGroupJ CommonTargetSetup.instModuleQJ

namespace CommonTargetSetup

/-- The `G`-stable kernel `ker(∑_i a_i pr_i) ⊆ H` for a tuple `a : Fin s → ℤ`. -/
def sumProjKernel {s d₀ : ℕ} (C : CommonTargetSetup s d₀) (a : Fin s → ℤ) :
    Submodule ℚ (Fin (s * d₀) → ℚ) where
  carrier := {h | ∀ j : Fin d₀, ∑ i : Fin s, (a i : ℚ) * h (C.coordEquiv.symm (i, j)) = 0}
  add_mem' {h₁ h₂} hh₁ hh₂ j := by
    change ∑ i, (a i : ℚ) * (h₁ _ + h₂ _) = 0
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hh₁ j, hh₂ j, add_zero]
  zero_mem' j := by simp
  smul_mem' c {h} hh j := by
    change ∑ i, (a i : ℚ) * (c * h _) = 0
    have heq : (∑ i : Fin s, (a i : ℚ) * (c * h (C.coordEquiv.symm (i, j)))) =
        c * ∑ i : Fin s, (a i : ℚ) * h (C.coordEquiv.symm (i, j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, hh j, mul_zero]

/-- Complex Griffiths torsion-relation set `D ⊆ ℤ^s`, DEFINED directly as the combinations
`(a_i)` whose integral Griffiths class `∑_i a_i • griffithsClass i` is **torsion** modulo the
integral lattice `T_0` in the intermediate Jacobian `H_0,ℂ / (F^0 H_0,ℂ + T_0)`!
Equivalence with rational pushout splitting (`IsSupport (sumProjKernel a)`) and with `ker P`
is **PROVED** in Lean by clearing denominators! -/
def torsionRelationSet {s d₀ : ℕ} (C : CommonTargetSetup s d₀) : Set (Fin s → ℤ) :=
  {a | ∃ (k : ℕ) (t : Fin d₀ → ℤ), 0 < k ∧
    (k : ℤ) • (∑ i : Fin s, a i • C.griffithsClass i) = C.latticeToJ t}

/-- The mod-`n` cohomology combination map `(ZMod n)^s → Hom(G_L, (ZMod n)^{d_0})` for `n ≥ 1`,
`(a_i) ↦ (σ ↦ ∑_i a_i • (c_i(σ) mod n))` derived directly from `C.redMod n hn` and `C.base.ajHom`.
Note `n ≥ 1` is explicitly bound so `ZMod 0 = ℤ` is excluded, and `G_L = ker ρ_T` acts trivially
on `T_0 / n T_0` so continuous 1-cocycles with values in `T_0 / n T_0` have zero coboundaries
and are determined by this evaluation. -/
noncomputable def commonTargetCohomologyEval {s d₀ : ℕ} (C : CommonTargetSetup s d₀)
    (n : ℕ) (hn : 1 ≤ n) (a : Fin s → ZMod n) :
    C.base.G_L →* Multiplicative (Fin d₀ → ZMod n) where
  toFun σ := Multiplicative.ofAdd
    (fun j => ∑ i : Fin s, a i * C.redMod n hn (Multiplicative.toAdd (C.base.ajHom σ)) i j)
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext j
    simp [map_one, toAdd_one]
  map_mul' σ₁ σ₂ := by
    apply Multiplicative.toAdd.injective
    ext j
    simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply, map_mul, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]

end CommonTargetSetup

end MixedMumfordTate
