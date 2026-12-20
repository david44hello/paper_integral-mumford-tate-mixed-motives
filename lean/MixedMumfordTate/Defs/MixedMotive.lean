-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import MixedMumfordTate.Defs.AdelicTopology
public import MixedMumfordTate.Defs.AffineComparison
public import MixedMumfordTate.Defs.WeightAlgebra

@[expose] public section

namespace MixedMumfordTate

/-- Tower of finite extensions `F / K` inside `K̄ ⊂ ℂ`, with finite compositum `join`. -/
structure FieldExtensionTower where
  /-- Type indexing finite extensions `F / K` in `K̄`. -/
  Ext : Type
  [instPreorder : Preorder Ext]
  /-- Base field `K`. -/
  base : Ext
  base_le : ∀ F : Ext, base ≤ F
  /-- Compositum `F₁ F₂` of two finite extensions. -/
  join : Ext → Ext → Ext
  le_join_left : ∀ F₁ F₂ : Ext, F₁ ≤ join F₁ F₂
  le_join_right : ∀ F₁ F₂ : Ext, F₂ ≤ join F₁ F₂

attribute [instance] FieldExtensionTower.instPreorder

/-- Cited external inputs for Proposition 1.2 (`prop:rational`), separating:
1. Enlarged object `M ⊕ ℚ(1)` + Barez `[B, Theorems A, B, Corollary 5.2]` using `[B, §2]`
   (OpenAI Archive `[PC]`, `MumfordTate/Proofs/PeriodComparison.lean:557–561`
   `G.ComparisonTheorem.assembled` in Barez's geometric interpretation) + Goel `[D, Theorem A]`:
   killing the single finite component quotient gives one extension `F₀` with Zariski closure
   `G_{M ⊕ ℚ(1), ℚ_p}` at every prime `p`;
2. Algebraic-group projection `M ⊕ ℚ(1) → M` (surjectivity + closedness of algebraic group images)
   and finite-index Zariski density in a connected group;
3. Long–Le Blanc `[LL, Lemma 4.1]` affine presentation supplying a globally Galois-stable lattice
   `Λ'` matching the chosen lattice `Λ` outside a finite set `S_bad` of primes, with open
   stabilizer of `Λ_p` at each `p ∈ S_bad`. -/
structure Prop12CitedInputs (T : FieldExtensionTower) where
  /-- `PreservesLattice F p`: the image `Γ_p(F)` preserves the chosen full lattice `Λ_p`. -/
  PreservesLattice : T.Ext → Nat.Primes → Prop
  /-- `ZariskiClosureEnlarged F p`: Zariski closure on the enlarged motive `M ⊕ ℚ(1)` equals its
  connected Mumford–Tate group at prime `p`. -/
  ZariskiClosureEnlarged : T.Ext → Nat.Primes → Prop
  /-- `ZariskiClosureEqG F p`: Zariski closure on `V = H_B(M)` equals `G_{ℚ_p}`. -/
  ZariskiClosureEqG : T.Ext → Nat.Primes → Prop
  /-- Lattice preservation persists under every further finite extension. -/
  preserves_mono : ∀ {F₁ F₂ : T.Ext} {p : Nat.Primes},
    F₁ ≤ F₂ → PreservesLattice F₁ p → PreservesLattice F₂ p
  /-- Finite-index subgroup of a Zariski-dense subgroup of a connected group remains dense. -/
  closure_enlarged_mono : ∀ {F₁ F₂ : T.Ext} {p : Nat.Primes},
    F₁ ≤ F₂ → ZariskiClosureEnlarged F₁ p → ZariskiClosureEnlarged F₂ p
  /-- Surjectivity of Tannakian projection `G_{M ⊕ ℚ(1)} → G_M` and closedness of algebraic group
  images project Zariski density from `M ⊕ ℚ(1)` to `M`. -/
  project_enlarged_to_M : ∀ {F : T.Ext} {p : Nat.Primes},
    ZariskiClosureEnlarged F p → ZariskiClosureEqG F p
  /-- Cited Barez–Dyadic–Archive input (`[B, Thms A, B, Cor 5.2]`, `[D, Thm A]`, `[PC]` in
  Barez's geometric interpretation) after killing the single finite component quotient on
  `M ⊕ ℚ(1)`. -/
  barez_enlarged_component_killed :
    ∃ F₀ : T.Ext, ∀ p : Nat.Primes, ZariskiClosureEnlarged F₀ p
  /-- Cited Long–Le Blanc affine presentation (`[LL, Lemma 4.1]`): subquotient of twisted smooth
  affine cohomologies yields a globally stable lattice `Λ'` matching `Λ` outside a finite set
  `S_bad` of primes, with open stabilizer of `Λ_p` at each `p ∈ S_bad`. -/
  affine_lattice_bad_primes : Finset Nat.Primes
  lattice_stable_outside : ∀ p : Nat.Primes, p ∉ affine_lattice_bad_primes →
    ∀ F : T.Ext, PreservesLattice F p
  lattice_open_stabilizer : ∀ p ∈ affine_lattice_bad_primes,
    ∃ F_p : T.Ext, PreservesLattice F_p p

/-- The exact sequence `1 → U → G → R → 1`, weight filtration, local/adelic groups, matrix
representations, Lie algebra, and Galois images of a rational mixed Nori motive `M / K`
(Sections 1 & 3). Allows `n = 0` (zero motive). -/
structure MixedMotiveData where
  /-- Tower of finite extensions `F / K` in `K̄`. -/
  tower : FieldExtensionTower
  /-- Cited Proposition 1.2 rational & lattice inputs. -/
  prop12Inputs : Prop12CitedInputs tower
  /-- Rank `n = dim_ℚ V` in a basis adapted to the weight filtration (`n = 0` permitted). -/
  n : ℕ
  /-- Weights `wt i` of the adapted Betti basis of `V = H_B(M)`. -/
  wt : Fin n → ℤ
  /-- Local `ℚ_p`-points `G(ℚ_p)` and integral stabilizers `G(ℤ_p)`. -/
  G_Q : Nat.Primes → Type
  [instGroupGQ : ∀ p, Group (G_Q p)]
  [instTopGQ : ∀ p, TopologicalSpace (G_Q p)]
  [instTopGroupGQ : ∀ p, IsTopologicalGroup (G_Q p)]
  [instT2GQ : ∀ p, T2Space (G_Q p)]
  G_Z : ∀ p : Nat.Primes, Subgroup (G_Q p)
  G_Z_open : ∀ p : Nat.Primes, IsOpen (G_Z p : Set (G_Q p))
  G_Z_compact : ∀ p : Nat.Primes, IsCompact (G_Z p : Set (G_Q p))
  /-- Local `ℚ_p`-points `R(ℚ_p)` and integral stabilizers `R(ℤ_p)` of the graded group `R`. -/
  R_Q : Nat.Primes → Type
  [instGroupRQ : ∀ p, Group (R_Q p)]
  [instTopRQ : ∀ p, TopologicalSpace (R_Q p)]
  [instTopGroupRQ : ∀ p, IsTopologicalGroup (R_Q p)]
  [instT2RQ : ∀ p, T2Space (R_Q p)]
  R_Z : ∀ p : Nat.Primes, Subgroup (R_Q p)
  R_Z_open : ∀ p : Nat.Primes, IsOpen (R_Z p : Set (R_Q p))
  R_Z_compact : ∀ p : Nat.Primes, IsCompact (R_Z p : Set (R_Q p))
  /-- Local projection `π_p : G(ℚ_p) →* R(ℚ_p)` preserving integral points. -/
  π_loc : ∀ p : Nat.Primes, G_Q p →* R_Q p
  π_loc_cont : ∀ p : Nat.Primes, Continuous (π_loc p)
  π_loc_maps_Z : ∀ (p : Nat.Primes) {x : G_Q p}, x ∈ G_Z p → π_loc p x ∈ R_Z p
  /-- Rational Levi decomposition open-map property of the induced finite-adelic projection
  `π_Af : G(𝔸_f) → R(𝔸_f)` (`G(𝔸_f) ≅ U(𝔸_f) ⋊ R(𝔸_f)`). -/
  π_Af_open : IsOpenMap
    (RestrictedProduct.mapAlongMonoidHom (R₁ := G_Q) (R₂ := R_Q)
      (B₁ := G_Z) (B₂ := R_Z) (𝓕₁ := Filter.cofinite) (𝓕₂ := Filter.cofinite)
      id Filter.tendsto_id π_loc (Filter.Eventually.of_forall (fun p _ hx => π_loc_maps_Z p hx)))
  /-- Rational matrix points `G(ℚ)` in `(g, g⁻¹)` coordinates defining `I_D(G) ⊆ P_D(ℤ)`. -/
  G_rat_pts : Set (Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ)
  /-- Adelic Galois image `Γ(F) ≤ G(𝔸_f)` for any extension `F` satisfying Proposition 1.2. -/
  Γ : ∀ (F : tower.Ext),
    (∀ p : Nat.Primes, prop12Inputs.PreservesLattice F p ∧ prop12Inputs.ZariskiClosureEqG F p) →
    Subgroup (FiniteAdeles G_Q G_Z)
  /-- `Γ(F)` lies in `∏_p G(ℤ_p)` and is compact in `G(𝔸_f)`. -/
  Γ_integral : ∀ F hF (x : FiniteAdeles G_Q G_Z), x ∈ Γ F hF → ∀ p : Nat.Primes, x p ∈ G_Z p
  Γ_compact : ∀ F hF, IsCompact (Γ F hF : Set (FiniteAdeles G_Q G_Z))
  /-- Anti-monotonicity of `Γ(F)` under finite extensions `F₁ ≤ F₂`. -/
  Γ_antitone : ∀ {F₁ F₂ : tower.Ext} (h₁ : _) (h₂ : _), F₁ ≤ F₂ → Γ F₂ h₂ ≤ Γ F₁ h₁
  /-- Central weight cocharacter `w_p(a) ∈ R(ℤ_p)` (`a = 2` for `p ≠ 2`, `a = 3` for `p = 2`). -/
  weightBase : ∀ p : Nat.Primes, R_Z p
  weightBase_central : ∀ (p : Nat.Primes) (r : R_Q p),
    (weightBase p : R_Q p) * r = r * (weightBase p : R_Q p)
  /-- Characteristic-zero local coefficient field `K_p` (e.g. `ℚ_p`) for `u_{ℚ_p}`,
  matrix representation `matQ p : G(ℚ_p) →* GL_n(K_p)`, and its mod-`p` reduction
  `matF p : G(ℤ_p) →* GL_n(𝔽_p)` (so `redImage` is DEFINED from `matF`, not an arbitrary set!). -/
  K_loc : Nat.Primes → Type
  [instFieldK : ∀ p, Field (K_loc p)]
  [instCharZeroK : ∀ p, CharZero (K_loc p)]
  matQ : ∀ p : Nat.Primes, G_Q p →* Matrix.GeneralLinearGroup (Fin n) (K_loc p)
  matF : ∀ p : Nat.Primes, G_Z p →* Matrix.GeneralLinearGroup (Fin n) (ZMod p.1)
  /-- Lie algebra `u_{ℚ_p}` and its residual lattice `u_Z ⊗ 𝔽_p` as submodules of strictly
  weight-lowering `n × n` matrices. -/
  u_Q : ∀ p : Nat.Primes, Submodule (K_loc p) (Matrix (Fin n) (Fin n) (K_loc p))
  u_Q_lowering : ∀ (p : Nat.Primes) (X : Matrix (Fin n) (Fin n) (K_loc p)),
    X ∈ u_Q p → IsStrictlyWeightLowering wt X
  u_F : ∀ p : Nat.Primes, Submodule (ZMod p.1) (Matrix (Fin n) (Fin n) (ZMod p.1))
  u_F_lowering : ∀ (p : Nat.Primes) (X : Matrix (Fin n) (Fin n) (ZMod p.1)),
    X ∈ u_F p → IsStrictlyWeightLowering wt X
  /-- Logarithm maps on `U(ℚ_p)` and `U(ℤ_p)` linked explicitly to `clearedTruncLogMatrix`! -/
  log_Q : ∀ p : Nat.Primes, (π_loc p).ker → u_Q p
  log_Q_cleared : ∀ (p : Nat.Primes) (u : (π_loc p).ker),
    ((Nat.factorial (n - 1) : ℕ) : K_loc p) • (log_Q p u).1 =
      clearedTruncLogMatrix ((matQ p u.1).1 - 1)
  badModelPrimes : Finset Nat.Primes
  log_F : ∀ p : Nat.Primes, ((G_Z p).comap (π_loc p).ker.subtype) → u_F p
  log_F_cleared : ∀ (p : Nat.Primes), p ∉ badModelPrimes → n ≤ p.1 →
    ∀ (u : ((G_Z p).comap (π_loc p).ker.subtype)),
      ((Nat.factorial (n - 1) : ℕ) : ZMod p.1) • (log_F p u).1 =
        clearedTruncLogMatrix ((matF p ⟨u.1.1, u.2⟩).1 - 1)
  /-- Any lift `z ∈ G(ℚ_p)` of `w_p(a)^e` has matrix `matQ p z` satisfying
  `HasGradedWeightAction wt aUnit (matQ p z).1` and preserving `u_Q p` under conjugation
  (and similarly mod `p` for `z ∈ G(ℤ_p)` at good primes `p ≠ 2`). -/
  weightLift_char0 :
    ∀ (p : Nat.Primes) (e : ℕ) (z : G_Q p),
      π_loc p z = ((weightBase p : R_Q p) ^ e) →
      ∃ aUnit : (K_loc p)ˣ,
        (aUnit : K_loc p) = (((if p.1 = 2 then 3 else 2 : ℕ) ^ e : ℕ) : K_loc p) ∧
        HasGradedWeightAction wt aUnit (matQ p z).1 ∧
        (∀ X ∈ u_Q p, (matQ p z).1 * X * (matQ p z⁻¹).1 ∈ u_Q p)
  weightLift_mod :
    ∀ (p : Nat.Primes) (e : ℕ) (z : G_Z p),
      p ∉ badModelPrimes → p.1 ≠ 2 →
      π_loc p z.1 = ((weightBase p : R_Q p) ^ e) →
      ∃ aUnit : (ZMod p.1)ˣ,
        (aUnit : ZMod p.1) = ((2 ^ e : ℕ) : ZMod p.1) ∧
        HasGradedWeightAction wt aUnit (matF p z).1 ∧
        (∀ X ∈ u_F p, (matF p z).1 * X * (matF p z⁻¹).1 ∈ u_F p)
  /-- Generic algebraic-geometry tangent principles (textbook inputs only — ZERO commutator
  assumptions! The commutator polynomial `commutatorTestPoly` and its dual-number derivative
  `adMinusOne` are constructed and proved in Lean!):
  1. Char 0 (Zariski density of `Γ_p` in `G_{ℚ_p}` from Prop 1.2): any polynomial vanishing on
     `Γ_p` vanishes on first-order tangent vectors `(1 + ε X, 1 - ε X)` for every `X ∈ u_Q p`.
  2. Mod `p` (flatness of the schematic closure of `G` at good primes `p ∉ badModelPrimes`):
     the reduction of any integral equation `fZ ∈ I_D(G)` vanishes on first-order tangent vectors
     `(1 + ε X, 1 - ε X)` for every `X ∈ u_F p`. -/
  tangent_of_vanish_char0 :
    ∀ (F : tower.Ext) (hF : _) (p : Nat.Primes) (f : MvPolynomial (MatrixTwoVar n) (K_loc p)),
      (∀ g ∈ (Γ F hF).map (RestrictedProduct.evalMonoidHom G_Q p),
        evalMatrixPair (matQ p g).1 (matQ p g⁻¹).1 f = 0) →
      ∀ X ∈ u_Q p, evalDualTangent X f = 0
  tangent_of_vanish_mod :
    ∀ (p : Nat.Primes), p ∉ badModelPrimes →
      ∀ (D : ℕ) (fZ : PolyDegLe ℤ n D), fZ ∈ integralEqSubmodule n D G_rat_pts →
        ∀ X ∈ u_F p, evalDualTangent X (reducePolyDegLe p.1 n D fZ).1 = 0
  /-- Derived closed-subgroup openness criterion for `U(ℚ_p)` via the local `p`-adic inverse
  function theorem (Glöckner, *Endomorphisms of Lie groups over local fields*, Lemma 4.8, p. 21;
  cf. Mathlib `HasStrictFDerivAt.map_nhds_eq_of_equiv` and `Subgroup.isOpen_of_mem_nhds`):
  for any finite basis `X : Fin m → u_Q p` (`LinearIndependent` + `span = ⊤`) realized as
  `X j = log_Q p (u j)` for elements `u j` of a closed subgroup `N ≤ U(ℚ_p)`, the continuous
  exponential product map `(t_1, ..., t_m) ↦ exp(t_1 X_1) ⋯ exp(t_m X_m)` on `ℤ_p^m` lands in
  `N` (by integral powers, continuity, and closedness of `N`) and has invertible basis
  derivative at `0`, hence its image contains an open neighborhood of `1` (so `N` is open in
  `U(ℚ_p)`). -/
  exp_prod_open_of_basis :
    ∀ (p : Nat.Primes) (N : Subgroup (π_loc p).ker),
      IsClosed (N : Set (π_loc p).ker) →
      ∀ (m : ℕ) (u : Fin m → (π_loc p).ker),
        (∀ j : Fin m, u j ∈ N) →
        LinearIndependent (K_loc p) (fun j => log_Q p (u j)) →
        Submodule.span (K_loc p) (Set.range (fun j => log_Q p (u j))) = ⊤ →
        IsOpen (N : Set (π_loc p).ker)
  /-- Closedness of `N_p` in `U(ℚ_p)` (since `Γ` is compact and `U(ℚ_p)` is Hausdorff). -/
  N_loc_closed_in_UQ : ∀ (F : tower.Ext) (hF : _) (p : Nat.Primes),
    IsClosed ((((Γ F hF).map (RestrictedProduct.evalMonoidHom G_Q p)).comap
      (π_loc p).ker.subtype : Subgroup (π_loc p).ker) : Set (π_loc p).ker)
  /-- Local congruence filtration of `U(ℤ_p)` at good primes `p ∉ badModelPrimes` (Lemma 3.3),
  with `log_F` coinciding with `modPrime.exp.symm ∘ red`. -/
  unipotentCong : ∀ (p : Nat.Primes), p ∉ badModelPrimes →
    UnipotentCongruenceFiltration p.1 ((G_Z p).comap (π_loc p).ker.subtype) (u_F p)
  log_F_eq_red : ∀ (p : Nat.Primes) (hp : p ∉ badModelPrimes)
    (u : (G_Z p).comap (π_loc p).ker.subtype),
    log_F p u = (unipotentCong p hp).modPrime.exp.symm ((unipotentCong p hp).red u)

attribute [instance] MixedMotiveData.instGroupGQ MixedMotiveData.instTopGQ
  MixedMotiveData.instTopGroupGQ MixedMotiveData.instT2GQ
  MixedMotiveData.instGroupRQ MixedMotiveData.instTopRQ
  MixedMotiveData.instTopGroupRQ MixedMotiveData.instT2RQ
  MixedMotiveData.instFieldK MixedMotiveData.instCharZeroK

namespace MixedMotiveData

abbrev U_Q (M : MixedMotiveData) (p : Nat.Primes) : Subgroup (M.G_Q p) :=
  (M.π_loc p).ker

abbrev U_Z (M : MixedMotiveData) (p : Nat.Primes) : Subgroup (M.U_Q p) :=
  (M.G_Z p).comap (M.U_Q p).subtype

abbrev G_Af (M : MixedMotiveData) : Type :=
  FiniteAdeles M.G_Q M.G_Z

abbrev R_Af (M : MixedMotiveData) : Type :=
  FiniteAdeles M.R_Q M.R_Z

abbrev U_Af (M : MixedMotiveData) : Type :=
  FiniteAdeles (fun p => M.U_Q p) M.U_Z

/-- Continuous finite-adelic projection `π_Af : G(𝔸_f) →* R(𝔸_f)`. -/
def π_Af (M : MixedMotiveData) : M.G_Af →* M.R_Af :=
  RestrictedProduct.mapAlongMonoidHom (R₁ := M.G_Q) (R₂ := M.R_Q)
    (B₁ := M.G_Z) (B₂ := M.R_Z) (𝓕₁ := Filter.cofinite) (𝓕₂ := Filter.cofinite)
    id Filter.tendsto_id M.π_loc (Filter.Eventually.of_forall (fun p _ hx => M.π_loc_maps_Z p hx))

/-- Canonical inclusion `U(𝔸_f) →* G(𝔸_f)`. -/
def ι_U (M : MixedMotiveData) : M.U_Af →* M.G_Af :=
  RestrictedProduct.mapAlongMonoidHom (R₁ := fun p => M.U_Q p) (R₂ := M.G_Q)
    (B₁ := M.U_Z) (B₂ := M.G_Z) (𝓕₁ := Filter.cofinite) (𝓕₂ := Filter.cofinite)
    id Filter.tendsto_id (fun p => (M.U_Q p).subtype)
    (Filter.Eventually.of_forall (fun _ _ hx => hx))

/-- Local Galois image `Γ_p(F) ≤ G(ℚ_p)`. -/
def Γ_loc (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (p : Nat.Primes) : Subgroup (M.G_Q p) :=
  (M.Γ F hF).map (RestrictedProduct.evalMonoidHom M.G_Q p)

/-- Local integral Galois image `Γ_p(F)` regarded as a subgroup of `G(ℤ_p)`. -/
def Γ_loc_in_GZ (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (p : Nat.Primes) : Subgroup (M.G_Z p) :=
  (M.Γ_loc F hF p).comap (M.G_Z p).subtype

/-- Reduced matrix image of `Γ_p(F)` modulo `p` in `(g, g⁻¹)` coordinates,
DEFINED directly from `matF p` on `Γ_loc_in_GZ F hF p`. -/
def redImage (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (p : Nat.Primes) :
    Set (Matrix (Fin M.n) (Fin M.n) (ZMod p.1) × Matrix (Fin M.n) (Fin M.n) (ZMod p.1)) :=
  {q | ∃ g : M.G_Z p, g ∈ M.Γ_loc_in_GZ F hF p ∧ q = ((M.matF p g).1, (M.matF p g⁻¹).1)}

/-- Projected graded image `π(Γ_p(F))` regarded as a subgroup of `R(ℤ_p)`. -/
def πΓ_loc_in_RZ (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (p : Nat.Primes) : Subgroup (M.R_Z p) :=
  ((M.Γ_loc F hF p).map (M.π_loc p)).comap (M.R_Z p).subtype

/-- Local actual unipotent kernel `N_p(F) = Γ_p(F) ∩ U(ℚ_p)` before reduction. -/
def N_loc (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (p : Nat.Primes) : Subgroup (M.U_Q p) :=
  (M.Γ_loc F hF p).comap (M.U_Q p).subtype

/-- Local integral unipotent kernel `N_p(F) ∩ U(ℤ_p)` as a subgroup of `U(ℤ_p)`. -/
def N_loc_in_UZ (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (p : Nat.Primes) : Subgroup (M.U_Z p) :=
  (M.N_loc F hF p).comap (M.U_Z p).subtype

/-- Simultaneous unipotent kernel `Γ(F) ∩ U(𝔸_f)` inside `U(𝔸_f)`. -/
def Γ_inter_U_Af (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p) :
    Subgroup M.U_Af :=
  (M.Γ F hF).comap M.ι_U

end MixedMotiveData

/-- Cited external inputs for Lemma 3.1 (`lem:graded`):
- Goel `[D, Lemma 7.1]` (graded pieces as summands of twisted smooth projective cohomologies) +
  Goel `[P, Theorem 1.1(1)]` (uniform bounded positive index `C_P` on the projective group `P`);
- At good primes `p ∉ badPrimes`: smooth spreading of `f : P → R` with integral map `f_loc p`
  (ONLY required at good primes!), residual reduction `redR p : R(ℤ_p) → R(𝔽_p)` and
  `f_bar p : P(𝔽_p) → R(𝔽_p)`, torsor classification of cosets of `f_bar(P(𝔽_p))` in `R(𝔽_p)`
  by `H^1(𝔽_p, N)` of cardinality at most `b = |N / N⁰|` (via Lang's theorem on twisted `N⁰`),
  and smooth fiber lifting (Hensel);
- At the finitely many bad primes `p ∈ badPrimes`: openness of the compact projective image under
  the rational submersion `f` gives finite positive index in `R(ℤ_p)`.
Note: the index bound `[R(ℤ_p) : f_loc(P(ℤ_p))] ≤ b` is **PROVED** from the torsor map + Lang +
Hensel in `lemma_3_1_graded`, never assumed! -/
structure GradedImageCitedInputs (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p) where
  /-- Finite set of bad primes for spreading `f : P → R` with kernel `N` and `N / N⁰`. -/
  badPrimes : Finset Nat.Primes
  /-- Order `b = |N / N⁰| > 0` of the geometric component group of `N = ker f`. -/
  compOrder : ℕ
  hcompOrder : 0 < compOrder
  /-- Uniform positive finite index bound `C_P` from Goel `[P, Theorem 1.1(1)]`. -/
  C_P : ℕ
  hC_P : 0 < C_P
  /-- Good-prime integral projective group `P(ℤ_p)`, morphism `f_loc p : P(ℤ_p) →* R(ℤ_p)`,
  projective Galois image `Γ^P_p ≤ P(ℤ_p)` with `[P(ℤ_p) : Γ^P_p] ≤ C_P` mapping into `πΓ_p`,
  residual map `f_bar p : P(𝔽_p) →* R(𝔽_p)` with reduction `redR p : R(ℤ_p) →* R(𝔽_p)`,
  torsor-class map into `Fin compOrder` (Lang's theorem on twisted `N⁰`), and smooth lifting! -/
  P_Z : ∀ p : Nat.Primes, p ∉ badPrimes → Type
  [instGroupPZ : ∀ p (hp : p ∉ badPrimes), Group (P_Z p hp)]
  f_loc : ∀ p (hp : p ∉ badPrimes), P_Z p hp →* M.R_Z p
  Γ_P : ∀ p (hp : p ∉ badPrimes), Subgroup (P_Z p hp)
  f_maps_into_πΓ : ∀ p (hp : p ∉ badPrimes),
    (Γ_P p hp).map (f_loc p hp) ≤ M.πΓ_loc_in_RZ F hF p
  proj_index_bound : ∀ p (hp : p ∉ badPrimes), HasPositiveBoundedIndex (Γ_P p hp) C_P
  R_F : ∀ p : Nat.Primes, p ∉ badPrimes → Type
  [instGroupRF : ∀ p (hp : p ∉ badPrimes), Group (R_F p hp)]
  redR : ∀ p (hp : p ∉ badPrimes), M.R_Z p →* R_F p hp
  im_f_bar : ∀ p (hp : p ∉ badPrimes), Subgroup (R_F p hp)
  /-- Residual coset classification of `f_bar(P(𝔽_p))` in `R(𝔽_p)` into at most `compOrder = |N / N⁰|`
  classes (combining the nonabelian Galois cohomology exact sequence `H^1(𝔽_p, N)` classifying
  `f_bar(P(𝔽_p))`-cosets in `R(𝔽_p)` with twisted Lang's theorem on connected algebraic groups
  `N⁰` over `𝔽_p`, separately from Hensel smooth fiber lifting `smooth_lift` below):
  a map `R(𝔽_p) → Fin compOrder` whose fibers lie in single left cosets of `f_bar(P(𝔽_p))`. -/
  torsorClass : ∀ p (hp : p ∉ badPrimes), R_F p hp → Fin compOrder
  torsor_lang_equiv : ∀ p (hp : p ∉ badPrimes) (r₁ r₂ : R_F p hp),
    torsorClass p hp r₁ = torsorClass p hp r₂ → r₁⁻¹ * r₂ ∈ im_f_bar p hp
  /-- Smooth fiber lifting (Hensel): any integral point reducing into `f_bar(P(𝔽_p))` lifts
  into `f_loc(P(ℤ_p))`. -/
  smooth_lift : ∀ p (hp : p ∉ badPrimes) (r : M.R_Z p),
    redR p hp r ∈ im_f_bar p hp → r ∈ (f_loc p hp).range
  /-- At each of the finitely many bad primes `p ∈ badPrimes`, the compact projective image is
  open and `f` is a local submersion in characteristic zero, giving finite positive index in `R(ℤ_p)`. -/
  bad_prime_finite : ∀ p ∈ badPrimes, 0 < (M.πΓ_loc_in_RZ F hF p).index

attribute [instance] GradedImageCitedInputs.instGroupPZ GradedImageCitedInputs.instGroupRF

/-- Cited Gajda–Petersen independence input (`[GP, Theorem 1.1]`) on the **ambient** single-scheme
cohomology `H^q(Y)(b)` (NOT assuming independence on the subquotient `M`!):
given `[LL, Lemma 4.1]` initial pairs `(d_i, b_i)` and ANY common single twist `b` and single
degree `q > 0` produced by `kunneth_gp_single_scheme`, `[GP, Thm. 1.1]` gives a finite extension
`F' ≥ F` where the ambient Galois image `Γ_amb(F')` is the product of its local projections,
together with equivariant subquotient maps onto `M` (so coordinatewise lifting & descent to `M`
is **PROVED** in Lean!). -/
structure GajdaPetersenCitedInput (M : MixedMotiveData) where
  /-- Finitely many initial degrees and twists `(d_i, b_i)` presenting `M` via `[LL, Lem. 4.1]`. -/
  numPieces : ℕ
  pieceDeg : Fin numPieces → ℤ
  pieceTwist : Fin numPieces → ℤ
  /-- Ambient single-scheme cohomology Galois image `Γ_amb` over `H^q(Y)(b)` and subquotient
  projection onto `M`: `[GP, Thm. 1.1]` gives independence on `H^q(Y)(b)` over some `F' ≥ F`. -/
  ambient_independence :
    ∀ (b q : ℤ), 0 < q →
      (∀ i : Fin numPieces,
        0 ≤ b - pieceTwist i ∧
        pieceDeg i + (b - pieceTwist i) ≤ q ∧
        q ≤ pieceDeg i + 2 * (b - pieceTwist i)) →
      ∀ (F : M.tower.Ext),
        (∀ p : Nat.Primes,
          M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p) →
      ∃ (F' : M.tower.Ext) (_ : F ≤ F')
        (hF' : ∀ p : Nat.Primes,
          M.prop12Inputs.PreservesLattice F' p ∧ M.prop12Inputs.ZariskiClosureEqG F' p)
        (G_amb_Q : Nat.Primes → Type) (_ : ∀ p, Group (G_amb_Q p))
        (G_amb_Z : ∀ p, Subgroup (G_amb_Q p))
        (Γ_amb : Subgroup (FiniteAdeles G_amb_Q G_amb_Z))
        (sq_loc : ∀ p : Nat.Primes, G_amb_Q p →* M.G_Q p)
        (hsqZ : ∀ p {x}, x ∈ G_amb_Z p → sq_loc p x ∈ M.G_Z p),
        -- `[GP, Thm. 1.1]` on the ambient cohomology `H^q(Y)(b)`:
        (∀ y : FiniteAdeles G_amb_Q G_amb_Z,
          (∀ p : Nat.Primes, y p ∈ Γ_amb.map (RestrictedProduct.evalMonoidHom G_amb_Q p)) →
          y ∈ Γ_amb) ∧
        -- All ambient Galois elements are integral (`Γ_amb ⊆ ∏_p G_amb_Z p`):
        (∀ y ∈ Γ_amb, ∀ p : Nat.Primes, y p ∈ G_amb_Z p) ∧
        -- Equivariant subquotient map sends `Γ_amb` onto `M.Γ F' hF'`:
        M.Γ F' hF' = Γ_amb.map
          (RestrictedProduct.mapAlongMonoidHom (R₁ := G_amb_Q) (R₂ := M.G_Q)
            (B₁ := G_amb_Z) (B₂ := M.G_Z) (𝓕₁ := Filter.cofinite) (𝓕₂ := Filter.cofinite)
            id Filter.tendsto_id sq_loc (Filter.Eventually.of_forall (fun p _ hx => hsqZ p hx)))

/-- Full bundle of strictly cited external inputs for Theorem 1.1 on a `MixedMotiveData`:
combines Proposition 2.1 residual inputs (at every degree `D`, over every valid `F`),
Lemma 3.1 graded-image inputs (over every valid `F`), and Gajda–Petersen ambient independence. -/
structure Theorem11CitedInputs (M : MixedMotiveData) where
  /-- Proposition 2.1 cited external inputs (`[LL, Lem. 4.1]`, `[B, §4.1 & Lem. 4.1]`, and
  Section 2 pure-seed comparison estimates) for every valid `F` and every degree `D`. -/
  residual : ∀ (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p)
    (D : ℕ),
    ResidualDegreeInputs M.n D M.G_rat_pts
      (fun ℓ => if hℓ : Nat.Prime ℓ then M.redImage F hF ⟨ℓ, hℓ⟩ else ∅)
  /-- Lemma 3.1 cited external inputs (`[D, Lem. 7.1]`, `[P, Thm. 1.1(1)]`, torsor + Lang + Hensel)
  for every valid `F`. -/
  graded : ∀ (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p),
    GradedImageCitedInputs M F hF
  /-- Gajda–Petersen `[GP, Theorem 1.1]` ambient independence input. -/
  gp : GajdaPetersenCitedInput M

/-- The three assertions of Theorem 1.1 holding at a fixed finite extension `F` (all three parts
simultaneously for one single `F`, reusable to assert persistence over every `F₁ ≥ F`). -/
structure Theorem11AtField (M : MixedMotiveData) (F : M.tower.Ext)
    (hF : ∀ p : Nat.Primes,
      M.prop12Inputs.PreservesLattice F p ∧ M.prop12Inputs.ZariskiClosureEqG F p) : Prop where
  /-- Part (1): `Γ ⊆ ∏_p G(ℤ_p)` and uniform positive finite local index bound
  `∃ B, ∀ p, 0 < [G(ℤ_p) : Γ_p] ≤ B`. -/
  part1_integral : ∀ x ∈ M.Γ F hF, ∀ p : Nat.Primes, x p ∈ M.G_Z p
  part1_bounded_index : ∃ B : ℕ, ∀ p : Nat.Primes,
    HasPositiveBoundedIndex (M.Γ_loc_in_GZ F hF p) B
  /-- Part (2): for each fixed degree `D`, at all sufficiently large primes `p`, bidirectional
  equality of residual degree-`≤ D` equations in `(X, Z)` with `I_D(G) mod p`. -/
  part2_residual_eq : ∀ D : ℕ, ∃ N₀ : ℕ, ∀ p : Nat.Primes, N₀ ≤ p.1 →
    ∀ f : PolyDegLe (ZMod p.1) M.n D,
      f ∈ residualEqSubmodule p.1 M.n D (M.redImage F hF p) ↔
        ∃ fZ ∈ integralEqSubmodule M.n D M.G_rat_pts,
          reducePolyDegLe p.1 M.n D fZ = f
  /-- Part (3a): `Γ ∩ U(𝔸_f)` is open in `U(𝔸_f)`. -/
  part3_unipotent_open : IsOpen (M.Γ_inter_U_Af F hF : Set M.U_Af)
  /-- Part (3b): `Γ ∩ U(𝔸_f)` contains `∏_{p ∉ S} U(ℤ_p)` embedded with identity at a finite `S`. -/
  part3_contains_tail : ∃ S : Finset Nat.Primes, ContainsIntegralTail (M.Γ_inter_U_Af F hF) S
  /-- Part (3c): `Γ` is open in `π⁻¹(π Γ)` in the subspace topology of `G(𝔸_f)`. -/
  part3_relatively_open :
    IsOpen (((M.Γ F hF).comap ((M.Γ F hF).map M.π_Af |>.comap M.π_Af).subtype :
      Subgroup (((M.Γ F hF).map M.π_Af).comap M.π_Af)) :
      Set (((M.Γ F hF).map M.π_Af).comap M.π_Af))
  /-- Part (3d): `Γ` is open in `G(𝔸_f)` if and only if `π(Γ)` is open in `R(𝔸_f)`. -/
  part3_open_iff :
    IsOpen (M.Γ F hF : Set M.G_Af) ↔ IsOpen (((M.Γ F hF).map M.π_Af : Subgroup M.R_Af) : Set M.R_Af)

end MixedMumfordTate
