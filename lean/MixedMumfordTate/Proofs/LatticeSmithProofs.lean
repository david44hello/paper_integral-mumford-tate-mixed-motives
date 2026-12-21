-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic

@[expose] public section

namespace MixedMumfordTate

/-- Künneth `(m, j) = (6q, 4q)` degree/twist equalization used in Proposition 2.1:
for any finite list `(m_i, j_i)`, there exists `q : ℕ` so that `a_i = 2(4q - j_i) - (6q - m_i) ≥ 0`
and `b_i = (6q - m_i) - (4q - j_i) ≥ 0`, with `m_i + a_i + 2 b_i = 6q` and `j_i + a_i + b_i = 4q`. -/
theorem kunneth_residual_equalization_proof {k : ℕ} (m : Fin k → ℕ) (j : Fin k → ℤ) :
    ∃ q : ℕ, ∀ i : Fin k,
      let a : ℤ := 2 * (4 * (q : ℤ) - j i) - (6 * (q : ℤ) - (m i : ℤ))
      let b : ℤ := (6 * (q : ℤ) - (m i : ℤ)) - (4 * (q : ℤ) - j i)
      0 ≤ a ∧ 0 ≤ b ∧ (m i : ℤ) + a + 2 * b = 6 * (q : ℤ) ∧ j i + a + b = 4 * (q : ℤ) := by
  let q : ℕ := (Finset.univ : Finset (Fin k)).sup
    (fun i => max (m i) (Int.natAbs (j i)))
  refine ⟨q, fun i => ?_⟩
  have h1 : m i ≤ q := le_trans (le_max_left _ _)
    (Finset.le_sup (f := fun i : Fin k => max (m i) (Int.natAbs (j i))) (Finset.mem_univ i))
  have h2 : Int.natAbs (j i) ≤ q := le_trans (le_max_right _ _)
    (Finset.le_sup (f := fun i : Fin k => max (m i) (Int.natAbs (j i))) (Finset.mem_univ i))
  have h2z : -(q : ℤ) ≤ j i ∧ j i ≤ (q : ℤ) := by omega
  dsimp only
  omega

/-- Smith-normal-form coprime saturation for any submodule `N ≤ (Fin m → ℤ)`:
there exists `T₀ > 0` (the product of the nonzero Smith invariants of `N`) such that for every
`n ≥ 1` coprime to `T₀` and every `w : Fin m → ℤ`, `n • w ∈ N → w ∈ N`. -/
theorem submodule_smith_coprime_saturated {m : ℕ} (N : Submodule ℤ (Fin m → ℤ)) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ (n : ℕ), 1 ≤ n → Nat.Coprime n T₀ →
      ∀ w : Fin m → ℤ, (n : ℤ) • w ∈ N → w ∈ N := by
  classical
  let snf := N.smithNormalForm (Pi.basisFun ℤ (Fin m))
  set r := snf.1
  set bM := snf.2.bM
  set bN := snf.2.bN
  set f := snf.2.f
  set a := snf.2.a
  have hsnf : ∀ i : Fin r, (bN i : Fin m → ℤ) = a i • bM (f i) := snf.2.snf
  have ha_ne : ∀ i : Fin r, a i ≠ 0 := by
    intro i hai
    have h0 : (bN i : Fin m → ℤ) = 0 := by rw [hsnf i, hai, zero_smul]
    have h0' : bN i = 0 := Subtype.ext h0
    exact bN.ne_zero i h0'
  let T₀ : ℕ := ∏ i : Fin r, (a i).natAbs
  have hT₀_pos : 0 < T₀ :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Int.natAbs_ne_zero.mpr (ha_ne i))
  refine ⟨T₀, hT₀_pos, fun n hn hcop w hnw => ?_⟩
  -- Expand ⟨n • w, hnw⟩ in basis bN and w in basis bM
  let c : Fin r → ℤ := fun i => bN.repr ⟨(n : ℤ) • w, hnw⟩ i
  let d : Fin m → ℤ := fun j => bM.repr w j
  have hnw_eq : (n : ℤ) • w = ∑ i : Fin r, (c i * a i) • bM (f i) := by
    have h1 : (⟨(n : ℤ) • w, hnw⟩ : N) = ∑ i : Fin r, c i • bN i :=
      (bN.sum_repr ⟨(n : ℤ) • w, hnw⟩).symm
    have h2 : (n : ℤ) • w = ∑ i : Fin r, c i • (bN i : Fin m → ℤ) := by
      have := congrArg Subtype.val h1
      simpa [Submodule.coe_sum] using this
    rw [h2]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hsnf i, smul_smul]
  -- Compare bM.repr coordinates of n • w
  have hcoord : ∀ j : Fin m, (n : ℤ) * d j =
      ∑ i : Fin r, if f i = j then c i * a i else 0 := by
    intro j
    have hleft : bM.repr ((n : ℤ) • w) j = (n : ℤ) * d j := by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [← hleft, hnw_eq, map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> ring
  -- For j = f i, a i ∣ (n : ℤ) * d (f i) and gcd(n, |a i|) = 1 ⇒ a i ∣ d (f i)
  have hdvd : ∀ i : Fin r, a i ∣ d (f i) := by
    intro i
    have hci : (n : ℤ) * d (f i) = c i * a i := by
      rw [hcoord (f i)]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne
        have : f i' ≠ f i := fun h => hne (f.injective h)
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    have hcop_i : Nat.Coprime n (a i).natAbs := by
      have hd : (a i).natAbs ∣ T₀ := Finset.dvd_prod_of_mem (fun k : Fin r => (a k).natAbs) (Finset.mem_univ i)
      exact hcop.coprime_dvd_right hd
    have hiscop : IsCoprime (a i) (n : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Nat.gcd_comm] using hcop_i.gcd_eq_one)
    have hdvd_mul : a i ∣ (n : ℤ) * d (f i) := ⟨c i, by rw [hci, mul_comm]⟩
    exact hiscop.dvd_of_dvd_mul_left hdvd_mul
  -- For j ∉ range f, (n : ℤ) * d j = 0 ⇒ d j = 0
  have hzero : ∀ j : Fin m, (∀ i : Fin r, f i ≠ j) → d j = 0 := by
    intro j hj
    have h0 : (n : ℤ) * d j = 0 := by
      rw [hcoord j]
      apply Finset.sum_eq_zero
      intro i _
      simp [hj i]
    have hn0 : (n : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp h0).resolve_left hn0
  -- Reconstruct w as a linear combination of bN i!
  choose q hq using hdvd
  have hw_eq : w = ∑ i : Fin r, q i • (bN i : Fin m → ℤ) := by
    have h1 : w = ∑ j : Fin m, d j • bM j := (bM.sum_repr w).symm
    rw [h1]
    have h2 : ∑ j : Fin m, d j • bM j =
        ∑ j ∈ Finset.univ.image f, d j • bM j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      have hno : ∀ i : Fin r, f i ≠ j := fun i hi =>
        hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      rw [hzero j hno, zero_smul]
    rw [h2, Finset.sum_image (fun x _ y _ h => f.injective h)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hsnf i, hq i, mul_comm, smul_smul]
  rw [hw_eq]
  exact Submodule.sum_mem N (fun i _ => Submodule.smul_mem N (q i) (bN i).2)

/-- Lattice intersection commutes with reduction modulo all sufficiently large primes
(specifically outside primes dividing `|tors(ℤ^m / (A + C))|`), used in Proposition 2.1. -/
theorem lattice_inter_mod_prime_proof {m : ℕ} (A C : Submodule ℤ (Fin m → ℤ)) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ ℓ : ℕ, Nat.Coprime ℓ T₀ →
      ∀ x ∈ A, ∀ y ∈ C, (∀ i : Fin m, (x i : ZMod ℓ) = (y i : ZMod ℓ)) →
        ∃ z ∈ A ⊓ C, ∀ i : Fin m, (x i : ZMod ℓ) = (z i : ZMod ℓ) := by
  rcases submodule_smith_coprime_saturated (A ⊔ C) with ⟨T₀, hT₀, hsat⟩
  refine ⟨T₀, hT₀, fun ℓ hcop x hxA y hyC hxy => ?_⟩
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have heq : x = y := funext fun i => by simpa using hxy i
    exact ⟨x, ⟨hxA, heq ▸ hyC⟩, fun _ => rfl⟩
  · have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    -- For each coordinate i, ℓ ∣ (x i - y i)
    have hdvd : ∀ i : Fin m, (ℓ : ℤ) ∣ (x i - y i) := by
      intro i
      have h0 : ((x i - y i : ℤ) : ZMod ℓ) = 0 := by
        rw [Int.cast_sub, hxy i, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i - y i) ℓ).mp h0
    choose w hw using hdvd
    have hxy_w : x - y = (ℓ : ℤ) • w := funext fun i => by
      simp [Pi.sub_apply, Pi.smul_apply, hw i]
    have hlw_mem : (ℓ : ℤ) • w ∈ A ⊔ C := by
      rw [← hxy_w]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hyC)
    have hw_mem : w ∈ A ⊔ C := hsat ℓ hℓ1 hcop w hlw_mem
    rcases Submodule.mem_sup.mp hw_mem with ⟨a, haA, c, hcC, hac⟩
    set z : Fin m → ℤ := x - (ℓ : ℤ) • a
    have hzA : z ∈ A := Submodule.sub_mem A hxA (Submodule.smul_mem A _ haA)
    have hz_eq_y : z = y + (ℓ : ℤ) • c := by
      have h1 : x - y = (ℓ : ℤ) • a + (ℓ : ℤ) • c := by
        rw [hxy_w, ← hac, smul_add]
      ext i
      have hi := congrFun h1 i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, z] at hi ⊢
      omega
    have hzC : z ∈ C := by
      rw [hz_eq_y]
      exact Submodule.add_mem C hyC (Submodule.smul_mem C _ hcC)
    refine ⟨z, ⟨hzA, hzC⟩, fun i => ?_⟩
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]

/-- PID / Smith normal form kernel reduction lemma used in Theorem 4.1(b):
for any `ℤ`-linear map `P : (Fin s → ℤ) →ₗ[ℤ] (Fin t → ℤ)`, there exists `b_P ≥ 1`
(the product of the nonzero Smith invariants of `P`) such that for EVERY `n ≥ 1`
(prime or composite) with `Nat.Coprime n b_P`, `ker(P mod n) = (ker P) mod n`. -/
theorem pid_kernel_mod_coprime_proof {s t : ℕ} (P : (Fin s → ℤ) →ₗ[ℤ] (Fin t → ℤ)) :
    ∃ b_P : ℕ, 0 < b_P ∧ ∀ (n : ℕ), 1 ≤ n → Nat.Coprime n b_P →
      ∀ a : Fin s → ZMod n,
        (∀ j : Fin t, ∑ i : Fin s, a i * (P (Pi.single i 1) j : ZMod n) = 0) ↔
          ∃ aZ ∈ LinearMap.ker P, ∀ i : Fin s, (aZ i : ZMod n) = a i := by
  rcases submodule_smith_coprime_saturated (LinearMap.range P) with ⟨b_P, hb_P, hsat⟩
  refine ⟨b_P, hb_P, fun n hn hcop a => ?_⟩
  have hneZero : NeZero n := ⟨by omega⟩
  -- Helper: P v j = ∑ i, v i * P (Pi.single i 1) j
  have hP_expand : ∀ (v : Fin s → ℤ) (j : Fin t),
      P v j = ∑ i : Fin s, v i * P (Pi.single i 1) j := by
    intro v j
    have hv : v = ∑ i : Fin s, v i • Pi.single i (1 : ℤ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro hzero
    -- Lift a : Fin s → ZMod n to a₀ : Fin s → ℤ
    let a₀ : Fin s → ℤ := fun i => ((a i).val : ℤ)
    have ha₀_cast : ∀ i : Fin s, (a₀ i : ZMod n) = a i := fun i => by
      simp [a₀]
    have hdvd : ∀ j : Fin t, (n : ℤ) ∣ P a₀ j := by
      intro j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hP_expand a₀ j, Int.cast_sum]
      simpa [Int.cast_mul, ha₀_cast] using hzero j
    choose w hw using hdvd
    have hPa₀ : P a₀ = (n : ℤ) • w := funext fun j => by
      simp [Pi.smul_apply, hw j]
    have hnw_mem : (n : ℤ) • w ∈ LinearMap.range P := ⟨a₀, hPa₀⟩
    have hw_mem : w ∈ LinearMap.range P := hsat n hn hcop w hnw_mem
    rcases hw_mem with ⟨v₀, hv₀⟩
    set aZ : Fin s → ℤ := a₀ - (n : ℤ) • v₀
    have hker : aZ ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker]
      simp only [aZ, map_sub, map_smul, hPa₀, hv₀, sub_self]
    refine ⟨aZ, hker, fun i => ?_⟩
    simp only [aZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero, ha₀_cast]
  · rintro ⟨aZ, haZ_ker, haZ_cast⟩ j
    have h0 : P aZ j = 0 := congrFun (LinearMap.mem_ker.mp haZ_ker) j
    have hcast : ((P aZ j : ℤ) : ZMod n) = 0 := by rw [h0, Int.cast_zero]
    rw [hP_expand aZ j, Int.cast_sum] at hcast
    simpa [Int.cast_mul, haZ_cast] using hcast

end MixedMumfordTate
