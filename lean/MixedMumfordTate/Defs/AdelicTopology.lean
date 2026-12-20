-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

@[expose] public section

namespace MixedMumfordTate

/-- Explicit positive finite index predicate: avoids Mathlib's convention `index = 0` for
infinite index. -/
def HasPositiveBoundedIndex {G : Type*} [Group G] (H : Subgroup G) (B : ℕ) : Prop :=
  0 < H.index ∧ H.index ≤ B

/-- Finite-adelic restricted product `Πʳ p : Nat.Primes, [G p, K p]` with respect to
the cofinite filter and integral subgroups `K p ≤ G p`. -/
abbrev FiniteAdeles (G : Nat.Primes → Type*) [∀ p, Group (G p)]
    (K : ∀ p, Subgroup (G p)) : Type _ :=
  RestrictedProduct (fun p : Nat.Primes => G p) (fun p => (K p : Set (G p))) Filter.cofinite

/-- A subgroup `H` of `FiniteAdeles G K` contains `∏_{p ∉ S} K_p` embedded with identity
at the finite set `S` of primes (Theorem 1.1(3)). -/
def ContainsIntegralTail {G : Nat.Primes → Type*} [∀ p, Group (G p)]
    {K : ∀ p, Subgroup (G p)} (H : Subgroup (FiniteAdeles G K)) (S : Finset Nat.Primes) : Prop :=
  ∀ x : FiniteAdeles G K, (∀ p ∈ S, x p = 1) → (∀ p ∉ S, x p ∈ K p) → x ∈ H

/-- Local unit quotient modeling `ℤ_p^× / (ℤ_p^×)^2`-detecting units: `(ZMod 8)ˣ` at `p = 2`
and `(ZMod p)ˣ` at odd primes `p`. -/
def CyclotomicUnitLocal (p : Nat.Primes) : Type :=
  if p.1 = 2 then (ZMod 8)ˣ else (ZMod p.1)ˣ

instance instCommGroupCyclotomicUnitLocal (p : Nat.Primes) :
    CommGroup (CyclotomicUnitLocal p) := by
  unfold CyclotomicUnitLocal
  split_ifs <;> infer_instance

instance instFiniteCyclotomicUnitLocal (p : Nat.Primes) :
    Finite (CyclotomicUnitLocal p) := by
  unfold CyclotomicUnitLocal
  have : NeZero p.1 := ⟨p.2.ne_zero⟩
  split_ifs <;> infer_instance

instance instDiscreteTopCyclotomicUnitLocal (p : Nat.Primes) :
    TopologicalSpace (CyclotomicUnitLocal p) := ⊥

instance instDiscreteTopologyCyclotomicUnitLocal (p : Nat.Primes) :
    DiscreteTopology (CyclotomicUnitLocal p) := ⟨rfl⟩

/-- Local multiplicative group `Multiplicative ℤ × CyclotomicUnitLocal p` modeling `ℚ_p^×`
modulo higher principal units (valuation factor times residual unit factor). -/
abbrev CyclotomicLocalGroup (p : Nat.Primes) : Type :=
  Multiplicative ℤ × CyclotomicUnitLocal p

instance instDiscreteTopCyclotomicLocalGroup (p : Nat.Primes) :
    TopologicalSpace (CyclotomicLocalGroup p) := ⊥

instance instDiscreteTopologyCyclotomicLocalGroup (p : Nat.Primes) :
    DiscreteTopology (CyclotomicLocalGroup p) := ⟨rfl⟩

instance instIsTopGroupCyclotomicLocalGroup (p : Nat.Primes) :
    IsTopologicalGroup (CyclotomicLocalGroup p) := {}

/-- The integral unit subgroup `{1} × CyclotomicUnitLocal p ≤ CyclotomicLocalGroup p`. -/
def cyclotomicLocalUnits (p : Nat.Primes) : Subgroup (CyclotomicLocalGroup p) where
  carrier := {x | x.1 = 1}
  mul_mem' {a b} ha hb := by change a.1 * b.1 = 1; rw [ha, hb, mul_one]
  one_mem' := rfl
  inv_mem' {a} ha := by change a.1⁻¹ = 1; rw [ha, inv_one]

/-- The local subgroup of squares inside `CyclotomicUnitLocal p`. -/
def cyclotomicSquareLocal (p : Nat.Primes) : Subgroup (CyclotomicUnitLocal p) where
  carrier := {x | ∃ y : CyclotomicUnitLocal p, y ^ 2 = x}
  mul_mem' := by
    rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    exact ⟨y₁ * y₂, mul_pow y₁ y₂ 2⟩
  one_mem' := ⟨1, one_pow 2⟩
  inv_mem' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y⁻¹, inv_pow y 2⟩

/-- Finite-adelic model of `𝔾_m(𝔸_f)` via `FiniteAdeles`. -/
abbrev CyclotomicAdeles : Type :=
  FiniteAdeles CyclotomicLocalGroup cyclotomicLocalUnits

/-- The adelic subgroup `∏_p (ℤ_p^×)^2` inside `CyclotomicAdeles`. Any actual `ℚ(2)` Galois
image over an arbitrary base field or further finite extension is contained in this subgroup. -/
def cyclotomicSquareAdelic : Subgroup CyclotomicAdeles where
  carrier := {x | ∀ p : Nat.Primes,
    x p ∈ cyclotomicLocalUnits p ∧ (x p).2 ∈ cyclotomicSquareLocal p}
  mul_mem' {_ _} ha hb p :=
    ⟨(cyclotomicLocalUnits p).mul_mem (ha p).1 (hb p).1,
     (cyclotomicSquareLocal p).mul_mem (ha p).2 (hb p).2⟩
  one_mem' p := ⟨(cyclotomicLocalUnits p).one_mem, (cyclotomicSquareLocal p).one_mem⟩
  inv_mem' {_} ha p :=
    ⟨(cyclotomicLocalUnits p).inv_mem (ha p).1,
     (cyclotomicSquareLocal p).inv_mem (ha p).2⟩

end MixedMumfordTate
