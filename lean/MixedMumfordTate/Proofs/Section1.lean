-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import MixedMumfordTate.Defs.MixedMotive

@[expose] public section

namespace MixedMumfordTate

/-- Proposition 1.2 (`prop:rational`): After a single finite extension `F / K`, all `Γ_p`
preserve `Λ_p` and have Zariski closure `G_{ℚ_p}`, and both properties persist over every
further finite extension `F' ≥ F`. -/
theorem proposition_1_2_rational_proof (T : FieldExtensionTower) (h : Prop12CitedInputs T) :
    ∃ F : T.Ext, ∀ F' : T.Ext, F ≤ F' →
      ∀ p : Nat.Primes, h.PreservesLattice F' p ∧ h.ZariskiClosureEqG F' p := by
  rcases h.barez_enlarged_component_killed with ⟨F₀, hF₀⟩
  -- For every finite subset S ⊆ affine_lattice_bad_primes, find F_S ≥ F₀ stabilizing all p ∈ S
  have hfin : ∀ S : Finset Nat.Primes, S ⊆ h.affine_lattice_bad_primes →
      ∃ F_S : T.Ext, F₀ ≤ F_S ∧ ∀ p ∈ S, h.PreservesLattice F_S p := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨F₀, le_rfl, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | @insert q S hqS ih =>
      intro hsub
      have hS_sub : S ⊆ h.affine_lattice_bad_primes :=
        Finset.Subset.trans (Finset.subset_insert q S) hsub
      rcases ih hS_sub with ⟨F_S, hF₀_le, hS_pres⟩
      have hq_bad : q ∈ h.affine_lattice_bad_primes := hsub (Finset.mem_insert_self q S)
      rcases h.lattice_open_stabilizer q hq_bad with ⟨F_q, hFq_pres⟩
      refine ⟨T.join F_S F_q, le_trans hF₀_le (T.le_join_left F_S F_q), fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact h.preserves_mono (T.le_join_right F_S F_q) hFq_pres
      · exact h.preserves_mono (T.le_join_left F_S F_q) (hS_pres p hpS)
  rcases hfin h.affine_lattice_bad_primes (Finset.Subset.refl _) with ⟨F, hF₀_le, hbad_pres⟩
  refine ⟨F, fun F' hle p => ⟨?_, ?_⟩⟩
  · by_cases hp : p ∈ h.affine_lattice_bad_primes
    · exact h.preserves_mono hle (hbad_pres p hp)
    · exact h.lattice_stable_outside p hp F'
  · exact h.project_enlarged_to_M (h.closure_enlarged_mono (le_trans hF₀_le hle) (hF₀ p))

end MixedMumfordTate
