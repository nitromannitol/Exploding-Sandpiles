/-
Copied from Percolation-Rigidity (https://github.com/nitromannitol/Percolation-Rigidity), commit
d5b6dd0b0019636ea3c88ad0f7da087a6ac194c3, file `Rigidity/Percolation/BondFaceContactSelection.lean`,
licensed under the Apache License 2.0.
Changes: the module paths of the imports (`Rigidity.*` becomes `Exploding.Rigidity.*`); the
namespace `LatticeProb.Percolation` of the Lattice-Probability bond model becomes
`Exploding.LatticeBond`.
-/
module

public import Exploding.Rigidity.Percolation.BondFaceSeedSelection

@[expose] public section

/-!
# Selecting separated face contacts

A lower bound on the number of contacts yields a family indexed by a finite
interval whose members occupy different grid cells.
-/

namespace Rigidity.Percolation

open Exploding.LatticeBond

/-- A finite set with at least `m * k ^ d` vertices contains `m` contacts
in different grid cells. -/
theorem exists_contacts_distinct_seedGridIndex {d k m : ℕ} (hk : 0 < k)
    (s : Finset (Vertex d)) (hcard : m * k ^ d ≤ s.card) :
    ∃ x : Fin m → Vertex d, (∀ t, x t ∈ s) ∧
      Function.Injective (fun t => seedGridIndex k (x t)) := by
  classical
  have hp : 0 < k ^ d := pow_pos hk _
  have hm : m ≤ (s.image (seedGridIndex k)).card := by
    apply Nat.le_of_mul_le_mul_right _ hp
    exact hcard.trans (card_le_card_seedGridIndex_mul hk s)
  have hc : Fintype.card (Fin m) ≤ Fintype.card ↥(s.image (seedGridIndex k)) := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have hw (t : Fin m) : ∃ x ∈ s, seedGridIndex k x = (e t : Vertex d) :=
    Finset.mem_image.mp (e t).property
  let x : Fin m → Vertex d := fun t => Classical.choose (hw t)
  have hx (t : Fin m) : x t ∈ s ∧ seedGridIndex k (x t) = (e t : Vertex d) :=
    Classical.choose_spec (hw t)
  refine ⟨x, fun t => (hx t).1, ?_⟩
  intro t u htu
  apply e.injective
  apply Subtype.ext
  exact (hx t).2.symm.trans (htu.trans (hx u).2)

end Rigidity.Percolation
