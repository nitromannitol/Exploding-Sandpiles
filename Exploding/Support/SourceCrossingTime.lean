module

public import Exploding.Support.ArxivCrossingTerminal

@[expose] public section

/-!
# Crossing time with terminal-one condition

The source crossing time uses the first positive all-one time only when the
crossing odometer is eventually one at every site of the cube. On backgrounds
bounded above by the top height of the toy law, this agrees with `crossingTime`.
-/

namespace Exploding

open LatticeProb MeasureTheory
open scoped Classical

variable {d : ℕ}

/-- The first positive all-one time, provided the terminal value is one on the cube. -/
noncomputable def sourceCrossingTime (η : Site d → ℤ) (k : ℕ) (i : Fin d)
    (z : Site d) : ℕ∞ :=
  if ∀ x ∈ cube d k, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → crossOdo η k i z t x = 1 then
    crossingTime η k i z
  else ⊤

/-- A finite deadline requires both terminal value one and a positive all-one witness. -/
theorem sourceCrossingTime_le_iff (η : Site d → ℤ) (k : ℕ) (i : Fin d)
    (z : Site d) (m : ℕ) :
    sourceCrossingTime η k i z ≤ (m : ℕ∞) ↔
      (∀ x ∈ cube d k, ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        crossOdo η k i z t x = 1) ∧
      (∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧
        ∀ x ∈ cube d k, crossOdo η k i z n x = 1) := by
  by_cases h : ∀ x ∈ cube d k, ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      crossOdo η k i z t x = 1
  · rw [sourceCrossingTime, ite_eq_left h, crossingTime_le_iff]
    exact ⟨fun hw => ⟨h, hw⟩, And.right⟩
  · rw [sourceCrossingTime, ite_eq_right h]
    exact ⟨fun htop => (ENat.natCast_ne_top m (top_le_iff.mp htop)).elim,
      fun hboth => (h hboth.1).elim⟩

/-- Under the upper height bound the source and positive first-hit crossing times agree. -/
theorem sourceCrossingTime_eq_crossingTime (η : Site d → ℤ)
    (hη : ∀ x : Site d, η x ≤ 2 * (d : ℤ) - 1)
    (k : ℕ) (i : Fin d) (z : Site d) :
    sourceCrossingTime η k i z = crossingTime η k i z := by
  by_cases h : ∀ x ∈ cube d k, ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      crossOdo η k i z t x = 1
  · simp only [sourceCrossingTime, ite_eq_left h]
  · have hno : ¬ ∃ n : ℕ, 1 ≤ n ∧
        ∀ x ∈ cube d k, crossOdo η k i z n x = 1 :=
      fun hw => h ((crossOdo_terminal_one_iff η hη k i z).2 hw)
    have htop : crossingTime η k i z = ⊤ := by
      apply le_antisymm le_top
      unfold crossingTime
      apply le_sInf
      rintro t ⟨n, rfl, hn, hhit⟩
      exact (hno ⟨n, hn, hhit⟩).elim
    simp only [sourceCrossingTime, ite_eq_right h, htop]

/-- Under the toy law, the two crossing times agree simultaneously for all seeds and scales. -/
theorem toyLaw_ae_sourceCrossingTime_eq_crossingTime (d : ℕ) (hd : 2 ≤ d)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∀ᵐ η ∂(toyLaw d p), ∀ (k : ℕ) (i : Fin d) (z : Site d),
      sourceCrossingTime η k i z = crossingTime η k i z := by
  filter_upwards [toyLaw_ae_height_bounds d hd p hp hp1] with η hη
  intro k i z
  exact sourceCrossingTime_eq_crossingTime η (fun x => (hη x).2) k i z

/-- The almost-sure equality also holds simultaneously for every translated background. -/
theorem toyLaw_ae_sourceCrossingTime_eq_crossingTime_shift (d : ℕ) (hd : 2 ≤ d)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∀ᵐ η ∂(toyLaw d p), ∀ (a : Site d) (k : ℕ) (i : Fin d) (z : Site d),
      sourceCrossingTime (fun x => η (x + a)) k i z =
        crossingTime (fun x => η (x + a)) k i z := by
  filter_upwards [toyLaw_ae_height_bounds d hd p hp hp1] with η hη
  intro a k i z
  exact sourceCrossingTime_eq_crossingTime _ (fun x => (hη (x + a)).2) k i z

end Exploding
