module

public import Exploding.Support.ASProof2
public import Exploding.Support.LSProofAux
public import Exploding.Support.TimeConstantUnconditional
public import LatticeProb.Sandpile.RadiusConsequences

@[expose] public section

/-!
# Infinite toppling after every site has toppled

If every site topples, a first terminal toppling would leave its site unstable once
each neighbor has toppled at least once more.
-/

open LatticeProb LatticeProb.Sandpile MeasureTheory

namespace Exploding

/-- If every site topples at least once, every parallel odometer is unbounded. -/
theorem infTopple_of_forall_topples {d : ℕ} (hd : 1 ≤ d) (σ : Site d → ℤ)
    (hpos : ∀ x : Site d, ∃ t : ℕ, 0 < podo σ t x) :
    ∀ x : Site d, as2_InfTopple σ x := by
  classical
  apply as2_infTopple_all hd
  by_contra hnone
  have hbounded (x : Site d) : ∃ N : ℕ, ∀ t : ℕ, podo σ t x ≤ (N : ℤ) := by
    have hx := not_exists.mp hnone x
    simpa only [as2_InfTopple, not_forall, not_exists, not_lt] using hx
  let StableAt := fun T x => ∀ t : ℕ, T ≤ t → podo σ t x = podo σ T x
  have hsome : ∃ T : ℕ, ∃ x : Site d, StableAt T x := by
    obtain ⟨N, hN⟩ := hbounded 0
    obtain ⟨T, hT⟩ := eventually_const_of_monotone_le (fun t => podo σ t 0)
      (monotone_nat_of_le_succ (fun t => podo_mono_step σ t 0)) (N : ℤ) hN
    exact ⟨T, 0, hT⟩
  let T := Nat.find hsome
  obtain ⟨x, hx⟩ : ∃ x, StableAt T x := Nat.find_spec hsome
  have hTpos : 0 < T := by
    by_contra! hT
    have hz : T = 0 := by omega
    obtain ⟨t, ht⟩ := hpos x
    have he := hx t (by omega)
    rw [hz, podo_zero] at he
    change podo σ t x = 0 at he
    exact (ne_of_gt ht) he
  let k := T - 1
  have hk : k + 1 = T := by omega
  have hnot (y : Site d) : ¬ StableAt k y := by
    intro h
    exact (Nat.find_min hsome (show k < T by omega)) ⟨y, h⟩
  have hlater (y : Site d) : ∃ t : ℕ, k ≤ t ∧ podo σ k y + 1 ≤ podo σ t y := by
    have h := hnot y
    change ¬ ∀ t : ℕ, k ≤ t → podo σ t y = podo σ k y at h
    push Not at h
    obtain ⟨t, ht, hne⟩ := h
    have hmono := monotone_nat_of_le_succ (fun t => podo_mono_step σ t y) ht
    exact ⟨t, ht, by omega⟩
  obtain ⟨t, ht, hstep⟩ := hlater x
  have hxstep : podo σ k x + 1 ≤ podo σ T x := by
    have hkt : k < t := lt_of_le_of_ne ht fun h => by
      rw [← h] at hstep
      omega
    have htT : T ≤ t := by omega
    rwa [hx t htT] at hstep
  have hconf : 2 * (d : ℤ) ≤ pconf σ k x := by
    by_contra hc
    rw [← hk, podo_succ, ite_eq_right hc] at hxstep
    omega
  have hchange : podo σ T x = podo σ k x + 1 := by
    rw [← hk, podo_succ, ite_eq_left hconf]
  choose tp _htp hp using fun i : Fin d => hlater (x + unit i)
  choose tm _htm hm using fun i : Fin d => hlater (x - unit i)
  let R := max T (Finset.univ.sup fun i => max (tp i) (tm i))
  have hTR : T ≤ R := le_max_left _ _
  have hbound (i : Fin d) : max (tp i) (tm i) ≤ R :=
    (Finset.le_sup (f := fun i => max (tp i) (tm i)) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  have hnbr : nbrSumZ (podo σ k) x + 2 * (d : ℤ) ≤ nbrSumZ (podo σ R) x := by
    unfold nbrSumZ
    have hsum : (∑ i : Fin d, (podo σ k (x + unit i) + podo σ k (x - unit i) + 2)) ≤
        ∑ i : Fin d, (podo σ R (x + unit i) + podo σ R (x - unit i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hplus := (hp i).trans (monotone_nat_of_le_succ
        (fun t => podo_mono_step σ t (x + unit i)) ((le_max_left _ _).trans (hbound i)))
      have hminus := (hm i).trans (monotone_nat_of_le_succ
        (fun t => podo_mono_step σ t (x - unit i)) ((le_max_right _ _).trans (hbound i)))
      omega
    simpa [Finset.sum_add_distrib, mul_comm] using hsum
  have hRconf : 2 * (d : ℤ) ≤ pconf σ R x := by
    simp only [pconf, lap] at hconf ⊢
    rw [hx R hTR, hchange]
    nlinarith
  have hfix := (hx (R + 1) (hTR.trans (Nat.le_succ R))).trans (hx R hTR).symm
  rw [podo_succ, ite_eq_left hRconf] at hfix
  omega

/-- For the Bernoulli background, a finite positive addition at the origin makes every
parallel odometer unbounded almost surely. -/
theorem toyLaw_ae_exists_infTopple (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1) :
    ∀ᵐ η ∂toyLaw d p, ∃ n : ℕ, 1 ≤ n ∧
      ∀ x : Site d, as2_InfTopple
        (fun y => η y + (n : ℤ) * dirac (0 : Site d) y) x := by
  obtain ⟨_, _, _, _, hN⟩ := convergence_of_time_constant_unconditional d hd p hp hp1
  filter_upwards [hN] with η hη
  refine ⟨explosionThreshold η, (as_explosionThreshold_spec η hη.1).1, ?_⟩
  change ∀ x : Site d, as2_InfTopple (explodingPile η) x
  apply infTopple_of_forall_topples (by omega)
  intro x
  exact ⟨(arrival η x).toNat, LSProof.ls_arrival_attained η x (arrival η x).toNat
    (ENat.natCast_toNat (hη.2.1 x)).symm⟩

end Exploding
