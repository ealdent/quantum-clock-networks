import GowdyVolumeSubtractDiverges

/-! # Optimal subtraction and the regulated volume clock

Among all subtractions preserving the geometric speed floor, the ground
subtraction maximizes every cumulative left probability. Any strict
increase of integrated subtraction is visible at some threshold on
each nonzero packet. On the actual rotor it removes a positive action
throughout every nondegenerate forward interval.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeFlow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open VolumeGraph VolumeRotor
variable {A : Model E} (d e : Cut A)

theorem Cut.mass_order {a b : ℝ} (he : d.action a b ≤ e.action a b) (c : ℝ) (x : Kin E) :
    mass c ((history d.model).U a b x) ≤ mass c ((history e.model).U a b x) := by
  rw [d.history_eq,e.history_eq]
  exact mass_antitone c ((history A).U a b x) (neg_le_neg he)

theorem Cut.mass_strict {a b : ℝ} (he : d.action a b < e.action a b) {x : Kin E} (hx : x ≠ 0) :
    ∃ c : ℝ, mass c ((history d.model).U a b x) < mass c ((history e.model).U a b x) := by
  have hn : (history e.model).U a b x ≠ 0 := by
    rw [← norm_ne_zero_iff,LinearIsometryEquiv.norm_map,norm_ne_zero_iff]
    exact hx
  have hs := run_strict (sub_pos.mpr he) hn
  rw [e.history_eq,← run_add,show e.action a b - d.action a b + -e.action a b =
    -d.action a b by ring,← d.history_eq,← e.history_eq] at hs
  exact hs

theorem Cut.mass_iff {a b : ℝ} {x : Kin E} (hx : x ≠ 0) :
    (∀ c : ℝ, mass c ((history d.model).U a b x) ≤ mass c ((history e.model).U a b x)) ↔
      d.action a b ≤ e.action a b := by
  refine ⟨fun h => le_of_not_gt fun hg => ?_,fun he c => d.mass_order e he c x⟩
  obtain ⟨c,hc⟩ := e.mass_strict d hg hx
  exact hc.not_ge (h c)

theorem optimal_mass [Nontrivial E] {a b : ℝ} (hab : a ≤ b) (c : ℝ) (x : Kin E) :
    mass c ((history d.model).U a b x) ≤ mass c ((history (optimal A).model).U a b x) := by
  apply d.mass_order
  exact intervalIntegral.integral_mono_on hab (d.cont.intervalIntegrable a b)
    ((optimal A).cont.intervalIntegrable a b) (fun t _ => maximal A d t)

theorem optimal_gain [Nontrivial E] (B : Model E) {a b D : ℝ} (hab : a ≤ b)
    (hl : ∀ t ∈ Icc a b, ∀ x, D * ‖x‖^2 ≤ (⟪x,B.C t x⟫_ℂ).re) :
    (b-a)*D ≤ (optimal B).action a b := by
  have he : (∫ _ in a..b, D) ≤ (optimal B).action a b :=
    intervalIntegral.integral_mono_on hab (intervalIntegrable_const)
      ((optimal B).cont.intervalIntegrable a b)
      (fun t ht => (le_ground B t D).mpr (hl t ht))
  rwa [intervalIntegral.integral_const,smul_eq_mul] at he

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar : ℝ)
local notation "L" => lattice N m δ η hbar

theorem physical_nontrivial : Nontrivial (fixed L) := by
  refine ⟨pinned N m δ η hbar,0,?_⟩
  rw [← norm_ne_zero_iff,pinned_norm]
  exact one_ne_zero

def rotorCut (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    Cut (physical (lattice N m δ η hbar)) :=
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  optimal (physical (lattice N m δ η hbar))

theorem rotor_gain (hN : 2 ≤ N) (hm : 3 ≤ m) {a b : ℝ} (hab : a ≤ b) :
    (b-a) * ((N:ℝ)^2 * gap δ hbar a) ≤ (rotorCut N m δ η hbar).action a b := by
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  apply optimal_gain (physical L) hab
  intro t ht x
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (gap_mono δ hbar ht.1) (sq_nonneg _)) (sq_nonneg _)).trans
    (rotor_physical_lower δ η hbar t hN hm x)

theorem rotor_mesh_gain {r u : ℝ} (hr : 0 < r) (hu : 0 < u) (hh : u ≤ |hbar|)
    (hN : 2 ≤ N) (hd : 0 < δ) (hsmall : δ ≤ r) (hspan : 8*r ≤ (m:ℝ)*δ)
    {a b : ℝ} (hab : a ≤ b) :
    (b-a) * ((N:ℝ)^2 * meshGap r u a) ≤ (rotorCut N m δ η hbar).action a b := by
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  apply optimal_gain (physical L) hab
  intro t ht x
  exact physical_mesh_lower δ η hbar t hr hu hh ht.1 hN hd hsmall hspan x

theorem rotor_strict (hN : 2 ≤ N) (hm : 3 ≤ m) (hδ : δ ≠ 0) (hh : hbar ≠ 0)
    {a b : ℝ} (hab : a < b) {x : Kin (fixed L)} (hx : x ≠ 0) :
    ∃ c : ℝ, mass c ((history (physical L)).U a b x) <
      mass c ((history (rotorCut N m δ η hbar).model).U a b x) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hg := gap_pos δ hbar a hδ hh
  have ht := sub_pos.mpr hab
  exact (rotorCut N m δ η hbar).strict
    (lt_of_lt_of_le (by positivity) (rotor_gain δ η hbar hN hm hab.le)) hx

#print axioms Cut.mass_order
#print axioms Cut.mass_strict
#print axioms Cut.mass_iff
#print axioms optimal_mass
#print axioms optimal_gain
#print axioms physical_nontrivial
#print axioms rotorCut
#print axioms rotor_gain
#print axioms rotor_mesh_gain
#print axioms rotor_strict

end ADM.Gowdy.VolumeSubtract
