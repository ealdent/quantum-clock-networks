import SplitAxialDataRead
import SplitNodeShiftBase
import SplitThreeBetaTop

/-! The longitudinal nodal shift on a metric with one variable diagonal entry. -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}
open Three.BetaTest (movedSite read_moved read_movedD)
variable {z : Raw n} {u : R} {h : Cell n → ℝ}

def long (u : R) : Vec R := fun k => if k = 0 then u else 0

/-- Raw metric `diag(h, 1, 1)` with arbitrary raw momenta. -/
def Shape (z : Raw n) (h : Cell n → ℝ) : Prop :=
  ∀ (x : Cell n) (i j : I), z (x,(i,j),false) = if i = 0 ∧ j = 0 then h x else delta i j

theorem shape_one (hz : AxialData.Flat z) : Shape z 1 := by
  intro x i j
  rw [hz x i j]
  split
  · rename_i e
    simp [e.1, e.2, delta]
  · rfl

theorem Shape.read_q (hz : Shape z h) (x : Cell n) (i j : I) :
    read z x (q i j) = if i = 0 ∧ j = 0 then h x else delta i j := by
  unfold Shape at hz
  simp only [q, symField, read_mul, read_half, read_add, id_eq, read_letter, hz,
    delta_sym j i, and_comm (a := j = 0) (b := i = 0)]
  ring

theorem Shape.read_dq (hz : Shape z h) (x : Cell n) (k i j : I) :
    read z x (dq r1 k i j) =
      if i = 0 ∧ j = 0 then gridDiff n k r1 h x else 0 := by
  unfold Shape at hz
  simp only [dq, symField, read_mul, read_half, read_add, read_diff, read_letter, hz,
    delta_sym j i, and_comm (a := j = 0) (b := i = 0)]
  split
  · change _ = (2 * r1.h n)⁻¹ * (h (x + rot n (arm k r1 n)) - h (x + rot n (-arm k r1 n)))
    ring
  · ring

private theorem sample_long (n : ℕ) (u : R) (k : I) :
    sample n (long u k) = if k = 0 then sample n u else 0 := by
  by_cases h : k = 0
  · rw [long, if_pos h, if_pos h]
  · rw [long, if_neg h, if_neg h]
    funext x
    exact map_zero _

private theorem diff_long (hu : Dispersion.Axial (sample n u)) (i k : I) (x : Cell n) :
    read z x (.step (.diff i r1) (.coeff (long u k))) =
      if k = 0 ∧ i = 0 then gridDiff n 0 r1 (sample n u) x else 0 := by
  change gridDiff n i r1 (sample n (long u k)) x = _
  rw [sample_long]
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl]
    by_cases hi : i = 0
    · subst i
      rw [if_pos ⟨rfl, rfl⟩]
    rw [if_neg (fun h => hi h.2)]
    exact hu.off r1 hi x
  · rw [if_neg hk, map_zero, if_neg (fun h => hk h.1)]
    rfl

private theorem coeff_long (n : ℕ) (u : R) (x : Cell n) (k : I) :
    eval (node n x) (long u k) = if k = 0 then sample n u x else 0 := by
  by_cases h : k = 0 <;> simp [long, sample, h]

/-- The shift reads the metric eight sites along axis zero. Its coefficient and
coefficient derivative are evaluated at the original site. -/
theorem Shape.spatial (hz : Shape z h) (hu : Dispersion.Axial (sample n u)) (x : Cell n) :
    read z x (NodeShift.spatial (long u)) =
      momentumAt z x 0 0 * (sample n u x * gridDiff n 0 r1 h (movedSite x) +
        2 * gridDiff n 0 r1 (sample n u) x * h (movedSite x)) := by
  simp only [NodeShift.spatial, pairE, read_total, read_mul, read_add, read_p, diff_long hu,
    read_coeff, coeff_long, read_moved, read_movedD, hz.read_q, hz.read_dq]
  simp +decide [Fin.sum_univ_three, delta]
  left
  ring

#print axioms long
#print axioms Shape
#print axioms shape_one
#print axioms Shape.read_q
#print axioms Shape.read_dq
#print axioms Shape.spatial

end ADM.Split.AxialLie
