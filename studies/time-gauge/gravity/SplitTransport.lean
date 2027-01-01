import SplitTransportPair
import SplitTransportDerivative

/-! The finite Poisson bracket of a transport generator against an arbitrary stencil. -/
noncomputable section
namespace ADM.Split.Transport
open SplitLimit TorusSpace Finset SplitADM Repeat
open Three (metricAt)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

variable {L B : Stencil n}

/-- Full direction for the generator on the left of the Poisson bracket. -/
def phaseDirection (L B : Stencil n) (z : Raw n) : Raw n := fun a =>
  if a.2.2 then B (fun y => momentumAt z y a.2.1.1 a.2.1.2) a.1
  else -L (fun y => metricAt z y a.2.1.1 a.2.1.2) a.1

theorem derivative_full (hB : ∀ f g, mean n (f * L g) = mean n (B f * g))
    (z : Raw n) (e : E) :
    HasDerivAt (fun t => e.grid n (line z (phaseDirection L B z) t))
      (poisson (generator L) (e.grid n) z) 0 := by
  let v := phaseDirection L B z
  have hp : poisson (generator L) (e.grid n) z =
      ∑ s, ∑ a, (coord (e.grid n) (s,a,true) z * v (s,a,true) +
        coord (e.grid n) (s,a,false) z * v (s,a,false)) := by
    simp only [poisson, Finset.mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
    rw [mul_sub, ← mul_assoc, coord_metric hB, ← mul_assoc, coord_momentum]
    simp only [v, phaseDirection, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [hp]
  exact directional_slots e z v

theorem stencil_flat (hL : L 1 = 0) (hz : AxialData.Flat z) (i j : I) :
    L (fun y => metricAt z y i j) = 0 := by
  have he : (fun y => metricAt z y i j) = fun _ => delta i j := by
    funext y
    rw [metricAt, hz y i j, hz y j i, delta_sym j i]
    ring
  rw [he]
  by_cases hij : i = j
  · simp only [delta, if_pos hij]
    exact hL
  · simp only [delta, if_neg hij]
    exact map_zero L

theorem generator_flat (hL : L 1 = 0) (hz : AxialData.Flat z) :
    generator L z = 0 := by
  simp only [generator, stencil_flat hL hz, Pi.zero_apply, mul_zero, sum_const_zero]
  exact map_zero _

theorem phaseDirection_flat (hL : L 1 = 0) (hz : AxialData.Flat z) (B : Stencil n) :
    phaseDirection L B z = drift B z := by
  funext a
  simp only [phaseDirection, drift, stencil_flat hL hz, Pi.zero_apply, neg_zero]

/-- At the identity metric, a stencil killing constants contributes only
the adjoint transport of momentum. -/
theorem derivative (hL : L 1 = 0)
    (hB : ∀ f g, mean n (f * L g) = mean n (B f * g))
    (hz : AxialData.Flat z) (e : E) :
    HasDerivAt (fun t => e.grid n (line z (drift B z) t))
      (poisson (generator L) (e.grid n) z) 0 := by
  have hd := derivative_full hB z e
  rw [phaseDirection_flat hL hz] at hd
  exact hd

theorem bracket (hL : L 1 = 0)
    (hB : ∀ f g, mean n (f * L g) = mean n (B f * g))
    (hz : AxialData.Flat z) (e : E) :
    poisson (generator L) (e.grid n) z =
      deriv (fun t => e.grid n (line z (drift B z) t)) 0 :=
  (derivative hL hB hz e).deriv.symm

#print axioms phaseDirection
#print axioms derivative_full
#print axioms stencil_flat
#print axioms generator_flat
#print axioms phaseDirection_flat
#print axioms derivative
#print axioms bracket
end ADM.Split.Transport
