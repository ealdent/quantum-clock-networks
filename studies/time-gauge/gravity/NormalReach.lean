import EraseEnergy

/-! # Three stages of ultralocal directions suffice to generate the flat gradient -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
open Erase
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

/-- The six position integrals used to differentiate the traced force. -/
inductive Probe : L → Prop where
  | volume : Probe metric.v
  | square : Probe squareDensity
  | cube : Probe (metric.v * halfDensity)
  | trace : Probe metricTrace
  | ratio : Probe (metricTrace * metric.w)
  | product : Probe (metric.v * metricTrace)

/-- At most n successive variations of the traced force, and finite real combinations. -/
inductive Reach (b : Integrated) : ℕ → Integrated → Prop where
  | base : Reach b 0 b
  | lift {n x} : Reach b n x → Reach b (n+1) x
  | add {n x y} : Reach b n x → Reach b n y → Reach b n (x+y)
  | scale {n x} (r : ℝ) : Reach b n x → Reach b n (r • x)
  | vary {n x p} : Probe p → Reach b n x → Reach b (n+1) (push p x)

namespace Reach
variable {b x y : Integrated} {n : ℕ}

theorem sub (a : Reach b n x) (d : Reach b n y) : Reach b n (x-y) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ y]
  exact a.add (d.scale _)

theorem unit (a : Reach b n x) : Reach b (n+1) (unitAction x) :=
  (a.vary .volume).scale _

theorem volume (a : Reach b n x) : Reach b (n+1) (volumeAction x) :=
  (a.vary .square).scale _

theorem half (a : Reach b n x) : Reach b (n+1) (halfAction x) :=
  (a.vary .cube).scale _

theorem ratio (a : Reach b n x) : Reach b (n+2) (ratioAction x) :=
  ((((a.vary .ratio).vary .square).sub ((a.vary .square).vary .ratio)).sub
    (a.vary .trace).lift).scale _

theorem trace (a : Reach b n x) : Reach b (n+2) (traceAction x) :=
  ((a.vary .product).lift.scale _).sub
    ((((a.vary .trace).vary .square).sub ((a.vary .square).vary .trace)).scale _)

theorem first (a : Reach b n x) : Reach b (n+2) (polarHalf x) :=
  (a.half.half.sub a.unit.volume).sub (a.volume.lift.scale _)

theorem second (a : Reach b n x) : Reach b (n+3) (polarMixed x) :=
  (a.ratio.volume.sub a.unit.trace).add a.trace.lift

theorem recovery (b : Integrated) : Reach b 3 (recoverGradient b) :=
  (((base (b:=b)).first.vary .trace).add ((base (b:=b)).second.scale _)).scale _

theorem gradient {a : L} (ha : Conformal.NoGrad a) :
    Reach (ofLabel (a - 2*Conformal.curvature)) 3 (ofLabel (gradientTest halfDensity)) := by
  rw [← recover_force ha]
  exact recovery _

end Reach
#print axioms Reach.sub
#print axioms Reach.unit
#print axioms Reach.volume
#print axioms Reach.half
#print axioms Reach.ratio
#print axioms Reach.trace
#print axioms Reach.first
#print axioms Reach.second
#print axioms Reach.recovery
#print axioms Reach.gradient
end ADM.Quantum.NormalField
