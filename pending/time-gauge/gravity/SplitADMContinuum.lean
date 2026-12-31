import SplitADMPositive
import SplitLimitReplace

/-!
Polynomial continuation from the open positive cone. Each affine ray
through the identity metric remains admissible for small parameter.
No inversion or square root at a singular metric enters these conclusions.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def C (f : R) : SplitLimit.Tree Slot := .leaf (normal f)
def D (X : Vec R) : SplitLimit.Tree Slot := .leaf (shift X)
def B (f m : R) : SplitLimit.Tree Slot := .leaf (betaShift f m)

theorem raw_bundle (x : Data) : bundle (raw x false) (raw x true) = x := by
  funext j
  obtain ⟨⟨i,k⟩,b⟩ := j
  cases b <;> rfl

theorem metric_bundle {q : Tensor R} (hq : Sym q) (P : Tensor R) :
    metric (bundle q P) = q := project_eq hq

theorem momentum_bundle (q : Tensor R) {P : Tensor R} (hp : Sym P) :
    momentum (bundle q P) = P := project_eq hp

theorem metric_ray (x v : Data) (t : ℝ) :
    metric (fun j => x j + t • v j) = metric x + t • metric v := by
  have e := metric_line x (raw v false) (raw v true) t
  rw [raw_bundle] at e
  exact e

theorem admissible_rays (v : Data) :
    ∀ᶠ t : ℝ in 𝓝 0, Quantum.Admissible (metric (fun j => bundle delta 0 j + t • v j)) := by
  have h : Quantum.Admissible delta := Quantum.admissible (Quantum.flat 0)
  simp only [metric_ray, metric_bundle delta_sym]
  exact Quantum.admissible_line h (metric_sym v)

theorem extend {s t : SplitLimit.Tree Slot}
    (h : ∀ (z : Quantum.Q) (x : Data), metric x = (Quantum.g z).q →
      s.continuum x = t.continuum x) :
    s.continuum = t.continuum := by
  apply Tree.continuum_of_rays (bundle delta 0)
  intro v
  filter_upwards [admissible_rays v] with a ha
  exact h (Quantum.config _ 0 ha) _ rfl

/-- Full normal bracket with the polynomial metric shift, including
all derivatives of that shift in the Lie derivative. -/
theorem CC (f m : R) :
    (Tree.fork (C f) (C m)).continuum = (B f m).continuum :=
  extend fun z x hx => normal_normal_at z x hx f m

/-- The sign is for D on the left. The external density has weight -5. -/
theorem DC (X : Vec R) (f : R) :
    (Tree.fork (D X) (C f)).continuum = (C (lapseRate X f)).continuum :=
  extend fun z x hx => shift_normal_at z x hx X f

theorem DD (X Y : Vec R) :
    (Tree.fork (D X) (D Y)).continuum = (D (chart.br X Y)).continuum :=
  funext (shift_shift X Y)

theorem normal_normal (f m : R) (x : Data) :
    pb (normal f) (normal m) x = avg (pair (momentum x)
      (lie chart (beta chart (metric x) f m) (metric x))) := by
  have e : pb (normal f) (normal m) x = gen (betaShift f m) x := congrFun (CC f m) x
  rw [e, gen, val_betaShift]

theorem shift_normal (X : Vec R) (f : R) (x : Data) :
    pb (shift X) (normal f) x =
      avg (lapseRate X f * density chart (metric x) (momentum x)) := by
  have e : pb (shift X) (normal f) x = gen (normal (lapseRate X f)) x := congrFun (DC X f) x
  rw [e, gen, val_normal]

#print axioms raw_bundle
#print axioms metric_bundle
#print axioms momentum_bundle
#print axioms metric_ray
#print axioms admissible_rays
#print axioms extend
#print axioms CC
#print axioms DC
#print axioms DD
#print axioms normal_normal
#print axioms shift_normal

end ADM.SplitADM
