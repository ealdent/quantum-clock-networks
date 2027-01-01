import SliceDeform

/-! # Local surface, plot and velocity conditions at finitely many spatial labels -/
noncomputable section
namespace ADM.Slice
open Filter
open scoped ContDiff Topology

/-- Only the germs at the selected labels have to be admissible. -/
def Good (f : Frame) (S : Finset X) (E : Surface) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ E y ∧ jet E y ∈ f.dom

/-- Joint smoothness holds on a neighborhood, in the full product of parameter and space. -/
def Plot (S : Finset X) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Y : P → Surface) (p : P) : Prop :=
  ∀ x ∈ S, ∀ᶠ q in 𝓝 (p,x), ContDiffAt ℝ ∞ (Function.uncurry Y) q

def Regular (S : Finset X) (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (U : X → B) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ U y

/-- Spatial germs of the first velocities agree, without a global equality requirement. -/
def SameVelocity (S : Finset X) (Y Z : ℝ → Surface) : Prop :=
  ∀ x ∈ S, (fun y => deriv (fun r => Y r y) 0) =ᶠ[𝓝 x] (fun y => deriv (fun r => Z r y) 0)

theorem Good.regular {f : Frame} {S : Finset X} {E : Surface} (h : Good f S E) :
    Regular S V E :=
  fun x hx => (h x hx).mono fun _ hy => hy.1

#print axioms Good.regular

end ADM.Slice
