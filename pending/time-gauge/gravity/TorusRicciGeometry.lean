import TorusRicciMatrix

/-! # Curvature of a spacetime metric on the temporal and three torus coordinates -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

abbrev Axis := Option I
abbrev Event := ℝ × Point
abbrev Field := Event → ℝ
abbrev Form := Axis → Axis → Field
abbrev Symbols := Axis → Axis → Axis → Field

/-- Time and spatial coordinate derivatives. -/
def partialD : Axis → Field → Field
  | none, f, (t,x) => deriv (fun r => f (r,x)) t
  | some i, f, (t,x) => fderiv ℝ (fun y => f (t,y)) x (axis i)

/-- Inverse condition for spacetime components at a single event. -/
def Reciprocal (q b : Form) (p : Event) : Prop :=
  ∀ i j, ∑ k, b i k p * q k j p = if i = j then 1 else 0

/-- The Christoffel formula, with i the upper index. -/
def christoffel (q b : Form) : Symbols := fun i j k p =>
  (∑ l, b i l p * (partialD j (q l k) p + partialD k (q l j) p -
    partialD l (q j k) p)) / 2

/-- Rⁱⱼₖₗ, with the curvature sign matching the project's ADM convention. -/
def curvature (G : Symbols) (i j k l : Axis) (p : Event) :=
  partialD k (G i j l) p - partialD l (G i j k) p +
  ∑ a, (G a j l p * G i k a p - G a j k p * G i l a p)

def contraction (G : Symbols) : Form := fun i j p => ∑ k, curvature G k i k j p

def ric (q b : Form) : Form := contraction (christoffel q b)

theorem partialD_spatial (f : ℝ → ℝ) (t : ℝ) (x : Point) (i : I) :
    partialD (some i) (fun p => f p.1) (t,x) = 0 := by simp [partialD]

theorem partialD_time (f : ℝ → ℝ) (t : ℝ) (x : Point) :
    partialD none (fun p => f p.1) (t,x) = deriv f t := rfl

/-- Nearby equality on all the spatial slices implies equality of
the coordinate derivative at this event. -/
theorem partialD_eq {f g : Field} {t : ℝ}
    (he : ∀ᶠ r in 𝓝 t, ∀ x, f (r,x) = g (r,x)) (i : Axis) (x : Point) :
    partialD i f (t,x) = partialD i g (t,x) := by
  cases i with
  | none =>
    have h : (fun r => f (r,x)) =ᶠ[𝓝 t] fun r => g (r,x) := he.mono fun r hr => hr x
    exact h.deriv_eq
  | some i =>
    simp only [partialD,he.self_of_nhds]

theorem christoffel_eq {q q' b b' : Form} {t : ℝ}
    (he : ∀ᶠ r in 𝓝 t, ∀ x i j, q i j (r,x) = q' i j (r,x))
    (hi : ∀ x i j, b i j (t,x) = b' i j (t,x))
    (x : Point) (i j k : Axis) : christoffel q b i j k (t,x) = christoffel q' b' i j k (t,x) := by
  have hd (i j k : Axis) : partialD i (q j k) (t,x) = partialD i (q' j k) (t,x) :=
    partialD_eq (he.mono fun r hr y => hr y j k) i x
  simp only [christoffel,hi,hd]

theorem curvature_eq {G G' : Symbols} {t : ℝ}
    (he : ∀ᶠ r in 𝓝 t, ∀ x i j k, G i j k (r,x) = G' i j k (r,x))
    (x : Point) (i j k l : Axis) : curvature G i j k l (t,x) = curvature G' i j k l (t,x) := by
  have hd (i j k l : Axis) : partialD i (G j k l) (t,x) = partialD i (G' j k l) (t,x) :=
    partialD_eq (he.mono fun r hr y => hr y j k l) i x
  simp only [curvature,he.self_of_nhds,hd]

def block (h : ℝ → ℝ) (q : ℝ → M) : Form
  | none, none, p => h p.1
  | some i, some j, p => q p.1 i j
  | _, _, _ => 0

namespace Slice
variable (m : Slice)

def metric : Form := block (fun t => -(m.N t)^2) m.q
def inverse : Form := block (fun t => -((m.N t)^2)⁻¹) m.b

/-- All connection coefficients as functions of the mixed expansion,
the covariant expansion and the logarithmic derivative of the lapse. -/
def G : Symbols
  | none, none, none, p => m.a p.1
  | none, some i, some j, p => m.E p.1 i j
  | some i, none, some j, p => m.D p.1 i j
  | some i, some j, none, p => m.D p.1 i j
  | _, _, _, _ => 0

variable {m} {t Λ : ℝ}

theorem Canonical.reciprocal (h : m.Canonical Λ t) (x : Point) :
    Reciprocal m.metric m.inverse (t,x) := by
  intro i j
  unfold Slice.metric Slice.inverse
  cases i <;> cases j <;>
    simp [Fintype.sum_option,block,h.sign]
  rename_i i j
  simpa only [Matrix.mul_apply,Matrix.one_apply] using
    congrArg (fun A : M => A i j) h.inv

theorem Canonical.reverse_reciprocal (h : m.Canonical Λ t) (x : Point) :
    Reciprocal m.inverse m.metric (t,x) := by
  intro i j
  unfold Slice.metric Slice.inverse
  cases i <;> cases j <;>
    simp [Fintype.sum_option,block,h.sign]
  rename_i i j
  simpa only [Matrix.mul_apply,Matrix.one_apply] using
    congrArg (fun A : M => A i j) h.reverse

end Slice

#print axioms partialD_eq
#print axioms Slice.Canonical.reciprocal
#print axioms Slice.Canonical.reverse_reciprocal
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
