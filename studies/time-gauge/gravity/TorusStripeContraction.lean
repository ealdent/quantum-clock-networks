import TorusStripeWeyl

/-! # Four-dimensional curvature without a choice of observer -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf Axis path riemann start)
open Homogeneous (ADMAt)
open Helix (constField eval_constField)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u} {F : ℝ → Leaf}

open EinsteinKinetic (scaled_b T_scale)

/-- A rank-(1,3) array in the normal and spatial coordinate frame. -/
abbrev Four := Axis → Axis → Axis → Axis → ℝ

/-- Totally contracted Lorentzian square, lowering the first index of
the second copy and raising its other three. -/
def dual (m w : Axis → Axis → ℝ) (T : Four) (i j k l : Axis) : ℝ :=
  ∑ a, m i a * ∑ b, w j b * ∑ c, w k c * ∑ d, w l d * T a b c d

def square4 (m w : Axis → Axis → ℝ) (T : Four) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, T i j k l * dual m w T i j k l

/-- On these Einstein trajectories Λ=3H². Subtract the constant-curvature
part of Riemann to obtain Cⁱⱼₖₗ. -/
def tensor4 (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (x : Point) : Four := fun i j k l =>
  Spacetime.Geometry.riemann b γ τ x i j k l - H^2 *
    ((if i = k then Spacetime.Geometry.metric b γ τ x l j else 0) -
     (if i = l then Spacetime.Geometry.metric b γ τ x k j else 0))

def scalar4 (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (x : Point) : ℝ :=
  square4 (Spacetime.Geometry.metric b γ τ x) (Spacetime.Geometry.inverse u γ τ x)
    (tensor4 b γ τ x)

def components (H : ℝ) (F : ℝ → Leaf) (x : Point) : Four := fun i j k l =>
  eval x (riemann F i j k l) - H^2 *
    ((if i = k then eval x ((F 0).metric l j) else 0) -
     (if i = l then eval x ((F 0).metric k j) else 0))

theorem tensor4_eq (hg : ∀ᶠ t in 𝓝 τ, ADMAt b γ t) (x : Point) :
    tensor4 b γ τ x = components H (path b γ τ) x := by
  funext i j k l
  rw [tensor4,components,Spacetime.Geometry.riemann_eq hg,Spacetime.Riemann,
    Spacetime.curvature_eq (Spacetime.coefficients_eq hg),start]
  simp only [Spacetime.Geometry.metric,Spacetime.metric_components]

def sig : Axis → ℝ | none => -1 | some _ => 1
def scale4 (s : ℝ) : Axis → ℝ | none => 1 | some _ => Real.exp (2*s)
def parity (i j k l : Axis) := sig i * sig j * sig k * sig l
def term4 (s : ℝ) (T : Four) (i j k l : Axis) :=
  parity i j k l *
    (scale4 s i * scale4 (-s) j * scale4 (-s) k * scale4 (-s) l * (T i j k l)^2)

theorem scale4_pos (s : ℝ) (i : Axis) : 0 < scale4 s i := by
  cases i <;> simp [scale4,Real.exp_pos]

theorem diagonal (hd : Ball s u.t (data s H p)) (hi : γ 0 = data s H p)
    (b : Gauge u) (x : Point) (i j : Axis) :
    Spacetime.Geometry.metric b γ 0 x i j = (if i=j then sig i * scale4 s i else 0) ∧
    Spacetime.Geometry.inverse u γ 0 x i j = (if i=j then sig i * scale4 (-s) i else 0) := by
  have hq : (leaf b (γ 0)).m.q = Real.exp (2*s) • (delta : Tensor R) := by
    rw [hi]; exact actual_metric hd
  have hw : (leaf b (γ 0)).m.b = Real.exp (2 * -s) • (delta : Tensor R) := by
    change (g (u.z (γ 0))).b = _
    rw [hi,Atlas.z,show (data s H p).1 = s from rfl,scaled_b,core hd,
      HJ.origin_inverse,T_scale,mul_neg]
    rfl
  rw [Spacetime.Geometry.metric,Spacetime.metric_components,
    Spacetime.Geometry.inverse_eq b]
  cases i <;> cases j <;> simp [Leaf.metric,Leaf.inverse,hq,hw,sig,scale4,delta,apply_ite]
  tauto

theorem diagonal_form (hg : ∀ᶠ t in 𝓝 0, ADMAt b γ t)
    (hi : γ 0 = data s H p) (x : Point) :
    scalar4 b γ 0 x =
      ∑ i, ∑ j, ∑ k, ∑ l, term4 s (components H (path b γ 0) x) i j k l := by
  have hd := hg.self_of_nhds.inside
  rw [hi] at hd
  have h := diagonal hd hi b x
  rw [scalar4,tensor4_eq hg,square4]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [dual,fun a b => (h a b).1,fun a b => (h a b).2,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,term4,parity]
  ring

#print axioms tensor4_eq
#print axioms diagonal_form

end ADM.Quantum.TorusAtlas.Stripe
