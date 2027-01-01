import HorizontalGaugeSmoothing

/-! # Primitive values and responses on arbitrary metric position laws -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded

def valueAt (v f : ℝ) (k : Kind) :=
  input (fun _ => linear v f) (fun _ => fixedPart v f) (fun _ => target v f) (k,0)

def rateAt (v f : ℝ) (k : Kind) :=
  change (fun _ => linear v f) (fun _ => target v f) (fun _ => sat f) (k,0)

theorem pointwise_bound {v f : ℝ} (hv : 0 < v) (hf : 0 < f) (k : Kind) :
    |valueAt v f k| ≤ cap k ∧ |rateAt v f k| ≤ cap k := by
  exact caps (U:=fun _ => linear v f) (Y:=fun _ => target v f)
    (a:=fun _ => sat f) (b:=fun _ => fixedPart v f)
    (fun _ => sat_pos hf) (fun _ => sat_pos (mul_pos (mul_pos hv hv) hf)) (k,0)

theorem continuous_at {v f : V → ℝ} (cv : Continuous v) (cf : Continuous f)
    (hv : ∀ x, 0 < v x) (hf : ∀ x, 0 < f x) (k : Kind) :
    Continuous (fun x => valueAt (v x) (f x) k) ∧
    Continuous (fun x => rateAt (v x) (f x) k) := by
  have hp : ∀ n, 0 < decay n := decay_pos
  cases k <;>
    simp only [valueAt,rateAt,input,change,clip,mark,slope0,speed0,speed,factor,
      linear,fixedPart,target,sat] <;>
    constructor <;> fun_prop (disch:=intro x; first
      | exact (hf x).ne'
      | have := hv x; have := hf x; positivity
      | rename_i n; have := hp n; positivity)

theorem measurable_at {Ω : Type} [MeasurableSpace Ω] {v f : Ω → ℝ}
    (cv : Measurable v) (cf : Measurable f) (k : Kind) :
    Measurable (fun x => valueAt (v x) (f x) k) ∧
    Measurable (fun x => rateAt (v x) (f x) k) := by
  cases k <;>
    simp only [valueAt,rateAt,input,change,clip,mark,slope0,speed0,speed,factor,
      linear,fixedPart,target,sat] <;> constructor <;> fun_prop

/-- Empirical whiteness and the two leading matrix coefficients
at one point and one scale direction. -/
def Leading (r : ℕ) (x v : V) (d f : Data) : Prop :=
  ∃ (c : ℝ) (w : V) (X : ℕ → Entry → ℝ), 0 < c ∧ Angular.sq w = 1 ∧
    Tail.White X (c/3) ∧
    Tendsto (fun n => tape r (fun y => linear (d y) (f y)) n x v -
      ∑ ij, matrix (linear (d x) (f x)) (-2*d x*((f x)⁻¹+3*f x)) w ij * X n ij)
      atTop (𝓝 0) ∧
    Tendsto (fun n => tape r (fun y => fixedPart (d y) (f y)) n x v -
      ∑ ij, matrix (2*Carrier.strength (fixedPart (d x) (f x)))
        (2*Carrier.strength (fixedPart (d x) (f x))) w ij * X n ij) atTop (𝓝 0)

theorem Leading.read {r x v d f} (h : Leading r x v d f) (hd : 0 < d x) (hf : 0 < f x) :
    Reads r x v (fun y => linear (d y) (f y)) (fun y => fixedPart (d y) (f y))
      (target (d x) (f x)) := by
  obtain ⟨c,w,X,hc,hw,hX,h1,h2⟩ := h
  apply mixed _ hc hw (linear_relation hf (d x)) hX h1 h2
  have hb : 0 < d x * d x * f x := by positivity
  exact mul_pos (sat_pos hb).1 (sub_pos.mpr
    ((div_lt_one (by positivity : 0 < 1+d x*d x*f x)).mpr (by linarith)))

#print axioms continuous_at
#print axioms measurable_at
#print axioms Leading.read
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
