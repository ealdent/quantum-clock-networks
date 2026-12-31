import LapsePairMetric

/-! # A real auxiliary channel produces the exact ADM spatial test -/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


namespace Example
open Wheeler

section
variable {B : Type} [CommRing B] [Algebra ℝ B] {C : Chart B} (a : Metric C)

theorem shift (l m : B) :
    a.metricShift l m = l • a.metricShift 1 m - m • a.metricShift 1 l := by
  have h (v : B) : Metric.wedge C 1 v = grad C v := by
    funext i
    simp [Metric.wedge,grad]
  rw [Metric.metricShift,Metric.metricShift,Metric.metricShift,h,h,Metric.wedge,apply_sub,
    apply_mul,apply_mul]

theorem gradient_pair (l m : B) :
    C.dir (a.metricShift 1 m) l = C.dir (a.metricShift 1 l) m := by
  have he (v w : B) : C.dir (a.metricShift 1 v) w =
      dot (grad C w) (applyVec a.b (grad C v)) := by
    have h : Metric.wedge C 1 v = grad C v := by funext i; simp [Metric.wedge,grad]
    rw [Metric.metricShift,h,dot_comm]
    rfl
  rw [he,he,dot_sym a.sb]

theorem density_pair (l m v : B) :
    densityRate C (a.metricShift l m) v =
      l * densityRate C (a.metricShift 1 m) v - m * densityRate C (a.metricShift 1 l) v := by
  have sub (X Y : Vec B) : C.div (X-Y) = C.div X - C.div Y := by
    simp only [Electric.Chart.div,Pi.sub_apply,map_sub,sum_sub_distrib]
  rw [shift,densityRate,densityRate,densityRate,C.sub_dir,C.scale_dir,C.scale_dir,
    sub,C.div_mul,C.div_mul,gradient_pair a l m]
  ring
end

def rate (z : Q) (l : R) : R := region.read z (Cap.current 1 l)

theorem current_pair (z : Q) (l m : R) :
    region.read z (Cap.current l m) = l * rate z m - m * rate z l := by
  rw [rate,rate,Cap.read_current,Cap.read_current,Cap.read_current,density_pair (g z) l m]
  ring

/-- The state output in this channel is the lapse itself. The first
summand is the reverse product, the second is an order-zero velocity. -/
def carrier (z : Q) (t : ℝ) (l p : R) (a : ℝ) : R :=
  constR R a * l + constR R t * (p * rate z l)

theorem carrier_pair (z : Q) (t : ℝ) (l m p q : R) (a b : ℝ) :
    carrier z t l p a * carrier z t m q b - carrier z t m p a * carrier z t l q b =
      constR R t * (constR R a * (q * region.read z (Cap.current l m)) -
        constR R b * (p * region.read z (Cap.current l m))) := by
  rw [current_pair]
  unfold carrier
  ring

/-- This is the existing weak spatial law at one sample with t = β/2. -/
theorem carrier_spatial {Ω : Type} [MeasurableSpace Ω] (d : Cap.Ensemble Ω)
    (z : Ω) (t : ℝ) (l m p q : R) :
    let out := fun n r => carrier (d.metricAt z) t n r (d.A z r)
    avg (out l p * out m q - out m p * out l q) =
      t * Dual.wedge (d.A z) (d.D l m z) p q := by
  dsimp only
  have h (u : ℝ) (v : R) : avg (constR R u * v) = u * avg v := by
    rw [constR,← Algebra.smul_def,map_smul,smul_eq_mul]
  rw [carrier_pair,h,map_sub,h,h,Dual.wedge,mul_comm (d.D l m z p)]
  rfl

#print axioms shift
#print axioms gradient_pair
#print axioms density_pair
#print axioms current_pair
#print axioms carrier_pair
#print axioms carrier_spatial
end Example

end ADM.LapseShell.Dual.Split
