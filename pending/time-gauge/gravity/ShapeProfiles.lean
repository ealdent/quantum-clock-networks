import ShapeScale
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Smooth logarithms and powers on the positive cone of torus fields.
The zero fallback of logField has no geometric interpretation. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


def logField (f : R) : R := by
  classical
  exact if h : Positive f then
    ⟨fun x => Real.log (eval x f),(smooth f).log (fun x => (h x).ne'),
      fun i x => congrArg Real.log (periodic f i x)⟩ else 0

theorem log_eval {f : R} (hf : Positive f) (x : Point) :
    eval x (logField f) = Real.log (eval x f) := by rw [logField,dif_pos hf]; rfl

def expField (f : R) : R :=
  ⟨fun x => Real.exp (eval x f),(smooth f).exp,
    fun i x => congrArg Real.exp (periodic f i x)⟩

theorem exp_eval (f : R) (x : Point) : eval x (expField f) = Real.exp (eval x f) := rfl

theorem exp_pos (f : R) : Positive (expField f) := fun _ => Real.exp_pos _

theorem log_exp (f : R) : logField (expField f) = f :=
  eval_ext fun x => by rw [log_eval (exp_pos _),exp_eval,Real.log_exp]

theorem d_log {f : R} (hf : Positive f) (i : I) (x : Point) :
    eval x (chart.d i (logField f)) = eval x (chart.d i f) / eval x f := by
  have h := hasDerivAt_axis i (logField f) x 0
  have d := hasDerivAt_axis i f x 0
  simp only [zero_smul,add_zero,log_eval hf] at h d
  simpa only [zero_smul,add_zero] using h.unique (d.log (by simpa using (hf x).ne'))

theorem dir_log {f : R} (hf : Positive f) (X : Vec R) (x : Point) :
    eval x (chart.dir X (logField f)) = eval x (chart.dir X f) / eval x f := by
  simp only [Electric.Chart.dir,map_sum,map_mul,d_log hf,← mul_div_assoc,Finset.sum_div]

def reference (z : Q) : R := Two.root (Two.root (region.read z fourth))

def sigma (z : Q) : R := region.read z halfDensity

theorem sigma_pos (z : Q) : Positive (sigma z) := by
  intro x
  rw [sigma,read_halfDensity]
  exact Real.sqrt_pos.mpr (g_positive z x)

theorem root_pos {f : R} (hf : Positive f) : Positive (Two.root f) :=
  fun x => by rw [Two.root_at hf]; exact Real.sqrt_pos.mpr (hf x)

theorem reference_pos {z : Q} (hz : Regular z) : Positive (reference z) :=
  root_pos (root_pos hz)

theorem reference_fourth {z : Q} (hz : Regular z) :
    reference z ^ 4 = region.read z fourth := by
  apply eval_ext
  intro x
  rw [reference,map_pow,Two.root_at (root_pos hz),Two.root_at hz,
    show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (hz x).le]

theorem sigma_fourth (z : Q) : sigma z ^ 4 = det (g z).q := by
  rw [sigma,show 4 = 2*2 from rfl,pow_mul,← map_pow,Half.half_sq,read_v,sq,g_square]

theorem sigma_square (z : Q) : sigma z ^ 2 = (g z).v := by
  rw [sigma,← map_pow,Half.half_sq,read_v]

#print axioms dir_log
#print axioms reference_fourth
#print axioms sigma_fourth
end ADM.Quantum.ShapeTime
