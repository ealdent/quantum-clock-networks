import AntisymVariation

/-! # The two independent polarizations of a half-density Lie derivative -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

def directed (r s f : R) : L := region.space.dir (xi r s) (c f)
def metricProbe (r s f a : R) : L := Half.lapse a * directed r s f

private theorem xi_scale {A : Type} [CommRing A] [Algebra ℝ A] {C : Chart A}
    (m : Metric C) (r s f : A) (i : I) :
    m.metricShift (r*f) s i + m.metricShift r (s*f) i =
      2*f * m.metricShift r s i := by
  simp only [Metric.metricShift,applyVec,Metric.wedge,grad_mul,
    Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem xi_mul (r s f : R) :
    xi (r*f) s + xi r (s*f) = fun i => 2*c f * xi r s i := by
  funext i
  simp only [Pi.add_apply,xi,c_mul]
  rw [← mul_add,xi_scale]
  ring

theorem lie_one (r s : R) : lie (xi r s) 1 = half L * region.space.div (xi r s) := by
  rw [lie,c_one,dir_one,zero_add,mul_one]

theorem lie_split (r s f : R) :
    lie (xi r s) f = directed r s f + c f * lie (xi r s) 1 := by
  rw [lie_one,lie,directed,mul_comm (c f)]

private theorem div_scale {A : Type} [CommRing A] [Algebra ℝ A] (C : Chart A)
    (X : Vec A) (f : A) :
    half A * C.div (fun i => 2*f * X i) =
      2 * f * (half A * C.div X) + C.dir X f := by
  change half A * C.div ((2*f) • X) = _
  have e : C.dir X (2*f) = 2*C.dir X f := by
    rw [two_mul,Electric.Chart.dir_add,two_mul]
  rw [Electric.Chart.div_mul,e]
  linear_combination C.dir X f * (two_half (R:=A))

theorem lie_pair (r s f : R) :
    lie (xi (r*f) s) 1 + lie (xi r (s*f)) 1 =
      2*c f * lie (xi r s) 1 + directed r s f := by
  rw [lie_one,lie_one,lie_one,← mul_add,← Electric.Chart.div_add,xi_mul,div_scale]
  rfl

theorem dir_pair (r s f : R) (h : L) :
    region.space.dir (xi (r*f) s) h + region.space.dir (xi r (s*f)) h =
      2*c f * region.space.dir (xi r s) h := by
  rw [← Electric.Chart.add_dir,xi_mul]
  exact region.space.scale_dir _ _ _

theorem chi_times (a f : R) : chi (a*f) = c f * chi a := by
  rw [chi,chi,c_mul]
  ring

theorem lapse_times (a f : R) : Half.lapse (a*f) = c f * Half.lapse a := by
  rw [Half.lapse,Half.lapse,map_mul,c]
  ring

#print axioms xi_mul
#print axioms lie_pair
#print axioms dir_pair
end ADM.Quantum.Response.Antisym
