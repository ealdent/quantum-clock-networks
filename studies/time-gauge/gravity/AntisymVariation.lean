import AntisymScale

/-! # Moving-lapse variations retained inside the clock commutator -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

theorem V_wedge (a r s : R) (i : I) :
    V a (Metric.wedge region.space (c r) (c s) i) = 0 := by
  simp only [Metric.wedge,grad,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,
    V_mul,V_space,V_c,map_zero,mul_zero,zero_mul,add_zero]
  exact sub_self _

theorem V_metric_shift (a r s : R) (i : I) :
    V a (metric.metricShift (c r) (c s) i) =
      -(2*chi a) * metric.metricShift (c r) (c s) i := by
  simp only [Metric.metricShift,applyVec,map_sum,V_mul,V_b,V_wedge,mul_zero,
    add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem V_xi (a r s : R) (i : I) :
    V a (xi r s i) = -(5*chi a) * xi r s i := by
  rw [xi,V_mul,V_w,V_metric_shift]
  ring

theorem V_lie (a r s f : R) :
    V a (lie (xi r s) f) = lie (fun i => -(5*chi a) * xi r s i) f := by
  simp only [lie,Electric.Chart.dir,Electric.Chart.div,V_mul,map_add,map_sum,
    V_space,V_c,V_h,V_xi,map_zero,mul_zero,zero_mul,add_zero,zero_add]

def leading (r s f a : R) : L := Half.lapse a * lie (xi r s) f

def correction (r s f a : R) : L :=
  (3 * half L * chi a * lie (xi r s) f + lie (fun i => -(5*chi a) * xi r s i) f) *
    (halfDensity * scalar)

theorem split (a r s f : R) :
    V a (field (lie (xi r s) f)) = leading r s f a + correction r s f a := by
  rw [field,V_mul,V_mul,V_lie,V_half,V_scalar,leading,correction,psi,Half.lapse,
    Half.factor,c]
  ring

private theorem lie_product {A : Type} [CommRing A] [Algebra ℝ A] (C : Chart A) (Y : Vec A)
    (b x : A) : C.dir (fun i => -(5*b) * Y i) x +
      half A * C.div (fun i => -(5*b) * Y i) * x =
      -(5*b) * (C.dir Y x + half A * C.div Y * x) - 5 * half A * x * C.dir Y b := by
  change C.dir ((-(5*b)) • Y) x + half A * C.div ((-(5*b)) • Y) * x = _
  have e : C.dir Y (-(5*b)) = -(5 * C.dir Y b) := by
    have e' (i : I) : C.d i (-(5*b)) = -(5 * C.d i b) := by
      rw [map_neg,show 5*b = (5:ℕ) • b by rw [nsmul_eq_mul,Nat.cast_ofNat],
        map_nsmul,nsmul_eq_mul,Nat.cast_ofNat]
    simp only [Electric.Chart.dir,e',Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [Electric.Chart.scale_dir,Electric.Chart.div_mul,e]
  ring

theorem correction_formula (a r s f : R) :
    correction r s f a =
      ((3 * half L - 5) * chi a * lie (xi r s) f -
        5 * half L * c f * region.space.dir (xi r s) (chi a)) * (halfDensity * scalar) := by
  rw [correction,lie,lie,lie_product]
  ring

#print axioms V_xi
#print axioms V_lie
#print axioms split
#print axioms correction_formula
end ADM.Quantum.Response.Antisym
