import HalfWardEntry

/-!
# A first response is determined by its vector and tensor entries

These are identities of actual polynomial waves, before any quotient.
The spatial derivative of the smearing produces a second-derivative
correction when the shift is moved to a coordinate column.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ
open Electric.Chart
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1200000

variable (u : Interaction) (Λ : ℝ)

def current (i : I) (h : R) := first u Λ (sn i) (cs i*h) - first u Λ (cs i) (sn i*h)

theorem current_mem {W : Submodule ℂ Wave} (hm : ∀ f k h, defect u Λ f k h ∈ W)
    (i : I) (h : R) : current u Λ i h ∈ W :=
  W.sub_mem (hm _ _ _) (hm _ _ _)

def column (z : Q) (i : I) : Vec R := fun j => (g z).w * (g z).b j i

theorem dir_sn (X : Vec R) (i : I) : chart.dir X (sn i) = X i * cs i := by
  simp [dir,d_sn,mul_ite]

theorem dir_cs (X : Vec R) (i : I) : chart.dir X (cs i) = -(X i * sn i) := by
  simp [dir,d_cs,mul_ite]
  ring

private theorem drag_sn (z : Q) (i : I) : drag z 1 (sn i) = cs i • column z i := by
  funext j
  rw [drag_one]
  simp only [applyVec,grad,d_sn,mul_ite,mul_zero,Pi.smul_apply,smul_eq_mul,column,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

private theorem drag_cs (z : Q) (i : I) : drag z 1 (cs i) = (-sn i) • column z i := by
  funext j
  rw [drag_one]
  simp only [applyVec,grad,d_cs,mul_ite,mul_zero,Pi.smul_apply,smul_eq_mul,column,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

private theorem polar (X : Vec R) (i : I) (h : R) :
    HalfFock.transport (cs i • X) (cs i*h) -
    HalfFock.transport ((-sn i) • X) (sn i*h) = HalfFock.transport X h := by
  have hn : chart.dir X (-sn i) = -(X i * cs i) := by
    rw [← dir_sn]
    simp only [dir,map_neg,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  apply eval_ext
  intro x
  have e := congrArg (eval x) (circle i)
  rw [map_add,map_pow,map_pow,map_one] at e
  simp only [HalfFock.transport,scale_dir,Electric.Chart.div_mul,dir_mul,dir_sn,dir_cs,hn,
    map_sub,map_add,map_mul,map_neg,map_smul,smul_eq_mul]
  linear_combination (eval x (chart.dir X h) + eval x (chart.div X) * eval x h / 2) * e

theorem current_value (z : Q) (i : I) (h : R) :
    (current u Λ i h).val z =
      -(avg (HalfFock.transport (column z i) h * coefficient u Λ z) : ℂ) := by
  rw [current,first,first,Submodule.coe_sub,Pi.sub_apply,defect_value,defect_value,
    drag_sn,drag_cs,← polar (column z i) i h,sub_mul,map_sub,Complex.ofReal_sub]
  abel

private theorem drag_sum (z : Q) (f : R) :
    drag z 1 f = ∑ i, chart.d i f • column z i := by
  rw [drag_one]
  funext j
  simp only [column,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,applyVec,grad,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem transport_sum (X : I → Vec R) (h : R) :
    HalfFock.transport (∑ i, X i) h = ∑ i, HalfFock.transport (X i) h := by
  have d : chart.div (∑ i, X i) = ∑ i, chart.div (X i) := by
    simp only [Electric.Chart.div,Finset.sum_apply,map_sum]
    rw [Finset.sum_comm]
  have e : chart.dir (∑ i, X i) h = ∑ i, chart.dir (X i) h := by
    simp only [dir,Finset.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [HalfFock.transport,d,e,Finset.sum_mul,Finset.smul_sum,Finset.sum_add_distrib]

private theorem transport_scale (X : Vec R) (a h : R) :
    HalfFock.transport (a • X) h =
      HalfFock.transport X (h*a) - (1/2:ℝ) • (h * chart.dir X a) := by
  apply eval_ext
  intro x
  simp only [HalfFock.transport,scale_dir,Electric.Chart.div_mul,dir_mul,
    map_sub,map_add,map_mul,map_smul,smul_eq_mul]
  ring

private theorem column_average (z : Q) (i : I) (a h : R) :
    (avg ((1/2:ℝ) • (h * chart.dir (column z i) a) * coefficient u Λ z) : ℂ) =
      (1/2:ℂ) * ∑ j, (entry u Λ j i (h * chart.d j a)).val z := by
  rw [smul_mul_assoc,map_smul,smul_eq_mul,Complex.ofReal_mul]
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  congr 1
  simp only [entry_value,dir,column,Finset.mul_sum,Finset.sum_mul,map_sum,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => congrArg (fun b => (avg b : ℂ)) (by ring)

theorem first_expansion (f h : R) :
    first u Λ f h = ∑ i, (current u Λ i (h * chart.d i f) +
      (1/2:ℂ) • ∑ j, entry u Λ j i (h * chart.d j (chart.d i f))) := by
  apply Subtype.ext
  funext z
  rw [first,defect_value,drag_sum,transport_sum,Finset.sum_mul,map_sum,Complex.ofReal_sum,
    ← Finset.sum_neg_distrib,Submodule.coe_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_add,Pi.add_apply,current_value,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,Submodule.coe_sum,Finset.sum_apply,transport_scale,sub_mul,map_sub,
    Complex.ofReal_sub,column_average]
  abel

#print axioms current_mem
#print axioms current_value
#print axioms first_expansion
end ADM.Quantum.Half
