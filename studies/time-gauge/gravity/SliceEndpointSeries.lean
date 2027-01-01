import SliceEndpointSeriesProduct

/-! # Reconstructing the characteristic square root by two primitives -/
noncomputable section
namespace ADM.Slice.Endpoint
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Series

variable {a b t : ℝ}

def first (a b : ℝ) (n : ℕ) := ((n:ℝ)+1) * d a b (n+1)

theorem second (a b : ℝ) (n : ℕ) : ((n:ℝ)+1)*first a b (n+1) = -g a b n := by
  rw [first,d]
  push_cast
  have he : (n:ℝ)+1+1 = n+2 := by ring
  rw [he]
  field_simp

theorem first_at (hb : 0 < b) (ha : b < a) (ht : |t| * a < 1) :
    Summable (fun n => first a b n * t^n) ∧
    HasDerivAt (value (first a b)) (-(halfSq a b / (Real.sqrt (q a b t))^3)) t := by
  have h (r : ℝ) (hr : |r| * a < 1) :
      HasSum (fun n => (-g a b n)*r^n) (-(halfSq a b / (Real.sqrt (q a b r))^3)) := by
    simpa only [neg_mul] using (g_sum hb ha hr).neg
  have hd := primitive (B:=fun n => -g a b n) (second a b) (hb.trans ha)
    (fun r hr => (h r hr).summable) ht
  exact ⟨hd.1,(h t ht).tsum_eq ▸ hd.2⟩

def num (a b t : ℝ) := a*b*t - (a+b)/2

def velocity (a b t : ℝ) := num a b t / Real.sqrt (q a b t)

theorem root_at (hb : 0 < b) (ha : b < a) (ht : |t| * a < 1) :
    HasDerivAt (fun x => Real.sqrt (q a b x)) (velocity a b t) t := by
  have hq : HasDerivAt (q a b) (2 * num a b t) t := by
    convert (((hasDerivAt_id' t).const_mul a).const_sub 1).mul
      (((hasDerivAt_id' t).const_mul b).const_sub 1) using 1
    unfold num
    ring
  convert hq.sqrt (q_pos hb ha ht).ne' using 1
  rw [velocity]
  ring

theorem velocity_at (hb : 0 < b) (ha : b < a) (ht : |t| * a < 1) :
    HasDerivAt (velocity a b) (-(halfSq a b / (Real.sqrt (q a b t))^3)) t := by
  have hd : HasDerivAt (num a b) (a*b) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (a*b)).sub_const ((a+b)/2)
  have hq := q_pos hb ha ht
  have hr := Real.sqrt_pos.mpr hq
  convert hd.div (root_at hb ha ht) hr.ne' using 1
  rw [velocity]
  field_simp
  rw [Real.sq_sqrt hq.le]
  unfold halfSq q num
  ring

theorem first_eval (hb : 0 < b) (ha : b < a) (ht : |t| * a < 1) :
    value (first a b) t = velocity a b t := by
  refine linear_unique (d:=fun x => -(halfSq a b / (Real.sqrt (q a b x))^3))
    (hb.trans ha) ?_ (fun _ hx => (first_at hb ha hx).2) (fun _ hx => velocity_at hb ha hx) ht
  simp [at_zero,first,d,velocity,num,q]
  ring

theorem d_at (hb : 0 < b) (ha : b < a) (ht : |t| * a < 1) :
    Summable (fun n => d a b n * t^n) ∧
    HasDerivAt (value (d a b)) (velocity a b t) t := by
  rw [← first_eval hb ha ht]
  exact primitive (fun _ => rfl) (hb.trans ha) (fun _ hx => (first_at hb ha hx).1) ht

end Series

theorem d_sum {a b t : ℝ} (hb : 0 < b) (ha : b < a) (ht : |t| * a < 1) :
    HasSum (fun n => d a b n * t^n) (Real.sqrt (q a b t)) := by
  have he : Series.value (d a b) t = Real.sqrt (q a b t) :=
    Series.linear_unique (g:=fun x => Real.sqrt (q a b x))
      (d:=Series.velocity a b) (hb.trans ha) (by simp [Series.at_zero,d_zero,q])
      (fun _ hx => (Series.d_at hb ha hx).2) (fun _ hx => Series.root_at hb ha hx) ht
  rw [← he]
  exact (Series.d_at hb ha ht).1.hasSum

#print axioms Series.first_eval
#print axioms d_sum
#print axioms g_sum
#print axioms w_sum
end ADM.Slice.Endpoint
