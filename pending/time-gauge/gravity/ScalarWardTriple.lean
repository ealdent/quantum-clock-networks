import ScalarWardPair

/-! # All three scalar slots vanish in dimension three -/
noncomputable section
namespace ADM.Quantum.ScalarWard
open JetWard.Regulated TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

/-- The 01 minor of the two spectator gradients. -/
def minor (g h : R) := chart.d 0 g * chart.d 1 h - chart.d 1 g * chart.d 0 h

theorem minor_add (g u h : R) : minor (g+u) h = minor g h + minor u h := by
  simp only [minor,map_add]
  ring

/-- The vector field tangent to both level sets. -/
def curl (g h : R) : Drift :=
  ![chart.d 1 g * chart.d 2 h - chart.d 2 g * chart.d 1 h,
    chart.d 2 g * chart.d 0 h - chart.d 0 g * chart.d 2 h,
    minor g h]

theorem curl_kill_left (g h : R) : act (curl g h) g = 0 := by
  simp [act,curl,minor,Fin.sum_univ_succ]
  ring

theorem curl_kill_right (g h : R) : act (curl g h) h = 0 := by
  simp [act,curl,minor,Fin.sum_univ_succ]
  ring

theorem curl_at (g h : R) : curl g h 2 = minor g h := rfl

variable {T : TripleNet E}

namespace Diag₃
variable (ht : Diag₃ T)
include ht

theorem first (u : R) (hu : ∀ X : Drift, X 0 = 0 → act X u = 0) (h f : R) :
    Fades (fun n => T n u h f) := by
  have hT : OnPlane 1 2 (fun n => T n u) := by
    intro X hx g v
    simpa only [hu X (hx 0 (by decide) (by decide)),map_zero,LinearMap.zero_apply,zero_add]
      using ht X u g v
  exact hT.vanish (by decide) h f

theorem second (u : R) (hu : ∀ X : Drift, X 1 = 0 → act X u = 0) (g f : R) :
    Fades (fun n => T n g u f) := by
  have hT : OnPlane 0 2 (fun n => (T n).flip u) := by
    intro X hx g v
    simpa only [LinearMap.flip_apply,hu X (hx 1 (by decide) (by decide)),map_zero,LinearMap.zero_apply,add_zero]
      using ht X g u v
  exact hT.vanish (by decide) g f

theorem joint (h k g : R) : Fades (fun n => T n g h (k*(minor g h)^2)) := by
  have he : Row (fun n => T n g h) (curl g h) := by
    intro p f
    simpa only [act_smul,curl_kill_left,curl_kill_right,mul_zero,map_zero,
      LinearMap.zero_apply,zero_add] using ht (p • curl g h) g h f
  simpa only [curl_at] using he.component k 2

theorem along (g k h : R) : Fades (fun n => T n g h (k*(chart.d 1 h)^2)) := by
  have hp := replace_square (T:=fun n => (T n).flip h) (fun v => minor v h)
    (fun u v => minor_add u v h) (ht.joint h)
  have hs := hp (sn 0) (fun v => ht.first _ (fun X hh => by rw [act_sn,hh,zero_mul]) h v) g k
  have hc := hp (cs 0) (fun v => ht.first _ (fun X hh => by rw [act_cs,hh,zero_mul]) h v) g k
  have he : k*(minor (sn 0) h)^2 + k*(minor (cs 0) h)^2 = k*(chart.d 1 h)^2 := by
    simp only [minor,d_sn,d_cs,if_true,if_neg (by decide : (1:Axis) ≠ 0),zero_mul,sub_zero]
    rw [mul_comm (cs 0),mul_comm (-sn 0),square_sum]
  simpa only [LinearMap.flip_apply,← map_add,he] using hs.add hc

theorem vanish (g h f : R) : Fades (fun n => T n g h f) := by
  have hp := replace_square (T:=fun n => T n g) (chart.d 1) (map_add _) (ht.along g)
  have hs := hp (sn 1) (ht.second _ (fun X hh => by rw [act_sn,hh,zero_mul]) g) h f
  have hc := hp (cs 1) (ht.second _ (fun X hh => by rw [act_cs,hh,zero_mul]) g) h f
  have he : f * (cs 1)^2 + f * (-sn 1)^2 = f := by
    simpa only [one_mul,one_pow,mul_one] using square_sum 1 f 1
  simpa only [d_sn,d_cs,if_true,← map_add,he] using hs.add hc

end Diag₃
#print axioms Diag₃.joint
#print axioms Diag₃.vanish
end ADM.Quantum.ScalarWard
