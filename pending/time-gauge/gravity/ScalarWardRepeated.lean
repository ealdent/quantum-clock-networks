import ScalarWardQuadratic

/-! # An arbitrary repeated scalar profile costs only two spectator directions -/
noncomputable section
namespace ADM.Quantum.ScalarWard
open JetWard.Regulated TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


/-- Only fields annihilating the two spectator profiles are tested.
No spatial response on the spectator labels is assumed. -/
structure Repeated (Q : R → PairNet E) : Prop where
  quad : ∀ g : R, Quadratic (fun f n => Q f n g)
  tangent : ∀ (f g : R) (X : Drift), act X f = 0 → act X g = 0 →
    Row (fun n => Q f n g) X

variable {Q : R → PairNet E}

namespace Repeated
variable (h : Repeated Q)
include h

theorem axes (f g : R) (hf : ∀ X : Drift, X 1 = 0 → act X f = 0)
    (hg : ∀ X : Drift, X 0 = 0 → act X g = 0) (k : R) :
    Fades (fun n => Q f n g k) :=
  (h.tangent f g (axis 2) (hf _ (axis_off (by decide))) (hg _ (axis_off (by decide)))).unit
    2 (axis_at 2) k

theorem coord_left (f : R) (hf : ∀ X : Drift, X 1 = 0 → act X f = 0) (g k : R) :
    Fades (fun n => Q f n g k) := by
  have hs (l v : R) : Fades (fun n => Q f n v (l*(chart.d 0 v)^2)) := by
    have hh := h.tangent f v (plane 0 2 v)
      (hf _ (plane_off (by decide) (by decide) _)) (plane_kill _ _ _)
    simpa only [plane_at (by decide : (0:Axis) ≠ 2)] using hh.component l 2
  have hp := replace_square (T:=Q f) (chart.d 0) (map_add _) hs
  have hh := (hp (sn 0) (h.axes f _ hf (fun X hx => by rw [act_sn,hx,zero_mul])) g k).add
    (hp (cs 0) (h.axes f _ hf (fun X hx => by rw [act_cs,hx,zero_mul])) g k)
  have he : k * (cs 0)^2 + k * (-sn 0)^2 = k := by
    simpa only [one_mul,one_pow,mul_one] using square_sum 1 k 0
  simpa only [d_sn,d_cs,if_true,← map_add,he] using hh

theorem coord_right (g : R) (hg : ∀ X : Drift, X 0 = 0 → act X g = 0) (f k : R) :
    Fades (fun n => Q f n g k) := by
  have hs (v l : R) : Fades (fun n => Q v n g (l*(chart.d 1 v)^2)) := by
    have hh := h.tangent v g (plane 1 2 v) (plane_kill _ _ _)
      (hg _ (plane_off (by decide) (by decide) _))
    simpa only [plane_at (by decide : (1:Axis) ≠ 2)] using hh.component l 2
  exact (h.quad g).drop 1 hs
    (h.axes _ g (fun X hx => by rw [act_sn,hx,zero_mul]) hg)
    (h.axes _ g (fun X hx => by rw [act_cs,hx,zero_mul]) hg) f k

theorem along (f g k : R) : Fades (fun n => Q f n g (k*(chart.d 1 f)^2)) := by
  have hs (l v : R) : Fades (fun n => Q f n v (l*(minor v f)^2)) :=
    (h.tangent f v (curl v f) (curl_kill_right _ _) (curl_kill_left _ _)).component l 2
  have hp := replace_square (T:=Q f) (fun v => minor v f) (fun u v => minor_add _ _ _) hs
  have ha := hp (sn 0) (h.coord_right _ (fun X hx => by rw [act_sn,hx,zero_mul]) f) g k
  have hb := hp (cs 0) (h.coord_right _ (fun X hx => by rw [act_cs,hx,zero_mul]) f) g k
  have he : k*(minor (sn 0) f)^2 + k*(minor (cs 0) f)^2 = k*(chart.d 1 f)^2 := by
    simp only [minor,d_sn,d_cs,if_true,if_neg (by decide : (1:Axis) ≠ 0),zero_mul,sub_zero]
    rw [mul_comm (cs 0),mul_comm (-sn 0),square_sum]
  simpa only [← map_add,he] using ha.add hb

theorem vanish (f g k : R) : Fades (fun n => Q f n g k) :=
  (h.quad g).drop 1 (fun v l => h.along v g l)
    (h.coord_left _ (fun X hx => by rw [act_sn,hx,zero_mul]) g)
    (h.coord_left _ (fun X hx => by rw [act_cs,hx,zero_mul]) g) f k
end Repeated

#print axioms Repeated.along
#print axioms Repeated.vanish
end ADM.Quantum.ScalarWard
