import ScalarWardMasks

/-!
# Two spectator directions in a region with a silent fourth profile

A drift may be multiplied by a cutoff q before every test. Apply
the single-slot estimate to the uncut map, then insert q² in its
argument. No differentiation through that cutoff is needed.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Commutator
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


variable {A : Scheme E}

def TwoSilent (T : TripleNet E) :=
  ∀ (f g : R) (X : Drift), act X f = 0 → act X g = 0 →
    ∀ (i : Axis) (k : R), Fades fun n => T n f g (k*(X i)^2)

theorem plane_fade {T : PairNet E} {i j : Axis} (he : i ≠ j)
    (hr : ∀ (g : R) (X : Drift), (∀ m, m ≠ i → m ≠ j → X m = 0) → act X g = 0 →
      ∀ (l : Axis) (k : R), Fades fun n => T n g (k*(X l)^2))
    (g k : R) : Fades fun n => T n g k := by
  have h (u : R) (hu : chart.d j u = 0) (k : R) : Fades (fun n => T n u k) := by
    have ha : act (axis j) u = 0 := by
      simp only [act,axis,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
        Finset.mem_univ,if_true,hu]
    simpa only [axis_at,one_pow,mul_one] using hr u (axis j)
      (fun _ _ hm => axis_off hm.symm) ha j k
  have hg (l v : R) : Fades (fun n => T n v (l*(chart.d i v)^2)) := by
    simpa only [plane_at he] using hr v (plane i j v) (fun _ hi hj => plane_off hi hj _)
      (plane_kill _ _ _) j l
  have hp := replace_square (T:=T) (chart.d i) (map_add _) hg
  have hh := (hp (sn i) (h _ (by rw [d_sn,if_neg he.symm])) g k).add
    (hp (cs i) (h _ (by rw [d_cs,if_neg he.symm])) g k)
  have hsum : k * (cs i)^2 + k * (-sn i)^2 = k := by
    simpa only [one_mul,one_pow,mul_one] using square_sum 1 k i
  simpa only [d_sn,d_cs,if_true,← map_add,hsum] using hh

theorem TwoSilent.vanish {T : TripleNet E} (hr : TwoSilent T) (f g k : R) :
    Fades (fun n => T n f g k) := by
  have left (u : R) (hu : ∀ X : Drift, X 0 = 0 → act X u = 0) (v k : R) :
      Fades (fun n => T n u v k) :=
    plane_fade (T:=fun n => T n u) (by decide : (1:Axis) ≠ 2)
      (fun v X hx => hr u v X (hu X (hx 0 (by decide) (by decide)))) v k
  have right (u : R) (hu : ∀ X : Drift, X 1 = 0 → act X u = 0) (v k : R) :
      Fades (fun n => T n v u k) :=
    plane_fade (T:=fun n => (T n).flip u) (by decide : (0:Axis) ≠ 2)
      (fun v X hx hh => hr v u X hh (hu X (hx 1 (by decide) (by decide)))) v k
  have along (k g : R) : Fades (fun n => T n f g (k*(chart.d 1 g)^2)) := by
    have e (k u : R) : Fades (fun n => T n u g (k*(minor u g)^2)) :=
      hr u g (curl u g) (curl_kill_left _ _) (curl_kill_right _ _) 2 k
    have hp := replace_square (T:=fun n => (T n).flip g) (fun v => minor v g)
      (fun u v => minor_add _ _ _) e
    have hs := hp (sn 0) (left _ (fun X hh => by rw [act_sn,hh,zero_mul]) g) f k
    have hc := hp (cs 0) (left _ (fun X hh => by rw [act_cs,hh,zero_mul]) g) f k
    have he : k*(minor (sn 0) g)^2 + k*(minor (cs 0) g)^2 = k*(chart.d 1 g)^2 := by
      simp only [minor,d_sn,d_cs,if_true,if_neg (by decide : (1:Axis) ≠ 0),zero_mul,sub_zero]
      rw [mul_comm (cs 0),mul_comm (-sn 0),square_sum]
    simpa only [LinearMap.flip_apply,← map_add,he] using hs.add hc
  have hp := replace_square (T:=fun n => T n f) (chart.d 1) (map_add _) along
  have hs := hp (sn 1) (right _ (fun X hh => by rw [act_sn,hh,zero_mul]) f) g k
  have hc := hp (cs 1) (right _ (fun X hh => by rw [act_cs,hh,zero_mul]) f) g k
  have he : k * (cs 1)^2 + k * (-sn 1)^2 = k := by
    simpa only [one_mul,one_pow,mul_one] using square_sum 1 k 1
  simpa only [d_sn,d_cs,if_true,← map_add,he] using hs.add hc

#print axioms TwoSilent.vanish
end ADM.Quantum.ScalarWard.Commutator
