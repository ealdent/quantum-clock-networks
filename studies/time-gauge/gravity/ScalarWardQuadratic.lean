import ScalarWardTriple

/-!
# A quadratic spectator

An identity for three spatial tests removes the repeated profile from
a moving annihilator. No division by derivatives or limits of profiles
are used.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard
open JetWard.Regulated TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


def Quadratic (Q : R → LineNet E) : Prop :=
  ∀ f u k : R, ∀ n, Q (f+u) n k + Q (f-u) n k =
    (Q f n k + Q f n k) + (Q u n k + Q u n k)

theorem halve {x : ∀ n, E n} (h : Fades (fun n => x n + x n)) : Fades x := by
  have ht : ∀ n, ‖x n + x n‖ = 2 * ‖x n‖ := fun n => by
    rw [← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  unfold Fades at h ⊢
  simpa only [ht,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),zero_div] using h.div_const 2

variable {Q : R → LineNet E}

theorem Quadratic.replace (h : Quadratic Q) (D : R → R)
    (ha : ∀ f g, D (f+g) = D f+D g)
    (hs : ∀ f k, Fades (fun n => Q f n (k*(D f)^2)))
    (u : R) (hu : ∀ k, Fades (fun n => Q u n k)) (f k : R) :
    Fades (fun n => Q f n (k*(D u)^4)) := by
  have hsub : D (f-u) = D f - D u := by
    rw [eq_sub_iff_add_eq,← ha,sub_add_cancel]
  let p := k*(D f-D u)^2*(D f+D u)^2
  have e : k*(D f+D u)^2*(D f-D u)^2 = p := by unfold p; ring
  have hh := (hs (f+u) (k*(D f-D u)^2)).add (hs (f-u) (k*(D f+D u)^2))
  have ht : Fades (fun n => Q f n p) := by
    simp only [ha,hsub,e] at hh
    change Fades (fun n => Q (f+u) n p + Q (f-u) n p) at hh
    simp only [h f u p] at hh
    have hj := hh.sub ((hu p).add (hu p))
    apply halve
    simpa only [add_sub_cancel_right] using hj
  have hz := ht.sub (hs f (k*((D f)^2-2*(D u)^2)))
  have he : p - k*((D f)^2-2*(D u)^2)*(D f)^2 = k*(D u)^4 := by unfold p; ring
  simpa only [← map_sub,he] using hz

theorem trig_four (k : R) (i : Axis) :
    (k*(cs i^2+3*sn i^2))*cs i^4 + (k*(sn i^2+3*cs i^2))*(-sn i)^4 = k := by
  calc
    _ = k * (sn i^2 + cs i^2)^3 := by ring
    _ = k := by rw [circle,one_pow,mul_one]

theorem Quadratic.drop (h : Quadratic Q) (i : Axis)
    (hs : ∀ f k, Fades (fun n => Q f n (k*(chart.d i f)^2)))
    (ht : ∀ k, Fades (fun n => Q (sn i) n k))
    (hc : ∀ k, Fades (fun n => Q (cs i) n k)) (f k : R) :
    Fades (fun n => Q f n k) := by
  have hp := h.replace (chart.d i) (map_add _) hs
  have he := (hp (sn i) ht f (k*(cs i^2+3*sn i^2))).add
    (hp (cs i) hc f (k*(sn i^2+3*cs i^2)))
  simpa only [d_sn,d_cs,if_true,← map_add,trig_four] using he

#print axioms Quadratic.replace
#print axioms Quadratic.drop
end ADM.Quantum.ScalarWard
