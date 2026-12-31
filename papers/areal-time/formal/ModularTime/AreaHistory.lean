import ModularTime.AreaOrders

/-! Transporting every member of the WKB family to a common slice. -/
noncomputable section
namespace ModularTime.Gowdy
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 1200000

structure Transfer where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  unit : a*d-b*c = 1

namespace Transfer

def act (M : Transfer) (V : Cov) : Cov :=
  ⟨M.a^2*V.P + 2*M.a*M.b*V.R + M.b^2*V.Q,
   M.c^2*V.P + 2*M.c*M.d*V.R + M.d^2*V.Q,
   M.a*M.c*V.P + (M.a*M.d+M.b*M.c)*V.R + M.b*M.d*V.Q⟩

theorem invariant (M : Transfer) (A B : Cov) :
    (M.act A).form (M.act B) = A.form B := by
  calc
    _ = (M.a*M.d-M.b*M.c)^2 * A.form B := by dsimp [act,Cov.form];ring
    _ = _ := by rw [M.unit];ring

theorem det (M : Transfer) (A : Cov) :
    (M.act A).det = A.det := by
  have h := M.invariant A A
  unfold Cov.form at h
  unfold Cov.det
  linarith

theorem pos (M : Transfer) {V : Cov} (hv : V.phys) : 0 < (M.act V).P := by
  have hx : 0 < V.P := hv.1
  have h : V.P*(M.act V).P = (M.a*V.P+M.b*V.R)^2+M.b^2*V.det := by
    dsimp [act,Cov.det];ring
  have hi : 0 < V.det := zero_lt_one.trans_le hv.2
  apply pos_of_mul_pos_right _ hx.le
  rw [h]
  by_cases hb : M.b = 0
  · have ha : M.a ≠ 0 := by
      intro he
      have := M.unit
      simp [hb,he] at this
    rw [hb,zero_mul,add_zero]
    positivity
  · positivity

theorem ground (M : Transfer) {A : Cov} (ha : A.ground) : (M.act A).ground :=
  ⟨M.pos ha.phys,(M.det A).trans ha.2⟩

theorem phys (M : Transfer) {V : Cov} (hv : V.phys) : (M.act V).phys :=
  ⟨M.pos hv,(M.det V).ge.trans' hv.2⟩

theorem loss (M : Transfer) (A B : Cov) :
    (M.act A).loss (M.act B) = A.loss B := by
  unfold Cov.loss;rw [M.invariant]

end Transfer
namespace WKB

/-- For the convention W₀=1 and W_{n+1} given by the full WKB recurrence,
the weighted history domains propagate for p < 4n+3 and are pairwise
disjoint from 4n+3 onwards. The hypotheses isolate the analytic input of
the exact normalized frequency and its transport by the actual mode flow. -/
theorem sharp {g : Fn} {s t p : ℝ} (hg : Exact g) (hs : 0 < s) (ht : 0 < t)
    (hne : s ≠ t) (M : ℕ → Transfer)
    (hflow : ∀ i, (M i).act (family g s i) = family g t i)
    (V : Cov.Family) (hv : ∀ i, (V i).phys) (n : ℕ) :
    let W := fun i => (M i).act (V i)
    (p < 4*n+3 → (Cov.domain p (family (iter n) s) V ↔ Cov.domain p (family (iter n) t) W)) ∧
    (4*n+3 ≤ p → ¬(Cov.domain p (family (iter n) s) V ∧ Cov.domain p (family (iter n) t) W)) := by
  let A := fun i => (M i).act (family (iter n) s i)
  let W := fun i => (M i).act (V i)
  have hA : Cov.asymp (family g t) A (2*order n) ((coeff n)^2/s^(2*order n)) := by
    refine (iter_profile hg hs n).congr' (Eventually.of_forall fun i => ?_)
    dsimp only [A]
    rw [← hflow,(M i).loss]
  have hd : 0 < 2*order n := Nat.mul_pos (by decide) (order_pos n)
  have hc := sq_pos_of_ne_zero (coeff_nonzero n)
  have diff : (coeff n)^2/s^(2*order n) ≠ (coeff n)^2/t^(2*order n) := by
    intro he
    have he' := (div_eq_div_iff (pow_pos hs _).ne' (pow_pos ht _).ne').mp he
    exact hne ((pow_left_inj₀ hs.le ht.le hd.ne').mp (mul_left_cancel₀ hc.ne' he'.symm))
  have h := Cov.hierarchy (p:=p) (family_ground g t)
    (fun i => (M i).ground (family_ground (iter n) s i)) (family_ground (iter n) t)
    (fun i => (M i).phys (hv i)) hd hA (iter_profile hg ht n)
    (by positivity) (by positivity) diff
  have eq : Cov.domain p A W ↔ Cov.domain p (family (iter n) s) V := by
    simp only [A,W,Cov.domain,Transfer.loss]
  have hnum : ((2*order n:ℕ):ℝ) = 4*n + 4 := by unfold order;push_cast;ring
  change (p+1 < ((2*order n:ℕ):ℝ) → (Cov.domain p A W ↔ _)) ∧
    (((2*order n:ℕ):ℝ) ≤ p+1 → ¬(Cov.domain p A W ∧ _)) at h
  rw [eq,hnum] at h
  exact ⟨fun hp => h.1 (by linarith),fun hp => h.2 (by linarith)⟩

end WKB
end ModularTime.Gowdy
