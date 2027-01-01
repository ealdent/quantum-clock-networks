import HalfProjection

/-!
# Count all active slots except a chosen metric degree

Euler insertion separates the weights of individual labels, even when
several different products have the same total weight.
-/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace Wheeler HJ Weight Wheeler.Poly
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 980000

def degree (a : L) : ℝ := by
  classical
  exact if h : Active a then h.choose else 0

theorem degree_spec {a : L} (ha : Active a) : Eigen a (degree a) := by
  simp only [degree,dif_pos ha]
  exact ha.choose_spec.2

theorem degree_or_zero {a : L} {d : ℝ} (h : Eigen a d) (ha : Active a) :
    degree a = d ∨ ofLabel a = 0 := by
  have e : degree a • ofLabel a = d • ofLabel a := (degree_spec ha).symm.trans h
  simpa only [sub_eq_zero] using
    (smul_eq_zero.mp (show (degree a - d) • ofLabel a = 0 by rw [sub_smul (degree a) d (ofLabel a),e,sub_self (d • ofLabel a)]))

def removed (w : ℝ) (a : L) := if degree a = w then (0:L) else a
def keep (w : ℝ) (z : Q) (a : L) := if degree a = w then region.calculus.value z a else 0

theorem keep_eval {a : L} {d : ℝ} (e : Eigen a d) (h : Active a) (w : ℝ) (z : Q) :
    keep w z a = if d = w then region.calculus.value z a else 0 := by
  rcases degree_or_zero e h with r|r
  · rw [keep,r]
  · simp [keep,← ofLabel_eval,r]

theorem active_zero_label : Active 0 := ⟨1,one_ne_zero,by simp [Eigen]⟩

theorem removed_active (w : ℝ) {a : L} (ha : Active a) : Active (removed w a) := by
  unfold removed
  split
  · exact active_zero_label
  · exact ha

theorem active_delta (w : ℝ) {p : Poly L} (hp : Uses Active p) :
    Uses Active (Poly.delta (removed w) p) := by
  induction p with
  | lit => trivial
  | atom => exact removed_active w hp
  | add _ _ ih ik => exact ⟨ih hp.1,ik hp.2⟩
  | mul _ _ ih ik => exact ⟨⟨ih hp.1,hp.2⟩,hp.1,ik hp.2⟩

variable {p : Poly L} (hp : Uses Active p)
  (hv : ∀ z, ev (region.calculus.value z) p = 0) (w : ℝ) (z : Q)

include hp hv in
private theorem shifted_powers (n k : ℕ) :
    ev (region.calculus.value z) (freeze
      (fun a => (degree a-w)^n * (degree a^k * region.calculus.value z a)) p) = 0 := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero,one_mul]
    cases k with
    | zero =>
      simp only [pow_zero,one_mul]
      rw [← freeze_identity]
      exact Half.count_relation p hp hv z
    | succ k =>
      refine (frozen_agree _ ?_).trans (powers_vanish hv z k)
      exact hp.weaken (fun a ha => ((degree_spec ha).power _ _).symm)
  | succ n ih =>
    have eq : (fun a => (degree a-w)^(n+1) * (degree a^k * region.calculus.value z a)) =
        fun a => (degree a-w)^n * (degree a^(k+1) * region.calculus.value z a) -
          w * ((degree a-w)^n * (degree a^k * region.calculus.value z a)) := by
      funext a
      ring
    rw [eq,frozen_affine _ (fun a => (degree a-w)^n * (degree a^(k+1) * region.calculus.value z a))
      (fun a => (degree a-w)^n * (degree a^k * region.calculus.value z a)),ih,ih,mul_zero,sub_zero]

private def offset (w : ℝ) (a : L) := if degree a = w then 1 else degree a-w

private theorem offset_ne (w : ℝ) (a : L) : offset w a ≠ 0 := by
  unfold offset
  split
  · exact one_ne_zero
  · exact sub_ne_zero.mpr ‹_›

private theorem freeze_removed (v : L → ℝ) (p : Poly L) (w : ℝ) :
    ev v (Poly.delta (removed w) p) = ev v (freeze (v ∘ removed w) p) := by
  induction p with
  | lit | atom => rfl
  | add _ _ ih ik | mul _ _ ih ik =>
    simp only [delta_add,delta_mul,ev_add,ev_mul,freeze_add,freeze_mul,ih,ik]

include hp hv in
theorem removed_preserves :
    ev (region.calculus.value z) (Poly.delta (removed w) p) = 0 := by
  obtain ⟨l,hl,hg⟩ := (hp.weaken (J:=fun i => offset w i ≠ 0)
    (fun a _ => offset_ne w a)).finite_weights (offset w)
  rw [freeze_removed]
  refine eliminate _ (offset w) _ l hl (hg.weaken fun _ h => Or.inr h) ?_
  intro k
  refine (frozen_agree _ ?_).trans (shifted_powers hp hv w z (k+1) 0)
  apply hp.weaken
  intro a _
  by_cases h : degree a = w
  · simp [removed,offset,h,zero_integral]
  · simp [removed,offset,h]

#print axioms degree_or_zero
#print axioms keep_eval
#print axioms active_delta
#print axioms removed_preserves
end ADM.Quantum.JetStates
