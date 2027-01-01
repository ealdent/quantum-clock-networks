import JetStatesCount

/-! # Projection retaining exactly one integrated metric degree -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace Wheeler HJ Weight Wheeler.Poly Polynomial
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 920000

private theorem euler_zero (P : ℝ[X] → Prop) (one : ∀ p, P p → p.eval 1 = 0)
    (step : ∀ p, P p → ∀ i : ℕ, P (X * derivative p - C (i:ℝ) * p))
    (p : ℝ[X]) (hp : P p) : p.eval 0 = 0 := by
  suffices ∀ (S : Finset ℕ) (q : ℝ[X]), P q →
      (∀ i, i ≠ 0 → i ∉ S → q.coeff i = 0) → q.eval 0 = 0 from
    this p.support p hp (fun i _ hi => notMem_support_iff.mp hi)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro q h hq
    have he : q = C (q.coeff 0) := by
      ext i
      by_cases e : i = 0
      · simp [e]
      · rw [hq i e (Finset.notMem_empty _),coeff_C,if_neg e]
    have k := one q h
    rw [he,eval_C] at k
    rw [he,eval_C,k]
  | @insert i S _ ih =>
    intro q h hq
    by_cases e : i = 0
    · refine ih _ h (fun j hj h' => hq j hj ?_)
      simp [e,hj,h']
    have t : (X * derivative q - C (i:ℝ) * q).eval 0 = 0 := by
      apply ih _ (step q h i)
      intro j hj h'
      cases j with
      | zero => contradiction
      | succ j =>
        rw [coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul]
        by_cases r : j+1 = i
        · rw [← r,Nat.cast_succ,mul_comm,sub_self]
        · rw [hq _ hj (by simp [r,h']),zero_mul,mul_zero,sub_zero]
    simp only [eval_sub,eval_mul,eval_X,zero_mul,eval_C,zero_sub,neg_eq_zero] at t
    exact (mul_eq_zero.mp t).resolve_left (Nat.cast_ne_zero.mpr e)

private def path (w : ℝ) (z : Q) : Poly L → ℝ[X]
  | .lit r => C r
  | .atom a => if JetStates.degree a = w then C (region.calculus.value z a)
      else C (region.calculus.value z a)*X
  | .add p q => path w z p + path w z q
  | .mul p q => path w z p * path w z q

variable (w : ℝ) (z : Q)

private theorem path_one (p : Poly L) : (path w z p).eval 1 = ev (region.calculus.value z) p := by
  induction p with
  | atom a => rw [path]; split <;> simp
  | lit | add | mul => simp_all [path]

private theorem path_zero (p : Poly L) : (path w z p).eval 0 = ev (keep w z) p := by
  induction p with
  | atom a => rw [path,ev_atom,keep]; split <;> simp
  | lit | add | mul => simp_all [path]

private theorem path_removed (p : Poly L) :
    path w z (Poly.delta (removed w) p) = X * derivative (path w z p) := by
  induction p with
  | lit a => simp [Poly.delta,path]
  | atom a =>
    rw [delta_atom,path,path]
    by_cases h : JetStates.degree a = w
    · simp [removed,h,zero_integral]
    · rw [removed,if_neg h,if_neg h,derivative_C_mul_X,mul_comm]
  | add p q hp hq => rw [delta_add,path,path,hp,hq,map_add,mul_add]
  | mul p q hp hq =>
    rw [delta_mul,path,path,path,path,hp,hq,derivative_mul]
    ring

theorem keep_zero {p : Poly L} (hp : Uses Active p)
    (h : ∀ z, ev (region.calculus.value z) p = 0) : ev (keep w z) p = 0 := by
  let G (f : ℝ[X]) := ∃ q : Poly L, Uses Active q ∧
    (∀ y, ev (region.calculus.value y) q = 0) ∧ path w z q = f
  rw [← path_zero]
  refine euler_zero G ?_ ?_ _ ⟨p,hp,h,rfl⟩
  · rintro _ ⟨q,_,hq,rfl⟩
    rw [path_one,hq]
  · rintro _ ⟨q,gq,hq,rfl⟩ i
    refine ⟨.add (Poly.delta (removed w) q) (.mul (.lit (-(i:ℝ))) q),
      ⟨active_delta w gq,trivial,gq⟩,?_,?_⟩
    · intro y
      simp only [ev_add,ev_mul,ev_lit,removed_preserves gq hq w,hq,mul_zero,add_zero]
    · simp only [path,path_removed,map_neg,neg_mul,sub_eq_add_neg]

theorem keep_ok : Consistent Active (keep w z) := by
  intro p q hp hq h
  have he := keep_zero w z (p := .add p (.mul (.lit (-1)) q)) ⟨hp,trivial,hq⟩
    (by intro y; simp [h y])
  simpa [← sub_eq_add_neg,sub_eq_zero] using he

#print axioms keep_zero
#print axioms keep_ok
end ADM.Quantum.JetStates
