import ModularTime.GenericLift

/-! An arithmetic alternative to a generic sampling hypothesis.
A rank-one array of turns has only one lift if one factor has
rational rank at least three and the other at least two. -/
namespace ModularTime.Unwrap
noncomputable section
variable {f g h t u w x y p q : ℝ}

def triple (f g h : ℝ) := ∀ a b c : ℤ, a*f+b*g+c*h = 0 → a = 0 ∧ b = 0 ∧ c = 0

theorem triple.first (r : triple f g h) : independent f g := by
  intro i j e
  obtain ⟨a,b,_⟩ := r i j 0 (by simpa using e)
  exact ⟨a,b⟩

theorem independent.left (r : independent f g) : f ≠ 0 := by
  intro z
  exact one_ne_zero (r 1 0 (by simp [z])).1

theorem independent.reduce (r : independent f g) {i j : ℤ}
    (a : x*f = i) (b : x*g = j) : x = 0 := by
  have z := (r j (-i) (by push_cast; linear_combination g*a - f*b)).2
  exact (mul_eq_zero.mp (a.trans (by simp [neg_eq_zero.mp z]))).resolve_right r.left

/-- Three rationally independent frequencies cannot all be integer
combinations of two frequencies, even after a common rescaling. -/
theorem collapse (r : triple f g h) {a b c i j k : ℤ}
    (A : x*f = a*p+i*q) (B : x*g = b*p+j*q) (C : x*h = c*p+k*q) : x = 0 := by
  by_contra nx
  obtain ⟨d,e,z⟩ := r (b*k-c*j) (c*i-a*k) (a*j-b*i) (by
    apply mul_left_cancel₀ nx
    push_cast
    linear_combination (b*k-c*j)*A+(c*i-a*k)*B+(a*j-b*i)*C)
  have m : (a:ℝ)*j-b*i = 0 := by exact_mod_cast z
  have aa := r.first b (-a) (by
    apply mul_left_cancel₀ nx
    push_cast
    linear_combination b*A - a*B - q*m)
  have ii := r.first j (-i) (by
    apply mul_left_cancel₀ nx
    push_cast
    linear_combination j*A - i*B + p*m)
  exact mul_ne_zero nx r.first.left (A.trans (by simp [neg_eq_zero.mp aa.2,neg_eq_zero.mp ii.2]))

variable {I J : Type*} {F G : I → ℝ} {T S : J → ℝ}

theorem collinear {i j k : I} (r : triple (F i) (F j) (F k))
    (same : ∀ l s, turn (G l*S s) = turn (F l*T s)) (a b : J) :
    T a*S b-T b*S a = 0 := by
  have comp (l : I) : ∃ m n : ℤ,
      (T a*S b-T b*S a)*F l = m*S a+n*(-S b) := by
    obtain ⟨m,e⟩ := phase_iff.mp (same l b)
    obtain ⟨n,z⟩ := phase_iff.mp (same l a)
    exact ⟨m,n,by linear_combination S a*e-S b*z⟩
  obtain ⟨a₁,b₁,e⟩ := comp i
  obtain ⟨a₂,b₂,g⟩ := comp j
  obtain ⟨a₃,b₃,h⟩ := comp k
  exact collapse r e g h

theorem rigid {i j k : I} {a b : J} (r : triple (F i) (F j) (F k))
    (s : independent (T a) (T b)) (same : ∀ l v, turn (G l*S v) = turn (F l*T v)) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ l, G l = c*F l) ∧ (∀ v, S v = T v/c) := by
  let u := S a/T a
  have times (v : J) : S v = u*T v := by
    unfold u
    have n := s.left
    field_simp
    linarith [collinear r same a v]
  have rows (l : I) : u*G l = F l := by
    have one (v : J) : ∃ m : ℤ, (u*G l-F l)*T v = m := by
      obtain ⟨m,e⟩ := phase_iff.mp (same l v)
      rw [times] at e
      exact ⟨m,by linarith⟩
    obtain ⟨m,e⟩ := one a
    obtain ⟨n,h⟩ := one b
    exact sub_eq_zero.mp (s.reduce e h)
  have pos : u ≠ 0 := (mul_ne_zero_iff.mp (show u*G i ≠ 0 by rw [rows];exact r.first.left)).1
  refine ⟨u⁻¹,inv_ne_zero pos,fun l => ?_,fun v => ?_⟩
  · rw [← rows l,inv_mul_cancel_left₀ pos]
  rw [div_inv_eq_mul,mul_comm,times]

theorem rigid' {i j : I} {a b c : J} (r : independent (F i) (F j))
    (s : triple (T a) (T b) (T c)) (same : ∀ l v, turn (G l*S v) = turn (F l*T v)) :
    ∃ k : ℝ, k ≠ 0 ∧ (∀ l, G l = k*F l) ∧ (∀ v, S v = T v/k) := by
  obtain ⟨k,h,t,g⟩ := rigid (G := S) (S := G) s r
    (fun v l => by simpa only [mul_comm] using same l v)
  exact ⟨k⁻¹, inv_ne_zero h, fun l => (g l).trans (by ring), fun v => (t v).trans (by rw [div_inv_eq_mul,mul_comm])⟩

end
end ModularTime.Unwrap
