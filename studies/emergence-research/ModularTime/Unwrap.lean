import ModularTime.Returns

/-! A finite certificate from two visible transitions and two dates
relative to an arbitrary reference date. Phase angles are in turns.
No timestamps, known rates, equal spacing or bound on the number of
whole turns is needed for the exact comparison. -/
namespace ModularTime.Unwrap
open Real Returns
noncomputable section
variable {x y z w u v r s : ℝ}

def wraps (x u : ℝ) := ∃ k : ℤ, u = x + k
def turn (x : ℝ) := phase (2*π*x)

theorem phase_iff : turn u = turn x ↔ wraps x u := by
  rw [turn,turn,period]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
      (by rw [mul_add,h])⟩
  rintro ⟨k,rfl⟩
  exact ⟨k,by ring⟩

def free (x y z w : ℝ) := ∀ a b c d k : ℤ,
    a*x+b*y+c*z+d*w = (k:ℝ) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

theorem observable (h : free x y z w)
    (hx : wraps x u) (hy : wraps y v) (hz : wraps z r) (hw : wraps w s) :
    free u v r s := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨l,rfl⟩ := hz
  obtain ⟨m,rfl⟩ := hw
  intro a b c d k e
  exact h a b c d (k-a*i-b*j-c*l-d*m) (by push_cast; linarith)

theorem anchor (h : free x y z w) : x ≠ 0 := by
  intro q
  exact one_ne_zero (h 1 0 0 0 0 (by simp [q])).1

theorem lift (h : free x y z w) (rank : x*w = y*z) (rank' : u*s = v*r)
    (hx : wraps x u) (hy : wraps y v) (hz : wraps z r) (hw : wraps w s) :
    u = x ∧ v = y ∧ r = z ∧ s = w := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨l,rfl⟩ := hz
  obtain ⟨m,rfl⟩ := hw
  obtain ⟨a,b,c,d⟩ := h m (-l) (-j) i (j*l-i*m) (by push_cast; linarith)
  simp [a,d,neg_eq_zero.mp b,neg_eq_zero.mp c]

theorem row (h : free x y z w) (link : u*y = v*x) (link' : r*y = s*x)
    (hu : wraps u r) (hv : wraps v s) : r = u := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  have a := (h (-j) i 0 0 0 (by push_cast; linarith)).2.1
  simp [a]

theorem column (h : free x y z w) (link : u*z = v*x) (link' : r*z = s*x)
    (hu : wraps u r) (hv : wraps v s) : r = u := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  have a := (h (-j) 0 i 0 0 (by push_cast; linarith)).2.2.1
  simp [a]

variable {I J : Type*}

/-- Arbitrary additional transitions and arbitrary additional dates,
even ones with zero rate or duration. A single nonresonant minor
suffices. Negative c accounts for reversal. -/
theorem identify (F G : I → ℝ) (T S : J → ℝ) (i j : I) (p q : J)
    (h : free (F i*T p) (F i*T q) (F j*T p) (F j*T q))
    (same : ∀ r s, turn (G r*S s) = turn (F r*T s)) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ r, G r = c*F r) ∧ (∀ s, S s = T s / c) := by
  have wrap (r s) := phase_iff.mp (same r s)
  obtain ⟨a,b,d,_⟩ := lift h (by ring) (by ring) (wrap i p) (wrap i q) (wrap j p) (wrap j q)
  have n := anchor h
  have m : G i*S p ≠ 0 := a ▸ n
  obtain ⟨gi,sp⟩ := mul_ne_zero_iff.mp m
  obtain ⟨fi,tp⟩ := mul_ne_zero_iff.mp n
  have rows (r) : G r*S p = F r*T p :=
    row h (by ring) (by rw [← a,← b];ring) (wrap r p) (wrap r q)
  have cols (s) : G i*S s = F i*T s :=
    column h (by ring) (by rw [← a,← d];ring) (wrap i s) (wrap j s)
  refine ⟨G i/F i,div_ne_zero gi fi,fun r => ?_,fun s => ?_⟩
  · field_simp
    apply mul_right_cancel₀ sp
    linear_combination (F i)*(rows r) - (F r)*a
  rw [div_div_eq_mul_div]
  exact (eq_div_iff gi).mpr (by linarith [cols s])

end
end ModularTime.Unwrap
