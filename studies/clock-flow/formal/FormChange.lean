import ClockFlow.Screen

/-! Two first-order laws with a common domain. Use the difference of
their quadratic forms to avoid requiring a common squared domain. -/
noncomputable section
namespace ClockFlow.Local.Law
open Real Module Support
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Law E} {S : End ℝ E} {t : ℝ} {u x h : E}

def addLocal (L : Law E) (S : End ℝ E) (e : S.IsSymmetric) : Law E where
  dom := L.dom
  D := L.D+S.comp L.dom.subtype
  herm := by
    intro x y
    change inner ℝ (L.D x+S x) (y:E) = inner ℝ (x:E) (L.D y+S y)
    rw [inner_add_left,inner_add_right,L.herm,e]

def weak (L : Law E) (t : ℝ) (u : E) (w : L.dom) :=
  ∀ v : L.dom, inner ℝ (L.D v) (L.D w) + t*inner ℝ (v:E) (w:E) = inner ℝ (v:E) u

theorem test (p : L.square x h) (k : h+t • x = u) :
    ∃ w : L.dom, (w:E) = x ∧ L.weak t u w := by
  obtain ⟨w,y,rfl,d,rfl⟩ := p
  refine ⟨w,rfl,fun v => ?_⟩
  rw [← k,inner_add_right,real_inner_smul_right,← d,L.herm]

theorem change (e : S.IsSymmetric) (x y : L.dom)
    (p : L.weak t u x) (q : (L.addLocal S e).weak t u y) :
    ‖(L.addLocal S e).D (y-x)‖^2+t*‖(y:E)-(x:E)‖^2 =
    -inner ℝ ((L.addLocal S e).D (y-x)) (S x)-inner ℝ ((y:E)-(x:E)) (S (L.D x)) := by
  let d := y-x
  have h := q d
  rw [← p d] at h
  have i : (L.addLocal S e).D y = (L.addLocal S e).D d + (L.addLocal S e).D x := by
    rw [← map_add]
    simp [d]
  have j : (L.addLocal S e).D x = L.D x + S x := rfl
  have a : (y:E) = (d:E)+(x:E) := by simp [d]
  rw [i,j,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq] at h
  have b : inner ℝ ((L.addLocal S e).D d) (L.D x) =
      inner ℝ (L.D d) (L.D x)+inner ℝ (d:E) (S (L.D x)) := by
    change inner ℝ (L.D d+S d) _ = _
    rw [inner_add_left,e]
  rw [b,a,inner_add_right,real_inner_self_eq_norm_sq] at h
  change ‖(L.addLocal S e).D d‖^2+t*‖(d:E)‖^2 =
    -inner ℝ ((L.addLocal S e).D d) (S x)-inner ℝ (d:E) (S (L.D x))
  linarith

theorem change_price {β A B R : ℝ} (u : 1 ≤ β) (q : β ≤ t)
    (p : 0 ≤ R) (h : A^2+t*B^2 ≤ A*(R/β)+B*(2*R)) : β*B ≤ 3*R := by
  have pos : 0 < β := by linarith
  have b := mul_le_mul_of_nonneg_left h pos.le
  rw [mul_add,mul_add,show β*(A*(R/β)) = A*R by field_simp] at b
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [b,mul_le_mul_of_nonneg_right u (sq_nonneg A),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q pos.le) (sq_nonneg B),
    sq_nonneg (2*A-R),sq_nonneg (β*B-2*R),sq_nonneg R]

end ClockFlow.Local.Law
