import Formal.RingSixScale
import Formal.RingCorners
import Mathlib.Tactic.FinCases

/-!
Two-dimensional calculations for the three-link obstructions. A station
with two input labels supplies two vectors. A large response on one and
a small, nonzero response on the other control their determinant, even if
the two vectors do not stay uniformly independent.
-/
noncomputable section
namespace RingSix

abbrev D := Fin 2
abbrev V (k : Type*) := D → k
abbrev M (k : Type*) := D → V k
abbrev H := D × D

def flip : D → D := ![1,0]
@[simp] theorem flip_flip (i : D) : flip (flip i) = i := by fin_cases i <;> rfl
@[simp] theorem flip_ne (i : D) : flip i ≠ i := by fin_cases i <;> decide
theorem either (i j : D) : i = j ∨ i = flip j := by fin_cases i <;> fin_cases j <;> decide

theorem casesD (i : D) : i = 0 ∨ i = 1 := by fin_cases i <;> decide

section Algebra
variable {k : Type*} [Field k]

def dot (u v : V k) := u 0 * v 0 + u 1 * v 1
def wedge (u v : V k) := u 0 * v 1 - u 1 * v 0
def act (A : M k) (v : V k) : V k := fun i => dot (A i) v
def trn (A : M k) : M k := fun i j => A j i
def mm (A B : M k) : M k := fun i => act (trn B) (A i)
def det (A : M k) := wedge (A 0) (A 1)
def comb (x : k) (u : V k) (y : k) (v : V k) : V k := fun i => x*u i + y*v i

theorem dot_comm (u v : V k) : dot u v = dot v u := by unfold dot; ring
theorem dot_comb (x : k) (u : V k) (y : k) (v z : V k) :
    dot z (comb x u y v) = x*dot z u + y*dot z v := by simp only [dot,comb]; ring
theorem act_comb (x : k) (u : V k) (y : k) (v : V k) (A : M k) :
    act A (comb x u y v) = comb x (act A u) y (act A v) := by
  funext i
  exact dot_comb _ _ _ _ _
theorem transpose (u v : V k) (A : M k) :
    dot u (act A v) = dot v (act (trn A) u) := by simp only [dot,act,trn]; ring
theorem mm_apply (A B : M k) (i j : D) : mm A B i j = dot (A i) (trn B j) :=
  dot_comm _ _
theorem act_mm (A B : M k) (v : V k) : act (mm A B) v = act A (act B v) := by
  funext i
  simp only [mm,act,trn,dot]
  ring
theorem mm_assoc (A B C : M k) : mm (mm A B) C = mm A (mm B C) := by
  funext i j
  simp only [mm,act,trn,dot]
  ring
theorem det_trn (A : M k) : det (trn A) = det A := by simp only [det,wedge,trn]; ring
theorem wedge_swap (u v : V k) : wedge v u = -wedge u v := by unfold wedge; ring
theorem wedge_act (A : M k) (u v : V k) :
    wedge (act A u) (act A v) = det A * wedge u v := by
  simp only [det,wedge,act,dot]; ring
theorem det_mm (A B : M k) : det (mm A B) = det A * det B := by
  simp only [mm,det,wedge,act,trn,dot]; ring
theorem wedge_comb (x : k) (u : V k) (y : k) (v : V k) :
    wedge u (comb x u y v) = y*wedge u v := by simp only [wedge,comb]; ring
theorem reconstruct (u v z : V k) (i : D) :
    wedge u v*z i = wedge z v*u i + wedge u z*v i := by
  rcases casesD i with rfl|rfl <;> simp only [wedge] <;> ring

theorem decomposition {u v : V k} (h : wedge u v ≠ 0) (z : V k) :
    ∃ x y : k, comb x u y v = z := by
  refine ⟨wedge z v / wedge u v,wedge u z / wedge u v,?_⟩
  funext i
  rw [comb,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← reconstruct,mul_div_cancel_left₀ _ h]

theorem three_vectors (u v w : V k) :
    ∃ a b c : k, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ ∀ i, a*u i + b*v i = c*w i := by
  by_cases h : wedge u v = 0
  · by_cases p : ∃ j, u j ≠ 0
    · obtain ⟨j,hj⟩ := p
      refine ⟨-v j,u j,0,.inr (.inl hj),fun i => ?_⟩
      unfold wedge at h
      rcases casesD i with rfl|rfl <;> rcases casesD j with rfl|rfl <;> first | ring1 | linear_combination h | linear_combination -h
    push Not at p
    exact ⟨1,0,0,.inl one_ne_zero,fun i => by simp [p]⟩
  obtain ⟨x,y,e⟩ := decomposition h w
  exact ⟨x,y,1,.inr (.inr one_ne_zero),fun i => by rw [one_mul]; exact congrFun e i⟩

theorem dot_wedge (f g u v : V k) :
    dot f u*dot g v-dot f v*dot g u = wedge f g*wedge u v := by
  simp only [dot,wedge]; ring

end Algebra

def VB (u : V K) := ∀ i, Bdd (u i)
def MB (A : M K) := ∀ i, VB (A i)
def VS (u : V K) (e : K) := ∀ i, u i ≼ₛ e
def Alive (u : V K) := ∃ i, Strong (u i)

variable {x y z a b e : K} {u v f g : V K} {A : M K}

theorem Below.of_mul (h : x*y ≼ₛ z) (p : Strong x) : y ≼ₛ z := by
  simpa only [mul_comm x y,mul_inv_cancel_right₀ p.ne] using h.right p.inv.bdd
theorem Below.of_right (h : x*y ≼ₛ z) (p : Strong y) : x ≼ₛ z :=
  (show y*x ≼ₛ z by rw [mul_comm]; exact h).of_mul p
theorem Below.divide (h : x ≼ₛ y*z) (p : z ≠ 0) : x/z ≼ₛ y :=
  Below.cancel (z := z) (by rwa [div_mul_cancel₀ _ p]) p

theorem Below.unit_or (p : x ≼ₛ x*y) (hx : x ≠ 0) (hy : Bdd y) : Strong y :=
  (Below.cancel (z := x) (by rw [one_mul,mul_comm y]; exact p) hx).strong strong_one hy

theorem Same.det_sub (h : x ≍ₛ e) (p : y ≼ₛ e*e) (t : Tiny e) (ne : e ≠ 0) :
    x-y ≍ₛ e := by
  have q : Tiny (y/e) := (p.divide ne).tiny t
  exact ⟨_,((h.div ne).sub q),by rw [← sub_div,mul_div_cancel₀ _ ne]⟩

theorem VB.dot (p : VB u) (q : VB v) : Bdd (RingSix.dot u v) :=
  ((p 0).mul (q 0)).add ((p 1).mul (q 1))
theorem VB.wedge (p : VB u) (q : VB v) : Bdd (RingSix.wedge u v) :=
  ((p 0).mul (q 1)).sub ((p 1).mul (q 0))
theorem VB.trn_mul (p : VB u) (q : VS v e) : RingSix.dot u v ≼ₛ e :=
  ((q 0).left (p 0)).add ((q 1).left (p 1))
theorem VS.dot (p : VS u x) (q : VS v y) : RingSix.dot u v ≼ₛ x*y :=
  ((p 0).mul (q 0)).add ((p 1).mul (q 1))
theorem MB.trn (p : MB A) : MB (RingSix.trn A) := fun i j => p j i
theorem MB.act (p : MB A) (q : VB u) : VB (RingSix.act A u) := fun i => (p i).dot q
theorem MB.det (p : MB A) : Bdd (RingSix.det A) := (p 0).wedge (p 1)

theorem dot_alive (p : VB f) (q : VB u) (r : Strong (dot f u)) : Alive u := by
  by_contra! h
  unfold Alive at h
  push Not at h
  exact r.not_tiny (((p 0).mul_tiny ((q 0).cases.resolve_right (h 0))).add
    ((p 1).mul_tiny ((q 1).cases.resolve_right (h 1))))

/-- One corner test and any mixed test at the same pair of labels. -/
structure Rim (e : K) (u v : V K) : Prop where
  main : VB u
  off : VB v
  sees : ∃ f, VB f ∧ Strong (dot f u) ∧ dot f v ≼ₛ e
  both : ∃ g, VB g ∧ dot g u ≼ₛ e ∧ dot g v ≍ₛ e

namespace Rim
variable (h : Rim e u v) (t : Tiny e) (ne : e ≠ 0)
include h

theorem alive : Alive u := by
  obtain ⟨_,a,b,_⟩ := h.sees
  exact dot_alive a h.main b

include t ne in
theorem lower : e ≼ₛ wedge u v := by
  obtain ⟨f,a,b,c⟩ := h.sees
  obtain ⟨g,d,i,j⟩ := h.both
  have r := (j.left b).det_sub (c.mul i) t ne
  rw [dot_wedge] at r
  exact r.high.trans ((below_refl _).left (a.wedge d))

include t ne in
theorem entries : VS v (wedge u v) := by
  obtain ⟨f,a,b,c⟩ := h.sees
  intro i
  apply Below.of_mul (x := dot f u) _ b
  have r := ((c.trans (h.lower t ne)).right (h.main i))
  rcases casesD i with rfl|rfl
  · rw [show dot f u*v 0=dot f v*u 0 - f 1*wedge u v by simp only [dot,wedge]; ring]
    exact r.sub ((below_refl _).left (a 1))
  · rw [show dot f u*v 1=dot f v*u 1 + f 0*wedge u v by simp only [dot,wedge]; ring]
    exact r.add ((below_refl _).left (a 0))

end Rim

end RingSix
