import Formal.RingSixPeak
import Formal.RingSixShadow

/-!
Change of basis with one controlled determinant. The comparisons here
do not assume a positive lower bound on the small singular value.
-/
noncomputable section
namespace RingSix

def stretch {k : Type*} [Field k] (c : k) (v : V k) : V k := fun i => c*v i

section Linear
variable {k : Type*} [Field k]

theorem dot_stretch (c : k) (u v : V k) :
    dot (stretch c u) v = c*dot u v := by simp only [stretch,dot]; ring

theorem dot_stretch' (c : k) (u v : V k) :
    dot u (stretch c v) = c*dot u v := by rw [dot_comm,dot_stretch,dot_comm]

theorem wedge_scaled (c : k) (u v : V k) :
    wedge u (stretch c v) = c*wedge u v := by simp only [stretch,wedge]; ring

theorem dot_zero {u v z : V k} (hu : dot z u = 0) (hv : dot z v = 0)
    (hz : z ≠ 0) : wedge u v = 0 := by
  by_contra n
  apply hz
  funext i
  obtain ⟨x,y,d⟩ := decomposition n (fun j => if j = i then 1 else 0)
  have e := dot_comb x u y v z
  rw [d,hu,hv] at e
  rcases casesD i with rfl|rfl <;> simpa [dot] using e

theorem wedge_zero {u v z : V k} (p : wedge u v = 0) (h : dot z u = 0)
    (d : dot z v ≠ 0) : u = 0 := by
  funext i
  have q : dot z u*v i-dot z v*u i = 0 := by
    rcases casesD i with rfl|rfl
    · unfold wedge at p; unfold dot; linear_combination -z 1 * p
    · unfold wedge at p; unfold dot; linear_combination z 0 * p
  rw [h,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at q
  exact q.resolve_left d

theorem act_scale (c : k) (A : M k) (v : V k) :
    act A (stretch c v) = stretch c (act A v) := funext fun _ => dot_stretch' _ _ _

theorem apply_det (A : M k) (u v x y : V k) :
    dot u (act A x)*dot v (act A y)-dot u (act A y)*dot v (act A x) =
      wedge u v * (det A * wedge x y) := by rw [dot_wedge,wedge_act]

end Linear

variable {u v f g z : V K} {x y a d e : K} {A : M K}

theorem Below.neg_iff : -x ≼ₛ y ↔ x ≼ₛ y :=
  ⟨fun p => by simpa using p.neg,Below.neg⟩

theorem Same.cancel (h : x*d ≍ₛ y*d) (n : d ≠ 0) : x ≍ₛ y :=
  (h.low.cancel n).same (h.high.cancel n)

theorem Same.swap_wedge (u v : V K) : wedge u v ≍ₛ wedge v u := by
  rw [wedge_swap u v]
  exact ((below_refl _).neg.same (by simpa using (below_refl (-wedge u v)).neg)).symm

theorem Same.det_of_tests (t : Tiny e) (ne : e ≠ 0)
    (p : Strong (dot f u)) (q : dot f v ≼ₛ e) (r : dot g u ≼ₛ e) (s : dot g v ≍ₛ e) :
    wedge f g * wedge u v ≍ₛ e := by
  rw [← dot_wedge]
  exact (s.left p).det_sub (q.mul r) t ne

theorem Same.left_cancel (h : x*y ≍ₛ x*d) (n : x ≠ 0) : y ≍ₛ d := by
  rw [mul_comm x y,mul_comm x d] at h
  exact h.cancel n

theorem Same.unscale (p : x*y ≍ₛ x) (n : x ≠ 0) : Strong y :=
  ((show x*y ≍ₛ x*1 by rwa [mul_one]).left_cancel n).strong strong_one

theorem Below.unscale (p : x*y ≼ₛ x) (n : x ≠ 0) : Bdd y := by
  rw [mul_comm] at p
  simpa only [mul_div_cancel_right₀ _ n] using p.div

theorem scaled_ne (p : x*y ≍ₛ e) (n : e ≠ 0) : x ≠ 0 ∧ y ≠ 0 :=
  mul_ne_zero_iff.mp (p.ne n)

theorem VS.bdd (p : VS v x) (h : Bdd x) : VB v := fun i => (p i).bdd h

theorem VS.act (p : VS v x) (h : MB A) : VS (RingSix.act A v) x :=
  fun i => (h i).trn_mul p

/-- Both evaluations are small. Multiply by the determinant before
    solving so that the bound remains meaningful near singularity. -/
theorem solve_scaled (b : VB u) (c : VB v) (p : dot z u ≼ₛ e) (q : dot z v ≼ₛ e) (i : D) :
    wedge u v*z i ≼ₛ e := by
  rcases casesD i with rfl|rfl
  · rw [show wedge u v*z 0 = dot z u*v 1-dot z v*u 1 by simp only [dot,wedge]; ring]
    exact (p.right (c 1)).sub (q.right (b 1))
  · rw [show wedge u v*z 1 = dot z v*u 0-dot z u*v 0 by simp only [dot,wedge]; ring]
    exact (q.right (b 0)).sub (p.right (c 0))

theorem solve_small (b : VB u) (c : VB v) (p : dot z u ≼ₛ e) (q : dot z v ≼ₛ e)
    (ne : wedge u v ≠ 0) : VS z (e / wedge u v) := by
  intro i
  exact Below.cancel (z := wedge u v) (by
    rw [div_mul_cancel₀ _ ne,mul_comm]; exact solve_scaled b c p q i) ne

theorem solve_bdd (b : VB u) (h : VS v (wedge u v)) (p : Bdd (dot z u))
    (q : dot z v ≼ₛ wedge u v) (ne : wedge u v ≠ 0) : VB z := by
  intro i
  apply Below.unscale _ ne
  rcases casesD i with rfl|rfl
  · rw [show wedge u v*z 0 = dot z u*v 1-dot z v*u 1 by simp only [dot,wedge]; ring]
    exact ((h _).left p).sub (q.right (b _))
  · rw [show wedge u v*z 1 = dot z v*u 0-dot z u*v 0 by simp only [dot,wedge]; ring]
    exact (q.right (b _)).sub ((h _).left p)

theorem solve_transfer (b : VB u) (c : VB v) (p : dot z u ≼ₛ e) (q : dot z v ≼ₛ e)
    (ne : e ≠ 0) (w : wedge u v*d ≍ₛ e) : VS z d := by
  intro i
  have f := (solve_scaled b c p q i).trans w.high
  rw [mul_comm,mul_comm (wedge u v)] at f
  exact f.cancel (scaled_ne w ne).1

theorem VS.through (h : VS v x) (p : ∀ i, A i 0 ≼ₛ y ∧ A i 1 ≼ₛ y) :
    VS (RingSix.act A v) (y*x) := by
  intro i
  exact (((p i).1).mul (h 0)).add (((p i).2).mul (h 1))

theorem solve_frame {b : K} (u₀ : VB u) (v₀ : VB v)
    (r : VS (act A u) d) (s : VS (act A v) d)
    (ne : wedge u v ≠ 0) (h : b = d / wedge u v) : ∀ i, VS (A i) b := by
  subst b
  exact fun i => solve_small u₀ v₀ (r i) (s i) ne

theorem VS.trn {A : M K} (p : ∀ i, VS (A i) x) (j : D) : VS (RingSix.trn A j) x :=
  fun i => p i j

theorem alive_test (p : VB z) (q : VS u e) (n : e ≠ 0) (h : dot z u ≍ₛ e) : Alive z := by
  have g : Strong (dot z (fun i => u i/e)) := by
    rw [show dot z (fun i => u i/e) = dot z u/e by simp only [dot,div_eq_mul_inv]; ring]
    exact h.div n
  rw [dot_comm] at g
  exact dot_alive (fun i => (q i).div) p g

end RingSix
