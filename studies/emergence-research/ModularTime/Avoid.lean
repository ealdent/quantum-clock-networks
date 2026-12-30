import ModularTime.Face

/-! A simultaneous failure to return near the origins of all the
observed phases, checked up to a finite integer limit. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}
variable {p : J} {N b : ℝ}

def separated (T : J → ℝ) (o p : J) (N b : ℝ) := ∀ k : ℤ, k ≠ 0 →
  |(k:ℝ)| ≤ (2*|delay T o p|+1)*N →
  ∀ m : J → ℤ, ∃ j, b ≤ |(k:ℝ)*delay T o j-(m j:ℝ)*delay T o p|

def cutoff (F : Dates.Sites d → ℝ) (T : J → ℝ) (o p : J) :=
  ‖F‖+1/|delay T o p|+1

omit [Fintype J] in
theorem large_return (v : delay T o p ≠ 0) (i : Dates.Sites d)
    {u : ℝ} (a : cutoff F T o p ≤ |u|) (h : |u| ≤ N) :
    let k := round ((u-F i)*delay T o p)
    k ≠ 0 ∧ |(k:ℝ)| ≤ (2*|delay T o p|+1)*N := by
  intro k
  have w : |F i| ≤ ‖F‖ := norm_le_pi_norm F i
  have z : 0 < |delay T o p| := abs_pos.mpr v
  have r : |(u-F i)*delay T o p-(k:ℝ)| ≤ 1/2 := abs_sub_round _
  have f := abs_sub_abs_le_abs_sub u (F i)
  unfold cutoff at a
  have b := (show 0 < 1/|delay T o p| by positivity)
  constructor
  · intro e
    rw [e,Int.cast_zero,sub_zero,abs_mul] at r
    have t : 1/|delay T o p| ≤ |u-F i| := by linarith
    rw [div_le_iff₀ z] at t
    linarith
  have j : |u-F i| ≤ N+N := (abs_sub _ _).trans (add_le_add h (by linarith))
  have g := abs_sub_abs_le_abs_sub (k:ℝ) ((u-F i)*delay T o p)
  rw [abs_sub_comm (k:ℝ),abs_mul] at g
  linarith [mul_le_mul_of_nonneg_right j z.le,norm_nonneg F]

theorem arithmetic (v : delay T o p ≠ 0) (g : separated T o p N b) (i : Dates.Sites d)
    (S : J → ℝ) {u : ℝ} (a : cutoff F T o p ≤ |u|) (h : |u| ≤ N) :
    b ≤ (‖T‖+1)*(4*π*(|u| * ‖S-T‖)+distanceTo F T o i (vector (S,u))) := by
  let x := fun j => (u-F i)*delay T o j
  let m := fun j => round (x j)
  let D := 4*π*(|u| * ‖S-T‖)+distanceTo F T o i (vector (S,u))
  have k := large_return v i a h
  obtain ⟨j,e⟩ := g (m p) k.1 k.2 m
  apply e.trans
  have le (l : J) : |delay T o l| ≤ 2*‖T‖ := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (norm_le_pi_norm T l) (norm_le_pi_norm T o))
  have y (l : J) : |(m l:ℝ)-x l| ≤ D/4 := by
    rw [abs_sub_comm]
    have f : 4*|x l-(m l:ℝ)| ≤ D := defects _ _ _ _ _ _ _
    linarith
  rw [show (m p:ℝ)*delay T o j-(m j:ℝ)*delay T o p =
    ((m p:ℝ)-x p)*delay T o j-((m j:ℝ)-x j)*delay T o p by unfold x;ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have nn : 0 ≤ D := by unfold D distanceTo;positivity
  apply (add_le_add (mul_le_mul (y p) (le j) (abs_nonneg _) (by positivity))
    (mul_le_mul (y j) (le p) (abs_nonneg _) (by positivity))).trans
  change _ ≤ (‖T‖+1)*D
  linarith

end
end ModularTime.Traces
