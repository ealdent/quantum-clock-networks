import ClockFlow.Intermediate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! The continuum cannot collapse into finitely many repeated positions.
Any compatible physical separator agrees on the prepared vector. -/
noncomputable section
namespace ClockFlow.Waves.Pair
open Real Module Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s a b x y z t : ℝ} (p : Pair E s a b) (sat : shortfall s a b = 0)

def bin (x y : ℝ) := p.past y - p.past x

include sat

theorem fixed_cut (x : ℝ) (U : End ℝ E) (h : U (p.C.op x p.u) = p.C.op x p.u)
    (q : U (p.C.op (1-x) p.v) = 0) : U p.w = p.past x := by
  rw [← p.split sat x,map_add,past,future,map_smul,map_smul,h,q,smul_zero,add_zero]

theorem bin_mass (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    ‖p.bin x y‖^2 = cumulative s a y - cumulative s a x := by
  rw [bin,norm_sub_sq_real,real_inner_comm,p.nested sat hx h hy,
    ← real_inner_self_eq_norm_sq,p.nested sat (hx.trans h) le_rfl hy,
    ← real_inner_self_eq_norm_sq,p.nested sat hx le_rfl (h.trans hy)]
  ring

theorem disjoint (hx : 0 ≤ x) (h : x ≤ y) (q : y ≤ z) (r : z ≤ t) (u : t ≤ 1) :
    inner ℝ (p.bin x y) (p.bin z t) = 0 := by
  rw [bin,bin,inner_sub_left,inner_sub_right,inner_sub_right,
    p.nested sat (hx.trans h) (q.trans r) u,p.nested sat (hx.trans h) q (r.trans u),
    p.nested sat hx (h.trans (q.trans r)) u,p.nested sat hx (h.trans q) (r.trans u)]
  ring

theorem visible (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1) : p.bin x y ≠ 0 := by
  have mon : StrictMono (cumulative s a) := strictMono_of_deriv_pos fun u => by
    rw [((p.model sat).derivative u).deriv]
    exact (p.model sat).density_pos u
  intro n
  have d := p.bin_mass sat hx h.le hy
  rw [n,norm_zero,zero_pow (by decide)] at d
  exact (sub_pos.mpr (mon h)).ne d

include p in
theorem unbounded (n : ℕ) :
    ∃ f : Fin (n+1) → E, LinearIndependent ℝ f := by
  let x := fun k : ℕ => (k:ℝ)/(n+1:ℝ)
  have z : 0 < (n+1:ℝ) := by positivity
  have nonneg (i : Fin (n+1)) : 0 ≤ x i.val := by unfold x; positivity
  have lt (i : Fin (n+1)) : x i.val < x (i.val+1) :=
    (div_lt_div_iff_of_pos_right z).mpr (by exact_mod_cast Nat.lt_succ_self i.val)
  have last (i : Fin (n+1)) : x (i.val+1) ≤ 1 := by
    apply (div_le_iff₀ z).mpr
    rw [one_mul]
    exact_mod_cast i.isLt
  let f := fun i : Fin (n+1) => p.bin (x i.val) (x (i.val+1))
  have apart (i j : Fin (n+1)) (e : i < j) : inner ℝ (f i) (f j) = 0 :=
    p.disjoint sat (nonneg i) (lt i).le
      ((div_le_div_iff_of_pos_right z).mpr (by exact_mod_cast
        (show i.val+1 ≤ j.val from e))) (lt j).le (last j)
  refine ⟨f,linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun i => p.visible sat (nonneg i) (lt i) (last i)) ?_⟩
  intro i j h
  rcases lt_or_gt_of_ne h with q|q
  · exact apart i j q
  rw [real_inner_comm,apart j i q]

include p in
theorem infinite : ¬ FiniteDimensional ℝ E := by
  intro e
  obtain ⟨f,h⟩ := p.unbounded sat (finrank ℝ E)
  have bad := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at bad
  exact Nat.not_succ_le_self _ bad

end ClockFlow.Waves.Pair
