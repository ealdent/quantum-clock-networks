import ClockFlow.SectorCells

/-! Each remote possibility is a nondecreasing test on local states.
A stationary population gives strict inclusions zero weight. -/
noncomputable section
namespace ClockFlow.Cells
open Finset
variable {A B L : Type*} [Fintype A] [DecidableEq A] [Fintype L]

def out (K : L → Local A) (p : A → ℝ) (j : A) := ∑ i, prob K j i * p i

def flow (K : L → Local A) (p f : A → ℝ) (j i : A) :=
  prob K j i * p i * (f j-f i)

theorem balance {K : L → Local A} (c : Complete K) (p f : A → ℝ) :
    (∑ j, ∑ i, flow K p f j i) = ∑ j, (out K p j-p j)*f j := by
  simp only [flow,mul_sub,sum_sub_distrib,sub_mul]
  congr 1
  · simp only [out,sum_mul]
  rw [sum_comm]
  simp only [← sum_mul,stochastic c,one_mul]

variable {K : L → Local A} {F : A → B → Prop} {p : A → ℝ} {i j : A}
  (c : Complete K) (h : LegalAll F K) (w : ∀ k, 0 ≤ p k)

include h w in
omit [DecidableEq A] in
theorem monotone_flow (f : A → ℝ) (m : ∀ a b, Includes F a b → f a ≤ f b)
    (j i : A) : 0 ≤ flow K p f j i := by
  rcases (nonneg K j i).eq_or_lt with z|u
  · simp [flow,← z]
  exact mul_nonneg (mul_nonneg u.le (w i)) (sub_nonneg.mpr (m i j ((lawful _ _).mp h j i u)))

include c h w in
theorem one_flux (f : A → ℝ) (m : ∀ a b, Includes F a b → f a ≤ f b) (j i : A) :
    flow K p f j i ≤ ∑ a, (out K p a-p a)*f a := by
  rw [← balance c]
  exact (single_le_sum (f := fun x => flow K p f j x)
    (fun x _ => monotone_flow h w f m j x) (mem_univ i)).trans
    (single_le_sum (f := fun y => ∑ x, flow K p f y x)
      (fun y _ => sum_nonneg fun x _ => monotone_flow h w f m y x) (mem_univ j))

open Classical in
include c h w in
theorem strict_cost (b : B) (s : F j b) (t : ¬F i b) :
    prob K j i * p i ≤ ∑ a, if F a b then out K p a-p a else 0 := by
  let f := fun a => if F a b then (1:ℝ) else 0
  have m (x y : A) (q : Includes F x y) : f x ≤ f y := by
    by_cases u : F x b
    · simp [f,u,q b u]
    simp [f,u]
    split_ifs <;> norm_num
  simpa [f,flow,s,t,mul_ite] using one_flux c h w f m j i

include c h w in
theorem no_return (z : out K p = p) (u : 0 < p i) (v : 0 < prob K j i) :
    Includes F i j ∧ Includes F j i := by
  refine ⟨(lawful _ _).mp h j i v,?_⟩
  intro b s
  by_contra t
  have r := strict_cost c h w b s t
  simp only [z,sub_self,ite_self,sum_const_zero] at r
  exact (mul_pos v u).not_ge r

def UnitalPop (K : L → Local A) := ∀ j, ∑ i, prob K j i = 1

include c h in
theorem unital_cut (q : UnitalPop K) (u : L) (v : K u j i ≠ 0) : Includes F j i := by
  have z : out K (fun _ => 1) = fun _ => 1 := by funext a; simp [out,q a]
  exact (no_return c h (fun _ => zero_le_one) z zero_lt_one
    ((positive K j i).mpr ⟨u,v⟩)).2

end ClockFlow.Cells
