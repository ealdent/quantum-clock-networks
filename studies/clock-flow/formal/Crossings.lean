import ClockFlow.GoldenReach
import ClockFlow.Accumulation

/-! Compare two rotated samples. In the bulk both use the same
transition. The few samples near a cut can be charged separately. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}

structure Drift (r : ℝ) (d : ℝ → ℝ) : Prop where
  small : ∀ u, |d u| ≤ r^3
  slow : ∀ u v, |d u-d v| ≤ r^3*|u-v|

def branch (p q : ℝ → ℝ) (x : ℝ) := if x < 1 then p else q
def rate (p q : ℝ → ℝ) (x : ℝ) := branch p q x x

variable {p q : ℝ → ℝ}

theorem Drift.select (b : Drift r p) (c : Drift r q) (x : ℝ) :
    Drift r (branch p q x) := by unfold branch; split <;> assumption

def hit (r x y : ℝ) := if |x-y| ≤ 2*r then 2*r^3 else 0

theorem hit_pos (s : Size r) (x y : ℝ) : 0 ≤ hit r x y := by
  have := s.pos
  unfold hit
  split <;> positivity

theorem Ratio.penalty (g : Ratio a) (s : Size r) (x y : ℝ) (w : n*r^2 ≤ 24) :
    (∑ i ∈ range n, hit r (walk a i x) y) ≤ 194*r^2 := by
  have v := s.pos
  have c := g.count x y w (by positivity : 0 ≤ 2*r)
  unfold hit
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right c v.le,s.cube]

theorem Ratio.bulk (g : Ratio a) (d : Band a y) (near : |x-y| ≤ 2*r)
    (i : ℕ) (u : ¬ |walk a i x-0| ≤ 2*r) (v : ¬ |walk a i x-(a+1)| ≤ 2*r)
    (h : Band a x) :
    walk a i y = walk a i x+(y-x) := by
  have b := h.stay g i
  rw [sub_zero,abs_of_nonneg b.1] at u
  rw [abs_of_nonpos (sub_nonpos.mpr b.2)] at v
  rw [abs_le] at near
  obtain ⟨j,_,p⟩ := net_shift a x i
  obtain ⟨k,_,q⟩ := net_shift a y i
  apply same_copy (d := (j:ℤ)-k) (d.stay g _) (by linarith) (by linarith)
  push_cast
  linarith

theorem Ratio.match_rate (g : Ratio a) (s : Size r) (b : Drift r p) (c : Drift r q)
    (h : Band a x) (d : Band a y) (near : |x-y| ≤ 2*r) (i : ℕ) :
    |rate p q (walk a i x)-rate p q (walk a i y)| ≤
    2*r^4 + hit r (walk a i x) 0 + hit r (walk a i x) 1 + hit r (walk a i x) (a+1) := by
  have hi (v : ℝ) := hit_pos s (walk a i x) v
  have k : |rate p q (walk a i x)-rate p q (walk a i y)| ≤ 2*r^3 := by
    apply (abs_sub _ _).trans
    rw [two_mul]
    exact add_le_add ((b.select c _).small _) ((b.select c _).small _)
  have hp (v : ℝ) (z : |walk a i x-v| ≤ 2*r) : hit r (walk a i x) v = 2*r^3 := if_pos z
  have vr : 0 ≤ r^4 := by positivity
  by_cases u : |walk a i x-0| ≤ 2*r
  · linarith [hp _ u,hi 1,hi (a+1)]
  by_cases v : |walk a i x-(a+1)| ≤ 2*r
  · linarith [hp _ v,hi 1,hi 0]
  by_cases j : |walk a i x-1| ≤ 2*r
  · linarith [hp _ j,hi (a+1),hi 0]
  have l := g.bulk d near i u v h
  have eq : branch p q (walk a i y) = branch p q (walk a i x) := by
    rw [abs_le] at near j
    unfold branch
    split_ifs <;> first | rfl | exfalso; apply j; constructor <;> linarith
  unfold rate
  rw [eq]
  apply ((b.select c _).slow _ _).trans
  rw [l,show walk a i x-(walk a i x+(y-x)) = x-y by ring]
  have := s.pos
  linarith [mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ r^3),hi 0,hi 1,hi (a+1)]

end ClockFlow.Golden
