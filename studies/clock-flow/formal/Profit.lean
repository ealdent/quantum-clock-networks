import ClockFlow.Envelope

/-! A dual certificate for the simultaneous experiment. Vertex and edge
penalties remain valid for every trial vector, including perturbed ones. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Complex
variable {P : Type*} [Fintype P] {r : P → ℝ} {S : Matrix P P ℝ}

def profit (r : P → ℝ) (S : Matrix P P ℝ) (x : P → ℂ) : ℝ :=
  (∑ i, r i*(2*(x i).re-sq (x i))) +
  ∑ i, ∑ j, r i*r j*(S i j * wedge (x i) (x j))

def vertexFee (r : P → ℝ) (x : P → ℂ) (i : P) :=
  2*r i*(|(x i).re| - (x i).re)

def edgeFee (r : P → ℝ) (S : Matrix P P ℝ) (x : P → ℂ) (i j : P) :=
  r i*r j*(|wedge (x i) (x j)| - S i j*wedge (x i) (x j))

omit [Fintype P] in
theorem vertex_nonneg (h : Safe r) (x : P → ℂ) (i : P) :
    0 ≤ vertexFee r x i :=
  mul_nonneg (mul_nonneg zero_le_two (h.positive _).le) (sub_nonneg.mpr (le_abs_self _))

omit [Fintype P] in
theorem edge_nonneg (h : Safe r) (s : Census.Signs S) (x : P → ℂ) (i j : P) :
    0 ≤ edgeFee r S x i j := by
  apply mul_nonneg (mul_nonneg (h.positive _).le (h.positive _).le)
  apply sub_nonneg.mpr
  by_cases e : i = j
  · subst j; simp [s.diag, wedge_self]
  rcases s.values i j e with a | a
  · rw [a, one_mul]; exact le_abs_self _
  · rw [a, neg_one_mul]; exact neg_le_abs _

theorem fees (h : Safe r) (S : Matrix P P ℝ) (x : P → ℂ) :
    (∑ i, vertexFee r x i) + (∑ i, ∑ j, edgeFee r S x i j) ≤
      limit r univ - profit r S x := by
  have b := envelope_bound h (fun i => north (x i)) (fun i => north_side (x i)) univ 1
  have e : (∑ i, vertexFee r x i) + (∑ i, ∑ j, edgeFee r S x i j) + profit r S x =
      envelope r (fun i => north (x i)) univ 1 := by
    unfold profit envelope
    rw [add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp only [vertexFee,dot,north_re,north_sq,one_re,one_im]
      ring
    · apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [north_wedge]
      unfold edgeFee
      ring
  rw [le_sub_iff_add_le, e]
  simpa only [sq,one_re,one_im,one_pow,zero_pow (by decide : 2 ≠ 0),add_zero,mul_one] using b

theorem vertex_bound (h : Safe r) (s : Census.Signs S) (x : P → ℂ) (i : P) :
    vertexFee r x i ≤ limit r univ - profit r S x :=
  (single_le_sum (fun i _ => vertex_nonneg h x i) (mem_univ i)).trans <|
    (le_add_of_nonneg_right (sum_nonneg fun j _ => sum_nonneg
      fun k _ => edge_nonneg h s x j k)).trans (fees h S x)

theorem edge_bound (h : Safe r) (s : Census.Signs S) (x : P → ℂ) (i j : P) :
    edgeFee r S x i j ≤ limit r univ - profit r S x := by
  have a := single_le_sum (fun k _ => edge_nonneg h s x i k) (mem_univ j)
  have b := single_le_sum (fun k _ => sum_nonneg (s := univ) fun m _ =>
    edge_nonneg h s x k m) (mem_univ i)
  exact (a.trans b).trans ((le_add_of_nonneg_left
    (sum_nonneg fun k _ => vertex_nonneg h x k)).trans (fees h S x))

theorem profit_le (h : Safe r) (s : Census.Signs S) (x : P → ℂ) :
    profit r S x ≤ limit r univ := by
  apply sub_nonneg.mp
  exact (add_nonneg (sum_nonneg fun i _ => vertex_nonneg h x i)
    (sum_nonneg fun i _ => sum_nonneg fun j _ => edge_nonneg h s x i j)).trans (fees h S x)

end ClockFlow.Envelope
