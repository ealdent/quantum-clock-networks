import ClockFlow.Attainment

/-! Two local moves in the variational problem. Reversing one comparison
and reversing all comparisons at a vertex have different costs. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset
variable {P : Type*} [DecidableEq P] {S : Matrix P P ℝ}

def flip (S : Matrix P P ℝ) (i j : P) : Matrix P P ℝ :=
  Matrix.of fun a b => if (a=i ∧ b=j) ∨ (a=j ∧ b=i) then -S a b else S a b

def switch (S : Matrix P P ℝ) (i : P) : Matrix P P ℝ :=
  Matrix.of fun a b => if a=i ∨ b=i then -S a b else S a b

def reflect (x : P → ℂ) (i : P) := fun j => if j=i then -x j else x j

theorem flip_signs (s : Census.Signs S) (i j : P) : Census.Signs (flip S i j) := by
  constructor
  · intro a; simp [flip,s.diag]
  · intro a b
    simp only [flip,Matrix.of_apply,s.skew a b]
    split <;> split <;> grind
  · intro a b ne
    simp only [flip,Matrix.of_apply]
    have := s.values a b ne
    split <;> grind

theorem switch_signs (s : Census.Signs S) (i : P) : Census.Signs (switch S i) := by
  constructor
  · intro a; simp [switch,s.diag]
  · intro a b
    simp only [switch,Matrix.of_apply,s.skew a b]
    split <;> split <;> grind
  · intro a b ne
    simp only [switch,Matrix.of_apply]
    have := s.values a b ne
    split <;> grind

variable [Fintype P] {r : P → ℝ}

theorem switch_move (s : Census.Signs S) (i : P) (x : P → ℂ) :
    profit r (switch S i) (reflect x i) = profit r S x - 4*r i*(x i).re := by
  have edge : ∀ j k, switch S i j k * wedge (reflect x i j) (reflect x i k) =
      S j k*wedge (x j) (x k) := by
    intro j k
    by_cases a : j=i <;> by_cases b : k=i <;> simp [reflect,switch,a,b,s.diag,wedge] <;> ring
  unfold profit
  simp only [edge]
  have h : ∑ j, r j*(2*(reflect x i j).re - sq (reflect x i j)) =
      (∑ j, r j*(2*(x j).re - sq (x j))) - 4*r i*(x i).re := by
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← sum_sub_distrib, sum_eq_single i]
    · simp [reflect,sq]
      ring
    · intro j _ ne; simp [reflect,ne]
    · simp
  rw [h]
  ring

theorem flip_move (s : Census.Signs S) {i j : P} (hij : S i j = 1) (x : P → ℂ) :
    profit r (flip S i j) x = profit r S x - 4*r i*r j*wedge (x i) (x j) := by
  have ne : i ≠ j := by rintro rfl; rw [s.diag] at hij; norm_num at hij
  let diff (a b : P) := r a * r b * (S a b * wedge (x a) (x b)) -
    r a * r b * (flip S i j a b * wedge (x a) (x b))
  have e : ∑ a, ∑ b, diff a b = 4*r i*r j*wedge (x i) (x j) := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)]
    have rem : ∑ a ∈ (univ.erase i).erase j, ∑ b, diff a b = 0 := by
      apply sum_eq_zero
      intro a ha
      have d := (mem_erase.mp ha).1
      have f := (mem_erase.mp (mem_erase.mp ha).2).1
      simp [diff,flip,d,f]
    rw [rem, add_zero]
    have a : (∑ b, diff i b) = 2*r i*r j*wedge (x i) (x j) := by
      rw [sum_eq_single j]
      · simp [diff,flip,hij]; ring
      · intro b _ bne; simp [diff,flip,bne,ne]
      · simp
    have b : (∑ b, diff j b) = 2*r i*r j*wedge (x i) (x j) := by
      rw [sum_eq_single i]
      · simp [diff,flip,s.skew j i,hij,wedge_swap (x j)]
        ring
      · intro b _ bne; simp [diff,flip,bne,ne.symm]
      · simp
    rw [a,b]
    ring
  unfold diff at e
  simp only [sum_sub_distrib] at e
  unfold profit
  linarith

end ClockFlow.Envelope
