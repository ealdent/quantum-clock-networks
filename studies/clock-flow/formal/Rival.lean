import ClockFlow.RivalMoves

/-! An extremal nontransitive orientation is one edge reversal or
one vertex switch away from a total order. The source is held fixed. -/
noncomputable section
namespace ClockFlow.Envelope
open Complex
variable {P : Type*} [Fintype P] [DecidableEq P]
    {r : P → ℝ} {S : Matrix P P ℝ} {x : P → ℂ}

def Cyclic (S : Matrix P P ℝ) :=
  ∃ i j k, S i j = 1 ∧ S j k = 1 ∧ S k i = 1

def Rival (r : P → ℝ) (S : Matrix P P ℝ) (x : P → ℂ) : Prop :=
  ∀ (T : Matrix P P ℝ), Census.Signs T → Cyclic T → ∀ y, profit r T y ≤ profit r S x

theorem ordered_of_acyclic (s : Census.Signs S) (a : ¬Cyclic S) :
    ∃ l, Line (kernel S) I l := by
  apply Census.line_of_bulk s I_ne_zero
  apply (Census.exact_iff s).mpr
  exact fun i j k p q m => a ⟨i,j,k,p,q,m⟩

theorem rival_real (h : Safe r) (s : Census.Signs S) (v : Responds r S x)
    (best : Rival r S x) (i : P) (bad : Cyclic (switch S i)) : 1 ≤ (x i).re := by
  have a := best _ (switch_signs s i) bad (reflect (x + Pi.single i (-2)) i)
  rw [switch_move s, bump v s, observed v] at a
  norm_num [sq] at a
  by_contra! e
  have f := mul_lt_mul_of_pos_left e (h.positive i)
  linarith

theorem rival_edge (h : Safe r) (s : Census.Signs S) (v : Responds r S x)
    (best : Rival r S x) {i j : P} (ij : S i j = 1) (pos : 1 ≤ (x i).re)
    (bad : Cyclic (flip S i j)) : 0 < wedge (x i) (x j) := by
  have ne : i ≠ j := by rintro rfl; rw [s.diag] at ij; norm_num at ij
  let u := -I * (r i : ℂ)
  have a := best _ (flip_signs s i j) bad (x + Pi.single j u)
  rw [flip_move s ij, bump v s, observed v] at a
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne ne, add_zero] at a
  have wz : wedge (x i) (x j + u) = wedge (x i) (x j) - r i * (x i).re := by
    simp [wedge, u]
    ring
  have su : sq u = r i ^ 2 := by simp [sq,u]
  rw [wz, su] at a
  by_contra! e
  have p := mul_pos (h.positive i) (h.positive j)
  have f := mul_nonpos_of_nonneg_of_nonpos p.le e
  have g := mul_le_mul_of_nonneg_left pos (mul_pos p (h.positive i)).le
  linarith [mul_pos p (h.positive i)]

/-- Repair means changing a mathematical sign table. It is not a physical
trajectory and need not be an available intervention. -/
theorem rival_repair (h : Safe r) (s : Census.Signs S) (v : Responds r S x)
    (cyc : Cyclic S) (best : Rival r S x) :
    (∃ i, ¬Cyclic (switch S i)) ∨
    (∃ i j, S i j = 1 ∧ ¬Cyclic (flip S i j)) := by
  by_cases vertex : ∃ i, ¬Cyclic (switch S i)
  · exact Or.inl vertex
  push Not at vertex
  by_cases edge : ∃ i j, S i j = 1 ∧ ¬Cyclic (flip S i j)
  · exact Or.inr edge
  push Not at edge
  have pos := fun i => rival_real h s v best i (vertex i)
  have lt (i j : P) (ij : S i j = 1) :
      (x i).im/(x i).re < (x j).im/(x j).re := by
    have w := rival_edge h s v best ij (pos i) (edge i j ij)
    rw [div_lt_div_iff₀ (by linarith [pos i] : 0 < (x i).re)
      (by linarith [pos j] : 0 < (x j).re)]
    unfold wedge at w
    linarith
  obtain ⟨i,j,k,a,b,d⟩ := cyc
  exact False.elim (lt_asymm (lt i j a) (lt_trans (lt j k b) (lt k i d)))

theorem rival_shape (h : Safe r) (s : Census.Signs S) (v : Responds r S x)
    (cyc : Cyclic S) (best : Rival r S x) :
    (∃ i l, Line (kernel (switch S i)) I l) ∨
    (∃ i j l, S i j = 1 ∧ Line (kernel (flip S i j)) I l) := by
  rcases rival_repair h s v cyc best with ⟨i,hi⟩ | ⟨i,j,hij,a⟩
  · exact Or.inl ⟨i,ordered_of_acyclic (switch_signs s i) hi⟩
  obtain ⟨l,hl⟩ := ordered_of_acyclic (flip_signs s i j) a
  exact Or.inr ⟨i,j,l,hij,hl⟩

end ClockFlow.Envelope
