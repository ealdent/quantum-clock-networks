import ClockFlow.WinningClock

/-! Simultaneous strict improvement at any finite list, including
the initial overlap and the sandwich between the two probabilities. -/
noncomputable section
namespace ClockFlow.Quadrature
open Real Distance Finset Sustained
variable {q : ℝ} {m i j : ℕ}

variable {s : Finset ℕ} {a : ℝ}

theorem baseline (p : 0 < a) (r : a < 1) (h : 0 < q) (i : ℕ) :
    Prediction.tail a q i = ((1-a)/a * (2*(q^i)^2/(1+(q^i)^2))) /
      (1 + (1-a)/a * (2*(q^i)^2/(1+(q^i)^2))) := by
  have t := sub_pos.mpr r
  have w : 0 < 2-a := by linarith
  rw [Prediction.tail]
  field_simp
  ring

theorem better (p : 0 < a) (r : a < 1) (h : 0 < q) (v : 0 < bonus q s) (i : ℕ) :
    Prediction.tail a q i < ((1-a)/a*rate q s i)/(1+(1-a)/a*rate q s i) := by
  have t := sub_pos.mpr r
  have g : 2*(q^i)^2/(1+(q^i)^2) < rate q s i := by
    rw [rate]
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith [mul_pos v (pow_pos (pow_pos h i) 2)]
  have w := mul_lt_mul_of_pos_left g (div_pos t p)
  have z : 0 < rate q s i := lt_trans (by positivity) g
  rw [baseline p r h,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem finite_rival (p : 0 < a) (r : a < 1) (h : 0 < q) (u : q < 1) (b : s.Nonempty)
    (w : ∀ j ∈ s, 0 < j) :
    ∃ m, let C := (1-a)/a
         let x := packet q C m s 1
         (clock q m).IsSymmetric ∧ clock q m (ground m) = pole q • ground m ∧
         ‖ground m‖^2 = 1 ∧ inner ℝ (ground m) x = 1 ∧ ‖x‖^2 = 1/a ∧
         ∀ i ∈ s, (∀ j ≤ i, far q C m s i ((clock q m ^ j) x) = 0) ∧
           Prediction.tail a q i < C*rate q s i/(1+C*rate q s i) ∧
           C*rate q s i/(1+C*rate q s i) ≤ ‖far q C m s i (ground m)‖^2 := by
  obtain ⟨m,v,l⟩ := many (show |q| < 1 by rwa [abs_of_pos h]) (4*s.max' b)
  have D : Sample q m s := ⟨h,u,fun i z => ⟨w i z,by have k := le_max' s i z; omega⟩⟩
  have g := D.gap
  have z : 0 < s.card := card_pos.mpr b
  have e := div_pos (sub_pos.mpr r) p
  refine ⟨m,hermitian _ _,stationary _ _,unit _,overlap _ _ _ _,?_,fun i c =>
    ⟨fun _ t => separate _ _ _ _ t,better p r h (by unfold bonus; positivity) i,
    D.win l e c⟩⟩
  rw [D.source_size l b e]
  field_simp
  ring

end ClockFlow.Quadrature
