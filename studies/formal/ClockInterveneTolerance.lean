import Formal.ClockIntervenePrices

/-! A noise-tolerant decision procedure for an arbitrary array of four
agreement rates, even without a promise of product compatibility. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset

def allowance (z w : ℂ) (d : ℝ) : ℂ :=
  ⟨trim (d-|z.re|) w.re,trim (d-|z.im|) w.im⟩

def possible (p : Profile) (d : ℝ) :=
  |(sumPart p).re| ≤ d ∧ |(sumPart p).im| ≤ d ∧
  ‖allowance (sumPart p) (diffPart p) d‖ ≤ 1/4

theorem both_signs (x y z d : ℝ) :
    (|x+y-z| ≤ d ∧ |x-y-z| ≤ d) ↔ |x-z| ≤ d - |y| := by
  rcases le_total 0 y with a|a
  · rw [abs_of_nonneg a]
    simp only [abs_le]
    constructor
    · intro h
      constructor <;> linarith
    intro h
    constructor <;> constructor <;> linarith
  rw [abs_of_nonpos a]
  simp only [abs_le]
  constructor
  · intro h
    constructor <;> linarith
  intro h
  constructor <;> constructor <;> linarith

theorem intervals (p : Profile) (v : ℂ) (d : ℝ) :
    (∀ a b, |p a b - prediction 0 v a b| ≤ d) ↔
      |(diffPart p).re - v.re| ≤ d - |(sumPart p).re| ∧
      |(diffPart p).im - v.im| ≤ d - |(sumPart p).im| := by
  have a : |p false false - prediction 0 v false false| =
      |(diffPart p).re + (sumPart p).re - v.re| := by
    simp only [sumPart,diffPart,prediction,zero_re]
    congr 1
    ring
  have b : |p true true - prediction 0 v true true| =
      |(diffPart p).re - (sumPart p).re - v.re| := by
    simp only [sumPart,diffPart,prediction,zero_re]
    congr 1
    ring
  have c : |p true false - prediction 0 v true false| =
      |(diffPart p).im + (sumPart p).im - v.im| := by
    simp only [sumPart,diffPart,prediction,zero_im]
    congr 1
    ring
  have e : |p false true - prediction 0 v false true| =
      |(diffPart p).im - (sumPart p).im - v.im| := by
    rw [← abs_neg]
    simp only [sumPart,diffPart,prediction,zero_im]
    congr 1
    ring
  rw [← both_signs,← both_signs,← a,← b,← c,← e]
  constructor
  · intro h
    exact ⟨⟨h _ _,h _ _⟩,⟨h _ _,h _ _⟩⟩
  rintro ⟨⟨h,k⟩,⟨m,n⟩⟩ x y
  cases x <;> cases y <;> assumption

theorem arbitrary_noise (p : Profile) (d : ℝ) :
    (∃ ρ, State ρ ∧ Independent ρ ∧ Invariant whole ρ ∧
      ∀ a b, |p a b - rates ρ a b| ≤ d) ↔ possible p d := by
  constructor
  · rintro ⟨ρ,s,m,u,t⟩
    obtain ⟨k,h⟩ := stationary_disk s m u
    let v := diffPart (rates ρ)
    have g : prediction 0 v = rates ρ := by rw [← k]; exact encode _
    rw [← g] at t
    obtain ⟨a,b⟩ := (intervals p v d).mp t
    refine ⟨by linarith [abs_nonneg ((diffPart p).re-v.re)],
      by linarith [abs_nonneg ((diffPart p).im-v.im)],le_trans ?_ h⟩
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_apply,normSq_apply]
    have x := sq_le_sq.mpr (smallest a)
    have y := sq_le_sq.mpr (smallest b)
    simp only [allowance]
    dsimp [v] at x y
    nlinarith
  rintro ⟨a,b,c⟩
  let v := allowance (sumPart p) (diffPart p) d
  have k : disk 0 v := ⟨rfl,c⟩
  obtain ⟨s,t,_,e,f⟩ := product_example (disk_product k)
  refine ⟨_,s,t,product_fixed k,?_⟩
  rw [four_rates s,e,f,intervals]
  exact ⟨trim_gap _ (sub_nonneg.mpr a),trim_gap _ (sub_nonneg.mpr b)⟩

end ClockNetwork.Intervene.PairTest
