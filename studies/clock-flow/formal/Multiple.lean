import ClockFlow.Perturbation

/-! No finite list, however sparse, identifies the best sustained
price by its own optimum. The improvement has order one over the
number of tests for every list. -/
noncomputable section
namespace ClockFlow.Quadrature
open Real Distance Finset Sustained
variable {q : ℝ} {m i j : ℕ}

variable {s : Finset ℕ}

def law (q : ℝ) (m : ℕ) (s : Finset ℕ) (P : ℝ → ℝ) := expect q m (weight q s * P)

namespace Sample
variable (D : Sample q m s)
include D

theorem stronger (a : i ∈ s) (h : 2*q^(m+1) < 1-q)
    {P : ℝ → ℝ} (u : P ∈ poly i) (z : P (pole q) = wave i (pole q)) :
    expect q m (wave i^2)+bonus q s ≤ law q m s (P^2) := by
  let f := P-wave i
  have l := (D.indices _ a).2
  have e : expect q m (wave i*f) = 0 := by
    have t : f ∈ poly i := (poly i).sub_mem u (Submodule.subset_span ⟨i,le_rfl,rfl⟩)
    rw [evaluation D.pos (by omega) t,show f (pole q) = 0 by unfold f; rw [Pi.sub_apply,z,sub_self],mul_zero]
  let c := wave i^2+(2:ℝ) • (wave i*f)+level q s • (mix q s*wave i^2)-
    (2*level q s^2) • (mix q s^2)
  have b : expect q m c ≤ law q m s (P^2) := by
    apply monotone D.pos D.small h
    intro x hx
    have v := payment (u := f x) (bounded hx i) (D.low ⟨i,a⟩ hx)
    have w : wave i x+f x = P x := by unfold f; rw [Pi.sub_apply,add_sub_cancel]
    rw [w] at v
    simp only [c,weight,Pi.sub_apply,Pi.add_apply,Pi.one_apply,Pi.smul_apply,
      Pi.mul_apply,Pi.pow_apply,smul_eq_mul]
    linarith only [v]
  apply le_trans _ b
  unfold c
  simp only [map_sub,map_add,map_smul,smul_eq_mul,e]
  linarith only [D.improve a]

theorem gain_factor (a : i ∈ s) (h : 2*q^(m+1) < 1-q)
    {P : ℝ → ℝ} (u : P ∈ poly i) (z : P (pole q) = wave i (pole q)) :
    (1+bonus q s)*((1+q^(2*i))/2) ≤ law q m s (P^2) := by
  have l := (D.indices _ a).2
  have b := D.stronger a h u z
  rw [square q (by omega)] at b
  have e := D.gap
  have k : 0 ≤ bonus q s := by unfold bonus; positivity
  linarith [mul_le_of_le_one_right k (pow_le_one₀ D.pos.le D.small.le (n := 2*i))]

end Sample

theorem any_list (p : 0 < q) (r : q < 1) (a : s.Nonempty) (w : ∀ j ∈ s, 0 < j) :
    ∃ m, 0 < bonus q s ∧ law q m s 1 = 1 ∧
      (∀ P, (∀ x : ℝ, |x| ≤ 1 → 0 ≤ P x) → 0 ≤ law q m s P) ∧
      ∀ i ∈ s, ∀ P ∈ poly i, P (pole q) = wave i (pole q) →
        (1+bonus q s)*((1+q^(2*i))/2) ≤ law q m s (P^2) := by
  obtain ⟨m,u,h⟩ := many (show |q| < 1 by rwa [abs_of_pos p]) (4*s.max' a)
  have D : Sample q m s := ⟨p,r,fun i b => ⟨w i b,by have k := le_max' s i b; omega⟩⟩
  have g := D.gap
  have v : 0 < s.card := card_pos.mpr a
  refine ⟨m,by unfold bonus; positivity,?_,?_,fun _ z _ b t => D.gain_factor z h b t⟩
  · rw [law,mul_one,D.normalized]
  intro P z
  rw [law,← map_zero (expect q m)]
  apply monotone p r h
  intro x hx
  exact mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1/2) (D.regular a hx)) (z x hx)

end ClockFlow.Quadrature
