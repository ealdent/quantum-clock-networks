import ClockFlow.AngularMoments

/-! A perturbation that rewards every selected distance. Its
maximum and total squared size have different growth in the number
of distances. -/
noncomputable section
namespace ClockFlow.Quadrature
open Real Distance Finset Sustained
variable {q : ℝ} {m i j : ℕ}

variable {s : Finset ℕ}

def mix (q : ℝ) (s : Finset ℕ) := ∑ j ∈ s, feature q j

structure Sample (q : ℝ) (m : ℕ) (s : Finset ℕ) : Prop where
  pos : 0 < q
  small : q < 1
  indices : ∀ i ∈ s, 0 < i ∧ 4*i ≤ m

namespace Sample
variable (D : Sample q m s)
include D

theorem gap : 0 < 1-q^2 := by nlinarith [D.pos,D.small]

theorem zero : expect q m (mix q s) = 0 := by
  rw [mix,map_sum]
  exact sum_eq_zero (fun i u => centered q (by have w := D.indices i u; omega))

theorem cap {x : ℝ} (h : |x| ≤ 1) : |mix q s x| ≤ 2*(s.card:ℝ) := by
  rw [mix,sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _j ∈ s, (2:ℝ))
  · apply sum_le_sum
    intro j _
    rw [feature,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
    apply (abs_sub _ _).trans
    rw [abs_of_pos (pow_pos D.pos _)]
    linarith [bounded h (2*j),pow_le_one₀ D.pos.le D.small.le (n := 2*j)]
  simp [mul_comm]

theorem interval (a : i ∈ s) (b : j ∈ s) (h : i ≤ j) :
    expect q m (feature q j*feature q i) ∈ Set.Icc (0:ℝ) ((q^2)^(j-i)/2) := by
  have g := D.indices j b
  have l := D.indices i a
  rw [covariance q h (by omega),← pow_mul]
  have u := pow_le_pow_of_le_one D.pos.le D.small.le
    (show 2*(j-i) ≤ 2*(j+i) by omega)
  exact ⟨by linarith,by linarith [pow_pos D.pos (2*(j+i))]⟩

theorem gain (a : i ∈ s) :
    (1-q^2)/4 ≤ expect q m (mix q s * wave i^2) := by
  have g := D.indices i a
  rw [doubled _ _ _ _ D.zero,mix,sum_mul,map_sum]
  have u : ∀ j ∈ s, 0 ≤ expect q m (feature q j * feature q i) := by
    intro j b
    rcases le_total i j with t|t
    · exact (D.interval a b t).1
    rw [mul_comm]
    exact (D.interval b a t).1
  have v := single_le_sum u a
  rw [covariance q le_rfl (by omega),Nat.sub_self,mul_zero,pow_zero] at v
  linarith [pow_le_pow_of_le_one D.pos.le D.small.le (show 2 ≤ 2*(i+i) by omega)]

theorem series (r : Finset ℕ) (f : ℕ → ℕ) (a : Set.InjOn f ↑r) :
    ∑ i ∈ r, (q^2)^(f i) ≤ 1/(1-q^2) := by
  obtain ⟨n,h⟩ := exists_nat_subset_range (r.image f)
  rw [← sum_image (f := fun i => (q^2)^i) a]
  apply (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans
  rw [le_div_iff₀ D.gap]
  linarith [geom_sum_mul (q^2) n,pow_nonneg (sq_nonneg q) n]

theorem row (a : i ∈ s) :
    ∑ j ∈ s, expect q m (feature q j * feature q i) ≤ 1/(1-q^2) := by
  rw [← sum_filter_add_sum_filter_not s (fun j => j ≤ i)]
  have p : Set.InjOn (fun j => i-j) ↑(s.filter (fun j => j ≤ i)) := by
    intro j u k v e
    have g := (mem_filter.mp u).2
    have h := (mem_filter.mp v).2
    dsimp only at e
    omega
  have r : Set.InjOn (fun j => j-i) ↑(s.filter (fun j => ¬j ≤ i)) := by
    intro j u k v e
    have g := (mem_filter.mp u).2
    have h := (mem_filter.mp v).2
    dsimp only at e
    omega
  have b := D.series _ _ p
  have c := D.series _ _ r
  apply le_trans (b := (∑ j ∈ s with j ≤ i, (q^2)^(i-j)/2)+
    ∑ j ∈ s with ¬j ≤ i, (q^2)^(j-i)/2)
  · apply add_le_add
    · apply sum_le_sum
      intro j u
      obtain ⟨x,y⟩ := mem_filter.mp u
      rw [mul_comm]
      exact (D.interval x a y).2
    apply sum_le_sum
    intro j u
    obtain ⟨x,y⟩ := mem_filter.mp u
    exact (D.interval a x (le_of_not_ge y)).2
  rw [← sum_div,← sum_div]
  linarith

theorem variance : expect q m (mix q s ^ 2) ≤ s.card/(1-q^2) := by
  rw [pow_two,mix,mul_sum,map_sum]
  simp_rw [sum_mul,map_sum]
  apply (sum_le_sum (fun j h => D.row h)).trans
  simp [div_eq_mul_inv]

end Sample
end ClockFlow.Quadrature
