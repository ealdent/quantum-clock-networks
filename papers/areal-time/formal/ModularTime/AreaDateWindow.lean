import ModularTime.AreaDateAffine

/-! From a physical window on the time line to the scalar trial tests. Finite
direct sums with different centers obey the same family of bounds. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open Filter
open scoped Topology
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f v : ℝ → E} {τ l r t x d s p : ℝ}

theorem scale_id (hx : x ∈ interiorBand) (ht : 0 < τ) :
    τ^2*decay (x/τ) τ ^ 2=scaleSq x*(sin x)^2 ∧
    τ^2*(decay (x/τ) τ ^ 2+(x/τ)^2)=scaleSq x := by
  have hc := cosine_pos hx
  rw [decay,div_mul_cancel₀ _ ht.ne',tan_eq_sin_div_cos,scaleSq]
  constructor
  · field_simp
  · have hp := left_pos hx
    field_simp
    linarith only [sin_sq_add_cos_sq x]

theorem Smooth.central (h : Smooth f v) (hx : x ∈ interiorBand) (ht : 0 < τ)
    (hl : l ≤ t-τ) (hr : t+τ ≤ r) (hf : f l=0) (hg : f r=0) :
    scaleSq x*power f (t-τ) (t+τ) ≤
      scaleSq x*(sin x)^2*power f l r + τ^2*power v l r := by
  have hd : x/τ*τ < π/2 := by rw [div_mul_cancel₀ _ ht.ne']; exact hx.2
  have he := h.well (div_pos hx.1 ht) ht hd hl hr hf hg
  obtain ⟨h1,h2⟩ := scale_id hx ht
  rw [← h1,← h2]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg τ)]

theorem answers [Fintype I] (u w : I → ℝ → E) (y : I → ℝ)
    (hu : ∀ i, Smooth (u i) (w i)) (ht : 0 < τ)
    (hl : ∀ i, l ≤ y i-τ) (hr : ∀ i, y i+τ ≤ r)
    (hf : ∀ i, u i l=0) (hg : ∀ i, u i r=0)
    (hn : (∑ i, power (u i) l r) ≤ 1)
    (hd : (∑ i, power (w i) l r) ≤ d^2) :
    Trial (∑ i, power (u i) (y i-τ) (y i+τ)) (τ*d) := by
  intro x hx
  have he := sum_le_sum (s:=univ) (fun i _ =>
    (hu i).central hx ht (hl i) (hr i) (hf i) (hg i))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at he
  have hp : 0 ≤ scaleSq x*(sin x)^2 := by unfold scaleSq; positivity
  rw [mul_pow τ d]
  exact he.trans (add_le_add (mul_le_of_le_one_right hp hn)
    (mul_le_mul_of_nonneg_left hd (sq_nonneg τ)))

theorem trial_limit {α : Type*} {a : Filter α} [a.NeBot] {P S : α → ℝ}
    (ht : ∀ᶠ i in a, Trial (P i) (S i)) (hp : Tendsto P a (𝓝 p))
    (hs : Tendsto S a (𝓝 s)) : Trial p s := by
  intro x hx
  exact le_of_tendsto_of_tendsto (hp.const_mul _)
    (tendsto_const_nhds.add (hs.pow 2)) (ht.mono fun _ h => h _ hx)

end ModularTime.Gowdy.HistoryReader.Date
