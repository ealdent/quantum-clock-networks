import ModularTime.AreaLawGram

/-! A weighted spectral test gives a bound for every list and every interval
decision. No common prior normalization is required. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {m q : ℕ} {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {a b g : ℝ → ℝ}

theorem weighted (ha : Continuous a) (hb : Continuous b)
    (hg : Continuous g) (hp : ∀ t, 0 < g t) :
    2*(∫ t, a t*b t ∂circle) ≤
    (∫ t, (g t)⁻¹ * a t^2 ∂circle) + (∫ t, g t * b t^2 ∂circle) := by
  have hc := (hg.inv₀ fun t => (hp t).ne').mul (ha.pow 2)
  have hd := hg.mul (hb.pow 2)
  rw [← integral_const_mul,← integral_add (circle_int hc) (circle_int hd)]
  apply integral_mono ((circle_int (ha.mul hb)).const_mul _)
    (circle_int (hc.add hd))
  intro t
  change 2*(a t*b t) ≤ (g t)⁻¹*a t^2+g t*b t^2
  have h := hp t
  field_simp
  linarith only [sq_nonneg (a t-g t*b t)]

def majorizes (q : ℕ) (g : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : Prop :=
  ∀ p : Fin q → E, (∫ t, (g t)⁻¹ * ‖series 0 p t‖^2 ∂circle) ≤ ∑ i, ‖p i‖^2

theorem decision_test (y : I → ℤ) (v : I → Fin m → E)
    (hg : Continuous g) (hp : ∀ t, 0 < g t) (ht : majorizes q g (Stack I E)) :
    hits q y v ≤ ∫ t, g t * ‖columns y v t‖^2 ∂circle := by
  have h := weighted (series_cont 0 (selected q y v)).norm (columns_cont y v).norm hg hp
  have hb := ht (selected q y v)
  rw [selected_power] at hb
  linarith only [h,hb,affinity y v q]

theorem success_bound (y : I → ℤ) (v : I → Fin m → E) {r : ℝ}
    (hm : (∑ i, ∑ j, ‖v i j‖^2)=1)
    (hg : Continuous g) (hp : ∀ t, 0 < r+g t)
    (ht : majorizes q (fun t => r+g t) (Stack I E)) :
    hits q y v - (∫ t, g t*‖columns y v t‖^2 ∂circle) ≤ r := by
  have h := decision_test y v (continuous_const.add hg) hp ht
  have hi := (columns_cont y v).norm.pow 2
  simp only [add_mul] at h
  rw [integral_add ((circle_int hi).const_mul _) (circle_int (hg.mul hi)),
    integral_const_mul,mean_law,hm,mul_one] at h
  exact sub_le_iff_le_add.mpr h

end ModularTime.Gowdy.HistoryReader.Angles
