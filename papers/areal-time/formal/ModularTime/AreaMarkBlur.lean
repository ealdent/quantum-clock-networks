import ModularTime.AreaMarkFejer

/-! Price of multiplying the final Gram entries by a triangular
window, at an arbitrary original radius including zero. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Real Finset MeasureTheory Read
set_option maxHeartbeats 1250000

def arcPrice (a t : ℝ) : ℝ := a + 4*Grid.arcSquare t/a

theorem arc_price (a t : ℝ) (ha : 0 < a) : arcPrice a t ≤ price a t := by
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Grid.arc_square_le t) (by norm_num)) ha.le)

theorem mean_price {a θ s : ℝ} {f : ℝ → ℝ}
    (ha : allowed a θ) (hs : 0 < s) (hf : Continuous f)
    (hp : ∀ x, 0 ≤ f x) (hv : (∫ t, t^2*f t ∂circle) ≤ s^2*(∫ t, f t ∂circle)) :
    (∫ t, arcPrice (a+2*s) (θ+t)*f t ∂circle) ≤
      (price a θ+4*s)*(∫ t, f t ∂circle) := by
  have hpos : 0 < a+2*s := by rcases ha with ha|⟨rfl,_⟩ <;> linarith
  have hc : Continuous (fun t => arcPrice (a+2*s) (θ+t)) := by
    unfold arcPrice Grid.arcSquare
    fun_prop
  have h1 : Integrable (fun t => (price a θ+2*s)*f t) circle := (circle_int hf).const_mul _
  have h2 : Integrable (fun t => t^2*f t) circle := circle_int (by fun_prop)
  have h : (∫ t, arcPrice (a+2*s) (θ+t)*f t ∂circle) ≤
      ∫ t, (price a θ+2*s)*f t + 2/s*(t^2*f t) ∂circle := by
    refine integral_mono (circle_int (hc.mul hf)) (h1.add (h2.const_mul _)) ?_
    intro t
    have hh := (arc_price _ _ hpos).trans (price_add ha (.inl (by positivity : 0 < 2*s))
      (u:=t))
    apply (mul_le_mul_of_nonneg_right hh (hp t)).trans
    unfold price
    apply le_of_eq
    ring
  rw [integral_add h1 (h2.const_mul _),integral_const_mul,integral_const_mul] at h
  apply h.trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2/s))).trans
  apply le_of_eq
  field_simp
  ring

theorem fejer_price {a θ : ℝ} (ha : allowed a θ) (n : ℕ) [NeZero n] :
    (∫ t, arcPrice (a+2*blur n) (θ+t)*fejer n t ∂circle) ≤
      (price a θ+4*blur n)*n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hs : 0 < blur n := by unfold blur; positivity
  rw [← fejer_mass n]
  apply mean_price ha hs (fejer_cont n) (fun t => (fejer_bound n t).1)
  rw [fejer_mass,blur,sq_sqrt (by positivity)]
  apply (fejer_second n).trans
  apply le_of_eq
  field_simp

end ModularTime.Gowdy.HistoryReader.Marks
