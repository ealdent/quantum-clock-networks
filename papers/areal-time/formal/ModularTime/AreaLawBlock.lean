import ModularTime.AreaLawProjection

/-! A tagged decision with any finite set of answers. The pointwise norms of the
input spectrum and the accepted polynomial suffice for the affinity bound. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {m q : ℕ} {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E]

abbrev Stack (I E : Type*) [Fintype I] [NormedAddCommGroup E] := PiLp 2 (fun _ : I => E)

def columns (y : I → ℤ) (v : I → Fin m → E) (t : ℝ) : Stack I E :=
  WithLp.toLp 2 fun i => series (y i) (v i) t

def selected (q : ℕ) (y : I → ℤ) (v : I → Fin m → E) (j : Fin q) : Stack I E :=
  WithLp.toLp 2 fun i => kept q (y i) (v i) j

def hits (q : ℕ) (y : I → ℤ) (v : I → Fin m → E) :=
  ∑ i, accepted q (y i) (v i)

theorem columns_cont (y : I → ℤ) (v : I → Fin m → E) :
    Continuous (columns y v) :=
  (PiLp.continuous_toLp 2 (fun _ : I => E)).comp (continuous_pi fun i => series_cont (y i) (v i))

theorem component (y : I → ℤ) (v : I → Fin m → E) (q : ℕ) (i : I) (t : ℝ) :
    series 0 (selected q y v) t i = series 0 (kept q (y i) (v i)) t := by
  change PiLp.proj (𝕜:=ℂ) 2 (fun _ : I => E) i (series 0 (selected q y v) t) = _
  simp only [series,map_sum]
  exact sum_congr rfl fun j _ => rfl

omit [InnerProductSpace ℂ E] in
theorem selected_power (y : I → ℤ) (v : I → Fin m → E) (q : ℕ) :
    (∑ k, ‖selected q y v k‖^2) = hits q y v := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [sum_comm,hits]
  exact sum_congr rfl fun i _ => kept_sum _ _ _

theorem columns_inner (y : I → ℤ) (v : I → Fin m → E) (q : ℕ) :
    (∫ t, ⟪series 0 (selected q y v) t,columns y v t⟫_ℂ ∂circle) = (hits q y v : ℂ) := by
  simp only [PiLp.inner_apply,component]
  change (∫ t, ∑ i, ⟪series 0 (kept q (y i) (v i)) t,series (y i) (v i) t⟫_ℂ ∂circle) = _
  rw [integral_finset_sum _ (fun i _ =>
    circle_int ((series_cont _ _).inner (series_cont _ _))),hits,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => kept_inner (v i) q (y i)

theorem affinity (y : I → ℤ) (v : I → Fin m → E) (q : ℕ) :
    hits q y v ≤ ∫ t, ‖series 0 (selected q y v) t‖*‖columns y v t‖ ∂circle := by
  have h (t : ℝ) := norm_inner_le_norm (𝕜:=ℂ)
    (series 0 (selected q y v) t) (columns y v t)
  have hg := (series_cont 0 (selected q y v)).inner (𝕜:=ℂ) (columns_cont y v)
  have hh := integral_mono (circle_int hg.norm)
    (circle_int ((series_cont _ _).norm.mul (columns_cont y v).norm)) h
  apply le_trans _ ((norm_integral_le_integral_norm _).trans hh)
  rw [columns_inner,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

end ModularTime.Gowdy.HistoryReader.Angles
