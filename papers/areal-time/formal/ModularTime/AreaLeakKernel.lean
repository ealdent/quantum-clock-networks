import ModularTime.AreaLeakIntegral

/-! The scalar majorant for the two Cauchy kernels, integrated through
the interior saddle. Correlations only have to vanish near its center. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Leakage
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {r : ℕ → ℝ} {D : ℝ → ℝ} {e : ℕ → ℝ → ℝ} {m : ℝ}

theorem central_point {x r : ℝ} (hr : 0 < r) (hx : |x| ≤ r/2) :
    point r x ∈ Icc (1/2 : ℝ) 1 := by
  refine ⟨?_,point_le _ _⟩
  have hh : |x/r| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    linarith only [hx]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hu
  unfold point
  exact (le_sqrt (by norm_num) (by linarith only [hu])).mpr (by linarith only [hu])

def bound (D : ℝ → ℝ) (e : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  majorant s (D s) (e n s)

structure Kernels (D : ℝ → ℝ) (e : ℕ → ℝ → ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  meas : Measurable D
  cont : ContinuousAt D 1
  low : ∀ s ∈ Icc (1/2:ℝ) 1, m ≤ D s
  corr : ∀ n, Measurable (e n)
  size : ∀ n, ∀ s ∈ Icc (1/2:ℝ) 1, e n s ∈ Icc 0 (1/(4*π*s))
  vanish : ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 1) →
    Tendsto (fun n => e n (s n)) atTop (𝓝 0)

theorem Kernels.ceiling (h : Kernels D e m) (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc (1/2:ℝ) 1) :
    |bound D e n s| ≤ 1/(2*π*m) := by
  have hm := h.pos
  have hd := h.low s hs
  have hd' := hm.trans_le hd
  have hu := h.size n s hs
  have hp : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have ht := hu.1
  unfold bound majorant
  rw [abs_of_nonneg (by positivity)]
  apply le_trans (b := (1/(4*π*s)+1/(4*π*s))/(2*m))
  · exact div_le_div₀ (by positivity) (add_le_add_left hu.2 _) (by positivity)
      (by linarith only [hd])
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  linarith only [hs.1]

theorem Kernels.integral (h : Kernels D e m) (hr : Tendsto r atTop atTop)
    (hp : ∀ n, 0 < r n) :
    Tendsto (fun n => ∫ x, central (bound D e) r n x * shape (r n) x) atTop
      (𝓝 (1/(8*√π*D 1))) := by
  have hm := h.pos
  have hd := h.pos.trans_le (h.low 1 ⟨by norm_num,le_rfl⟩)
  have hs : 0 < √π := by positivity
  have he : 1/(8*√π*D 1)=(1/(8*π*D 1))*√π := by
    field_simp
    nlinarith only [sq_sqrt pi_pos.le]
  rw [he]
  refine central_limit hr ?_ (show 0 ≤ 1/(2*π*m) by positivity)
    (fun n x hx => h.ceiling n (central_point (hp n) hx)) ?_
  · intro n
    have hm₁ := h.meas
    have hm₂ := h.corr n
    unfold bound majorant
    fun_prop
  exact fun s hs' => majorant_limit (h.cont.tendsto.comp hs') hd hs' (h.vanish s hs')

end ModularTime.Gowdy.HistoryReader.Leakage
