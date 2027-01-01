import EinsteinLoopExpansion

/-! # Global and cone scales, including arbitrarily soft legs -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t c : ℝ} {f : ℝ → ℂ}

theorem e₁_pos (T : Triple) : 0 < e₁ T :=
  add_pos (add_pos (inv_pos.mpr T.hx) (inv_pos.mpr T.hy)) (inv_pos.mpr T.hz)

theorem e₁_lower (T : Triple) : 1 ≤ e₁ T * T.sum := by
  have hx := T.hx
  have hy := T.hy
  have hz := T.hz
  calc
    _ = T.x⁻¹ * T.x := (inv_mul_cancel₀ hx.ne').symm
    _ ≤ e₁ T * T.sum := by
      refine mul_le_mul ?_ ?_ hx.le (e₁_pos T).le
      · unfold e₁
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
      · unfold Triple.sum; linarith

theorem e₂_pos (T : Triple) : 0 < e₂ T := by
  have hx := T.hx
  have hy := T.hy
  have hz := T.hz
  unfold e₂
  positivity

theorem e₃_pos (T : Triple) : 0 < e₃ T := by
  have hx := T.hx
  have hy := T.hy
  have hz := T.hz
  unfold e₃
  positivity

theorem e₃_sum (T : Triple) : e₃ T * T.sum = e₂ T := by
  have hx := T.hx
  have hy := T.hy
  have hz := T.hz
  unfold e₂ e₃ Triple.sum
  field_simp
  ring

theorem triad_e (g : Triad) :
    let T := frequencies g
    e₃ T ≤ e₁ T ∧ e₂ T ≤ e₁ T ∧ e₁ T ≤ 3 := by
  intro T
  have hx := inv_le_one_of_one_le₀ (show 1 ≤ T.x from TensorForm.K_ge_one (idx g.a 0))
  have hy := inv_le_one_of_one_le₀ (show 1 ≤ T.y from TensorForm.K_ge_one (idx g.b 0))
  have hz := inv_le_one_of_one_le₀ (show 1 ≤ T.z from TensorForm.K_ge_one (idx g.d 0))
  have ux := inv_pos.mpr T.hx
  have uy := inv_pos.mpr T.hy
  have uz := inv_pos.mpr T.hz
  have A := mul_le_of_le_one_right ux.le hy
  have B := mul_le_of_le_one_right uy.le hz
  have C := mul_le_of_le_one_right uz.le hx
  have D := mul_le_of_le_one_right (mul_nonneg ux.le uy.le) hz
  unfold e₃ e₂ e₁
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Active.raise' (ha : Active s t f) (c : ℝ) : Active s t (raise c f) := by
  obtain ⟨r,hr,hne⟩ := ha
  exact ⟨r,hr,mul_ne_zero hne (Complex.ofReal_ne_zero.mpr (size_pos c r).ne')⟩

theorem Active.ptime' (ha : Active s t f) (hc : c ≠ 0) : Active s t (ptime c f) := by
  obtain ⟨r,hr,hne⟩ := ha
  exact ⟨r,hr,mul_ne_zero (point_ne hc (size_pos c r)) hne⟩

theorem odd_scale (j : ℕ) (h : Bump s t f) (hr : ∀ r, conj (f r) = f r) (hc : c ≠ 0)
    (ha : Active s t f) :
    ∃ A B R : ℝ, 0 < A ∧ 0 < B ∧
      (∀ g, |oddPair j s t c (slow c f g) (slow c f g)| ≤ B * e₁ (frequencies g)) ∧
      (∀ g, R ≤ (frequencies g).sum →
         A * e₁ (frequencies g) ≤ oddPair j s t c (slow c f g) (slow c f g)) := by
  let u := raise c f
  let v := ptime c u
  let w := ptime c v
  let U := (↑(j+j+1:ℕ):ℝ) * mass s t c (jet c u j)
  let V := (↑(j+j+1:ℕ):ℝ) * mass s t c (jet c v j)
  let W := (↑(j+j+1:ℕ):ℝ) * mass s t c (jet c w j)
  let Z := cross j s t c (ptime c w) u
  have hu : Bump s t u := h.raise c
  have hv : Bump s t v := path_mul hu hc
  have hw : Bump s t w := path_mul hv hc
  have au : Active s t u := ha.raise' c
  have av : Active s t v := au.ptime' hc
  have aw : Active s t w := av.ptime' hc
  have hU : 0 < U := mul_pos (by positivity) (mass_jet_pos hu au hc j)
  have hV : 0 < V := mul_pos (by positivity) (mass_jet_pos hv av hc j)
  have hW : 0 < W := mul_pos (by positivity) (mass_jet_pos hw aw hc j)
  have eq (g : Triad) :
      let T := frequencies g
      oddPair j s t c (slow c f g) (slow c f g) =
      e₁ T * W + e₁ T * e₂ T * V + e₂ T * e₃ T * U + e₃ T * Z :=
    odd_slow j h hr hc g
  refine ⟨W/2,W+3*V+3*U+|Z|,|Z|/(W/2),by positivity,by positivity,?_,?_⟩
  · intro g
    let T := frequencies g
    obtain ⟨h₁,h₂,h₃⟩ := triad_e g
    have hA := e₁_pos T
    have hB := e₂_pos T
    have hC := e₃_pos T
    have hD : e₂ T ≤ 3 := h₂.trans h₃
    have hE : e₃ T ≤ 3 := h₁.trans h₃
    rw [eq,add_mul,add_mul,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_pos (by change 0 < e₁ T*W + e₁ T*e₂ T*V + e₂ T*e₃ T*U; positivity)]
      refine add_le_add (add_le_add (mul_comm _ _).le ?_) ?_
      · rw [mul_comm (3 * V),← mul_assoc _ 3 V]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hA.le) hV.le
      · rw [mul_comm (3 * U),← mul_assoc _ 3 U]
        exact mul_le_mul_of_nonneg_right (mul_le_mul h₂ hE hC.le hA.le) hU.le
    · rw [abs_mul,abs_of_pos hC,mul_comm |Z|]
      exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  · intro g hg
    let T := frequencies g
    have hA := e₁_pos T
    have hB := e₂_pos T
    have hC := e₃_pos T
    have hl : |Z| ≤ T.sum * (W/2) := (div_le_iff₀ (by positivity)).mp hg
    have hm : -(e₃ T * Z) ≤ e₁ T * (W/2) := by
      rw [← mul_neg]
      calc
        _ ≤ e₃ T * (T.sum * (W/2)) :=
          mul_le_mul_of_nonneg_left ((neg_le_abs Z).trans hl) hC.le
        _ ≤ _ := by
          rw [← mul_assoc,e₃_sum]
          exact mul_le_mul_of_nonneg_right (triad_e g).2.1 (by positivity)
    rw [eq]
    linarith only [hm,mul_pos (mul_pos hA hB) hV,mul_pos (mul_pos hB hC) hU]

theorem fifth_scale (h : Bump s t f) (hr : ∀ r, conj (f r) = f r) (hc : c ≠ 0)
    (ha : Active s t f) :
    ∃ A B R : ℝ, 0 < A ∧ 0 < B ∧
      (∀ g, |fifth s t c (slow c f g) (slow c f g)| ≤ B * e₁ (frequencies g)) ∧
      (∀ g, R ≤ (frequencies g).sum →
         A * e₁ (frequencies g) ≤ fifth s t c (slow c f g) (slow c f g)) := by
  simpa only [oddPair_two] using odd_scale 2 h hr hc ha

#print axioms e₁_lower
#print axioms odd_scale
#print axioms e₃_sum
#print axioms fifth_scale
end ADM.Quantum.HJ.TensorCubic.Loop
