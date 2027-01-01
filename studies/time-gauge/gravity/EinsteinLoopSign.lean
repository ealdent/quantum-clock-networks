import EinsteinLoopMass

/-! # A uniform high-frequency sign for the ordered phase -/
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


variable (e : Catalog) {s t c : ℝ} {f : ℝ → ℂ}

theorem leading (h : Bump s t f) (hc : c ≠ 0) (g : Triad) :
    -(subtraction s t c f g 1).im * (frequencies g).sum =
      density c g * mass s t c (slow c f g) := by
  have hS := (frequencies g).ne
  have eq : subtraction s t c f g 1 * (((frequencies g).sum:ℂ)*Complex.I) =
      density c g * (mass s t c (slow c f g):ℂ) := by
    rw [subtraction,face,face,sub_zero,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero hS Complex.I_ne_zero),
      contact_diag ((slow_control h hc).bump g).regular.continuous]
  have er := congrArg Complex.re eq
  rw [← mul_assoc,Complex.mul_I_re,Complex.mul_im,Complex.ofReal_im,
    mul_zero,zero_add,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.ofReal_re,Complex.ofReal_re,← neg_mul] at er
  exact er

theorem sign_estimate (h : Bump s t f) (hc : c ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Triad,
      density c g * (mass s t c (slow c f g) - C / (frequencies g).sum) ≤
        -(term e s t c f g).im * (frequencies g).sum := by
  obtain ⟨C,hC,hb⟩ := term_estimate e h hc 1
  refine ⟨C,hC,fun g => ?_⟩
  have hS := (frequencies g).positive
  have he := mul_le_mul_of_nonneg_right ((Complex.im_le_norm _).trans (hb g)) hS.le
  rw [Complex.sub_im,mul_assoc,show C / (frequencies g).sum^(1+1:ℕ) * (frequencies g).sum =
    C / (frequencies g).sum by field_simp] at he
  linarith only [he,leading h hc g]

theorem sign_tail (h : Bump s t f) (hc : c ≠ 0) (ha : Active s t f) :
    ∃ L R : ℝ, 0 < L ∧ 1 ≤ R ∧ ∀ g : Triad, R ≤ (frequencies g).sum →
      density c g * L ≤ -(term e s t c f g).im * (frequencies g).sum := by
  let L := mass s t c (baseMode c f)/2
  have hL : 0 < L := half_pos (mass_positive h.regular.continuous hc ha)
  obtain ⟨C,_,hb⟩ := sign_estimate e h hc
  obtain ⟨r,hr,_⟩ := ha
  refine ⟨L,max 1 (C/L),hL,le_max_left _ _,fun g hg => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (density_nonneg c g)) (hb g)
  have h₁ : C / (frequencies g).sum ≤ L :=
    (div_le_iff₀ (frequencies g).positive).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ hL).mp (le_trans (le_max_right _ _) hg))
  have h₂ := mass_lower h hc (hr.1.trans hr.2).le g
  unfold L at *
  linarith

theorem sum_product (T : Triple) : T.prod ≤ T.sum^3 := by
  have hx := T.hx
  have hy := T.hy
  have hz := T.hz
  have h := T.positive
  rw [Triple.prod,pow_succ,pow_two]
  exact mul_le_mul (mul_le_mul (by unfold Triple.sum; linarith)
    (by unfold Triple.sum; linarith) hy.le h.le) (by unfold Triple.sum; linarith)
    hz.le (mul_nonneg h.le h.le)

theorem cone_density (c : ℝ) (g : Triad)
    (hV : (1/200:ℝ) * (frequencies g).sum^2 ≤ |V g|) :
    (hubble c^6 / 10000) * (frequencies g).sum ≤ density c g := by
  have hS := (frequencies g).positive
  have hP := prod_pos (frequencies g)
  rw [density_eq]
  calc
    _ = 4*hubble c^6*((1/200:ℝ)*(frequencies g).sum^2)^2 / (frequencies g).sum^3 := by
      field_simp
      ring
    _ ≤ _ := by gcongr; exact sum_product _

#print axioms leading
#print axioms sign_tail
#print axioms cone_density
end ADM.Quantum.HJ.TensorCubic.Loop
