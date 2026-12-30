import EinsteinLoopSlow

/-! # Vacuum-loop normalization and the exact real part -/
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


def drive (e : Catalog) (c : ℝ) (f : ℝ → ℂ) (g : Triad) (r : ℝ) := f r * sourceRate g e c r

/-- The positive ordered pairing, including the two circular orientations.
For a skew generator, the second Dyson coefficient has the opposite sign. -/
def term (e : Catalog) (s t c : ℝ) (f : ℝ → ℂ) (g : Triad) : ℂ :=
  2 * ordered s t (drive e c f g) (drive e c f g)

def total (e : Catalog) (s t c : ℝ) (f : ℝ → ℂ) (K : Finset Site) :=
  ∑ g ∈ cutoff e K, term e s t c f g.val

def prefactor (c : ℝ) (g : Triad) :=
  Complex.I * V g * multiplier c (frequencies g) * (frequencies g).prod

def density (c : ℝ) (g : Triad) := 2 * ‖prefactor c g‖^2

def subtraction (s t c : ℝ) (f : ℝ → ℂ) (g : Triad) (n : ℕ) :=
  (density c g:ℂ) * face s t c (frequencies g).sum (slow c f g) (slow c f g) n

variable (e : Catalog) {s t c : ℝ} {f : ℝ → ℂ}

theorem prod_pos (T : Triple) : 0 < T.prod := mul_pos (mul_pos T.hx T.hy) T.hz

theorem density_eq (c : ℝ) (g : Triad) :
    density c g = 4 * hubble c ^ 6 * |V g|^2 / (frequencies g).prod := by
  have hp := prod_pos (frequencies g)
  rw [density,prefactor,norm_mul,mul_pow,norm_mul,mul_pow,norm_mul,mul_pow,Complex.norm_I,
    multiplier_sq,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hp]
  field_simp
  ring

theorem density_nonneg (c : ℝ) (g : Triad) : 0 ≤ density c g := by unfold density; positivity

theorem drive_cont (hf : Continuous f) (hc : c ≠ 0) (g : Triad) :
    Continuous (drive e c f g) := hf.mul (rate_continuous _ _ hc)

theorem drive_eq (hc : c ≠ 0) (f : ℝ → ℂ) (g : Triad) :
    drive e c f g = fun r => prefactor c g *
      modulate c (frequencies g).sum (slow c f g) r := by
  funext r
  rw [drive,sourceRate_eq _ _ hc,prefactor,mul_assoc _ ((frequencies g).prod:ℂ),
    expand hc,raise]
  ring

theorem term_eq (hc : c ≠ 0) (s t : ℝ) (f : ℝ → ℂ) (g : Triad) :
    term e s t c f g = (density c g:ℂ) *
      pair s t c (frequencies g).sum (slow c f g) (slow c f g) := by
  rw [term,drive_eq _ hc,ordered_scale,pair,density,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_assoc]

theorem term_orient (s t c : ℝ) (f : ℝ → ℂ) (g : Triad) :
    term e s t c f (Burst.orient e g).val = term e s t c f g := by
  have eq : drive e c f (Burst.orient e g).val = drive e c f g := by
    funext r
    rw [drive,orient_rate,drive]
  rw [term,eq,term]

theorem term_re (h : Bump s t f) (hc : c ≠ 0) (g : Triad) :
    (term e s t c f g).re = ‖transition s t c f g‖^2 := by
  rw [term,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,
    ordered_re s t (drive_cont e h.regular.continuous hc g),primitive]
  unfold drive
  rw [integrated_source h hc g e]

theorem real_limit (h : Bump s t f) (hc : c ≠ 0) (u : ℝ) :
    Tendsto (fun K => (total e s t c f K).re) atTop (𝓝 (‖Window.pulse e s t c u f‖^2 / 2)) := by
  rw [Bump.norm_sq e u h hc,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [total,Complex.re_sum,term_re e h hc]
  exact (h.summable hc e).hasSum.comp (cutoff_tendsto e)

#print axioms density_eq
#print axioms term_eq
#print axioms term_re
#print axioms real_limit
end ADM.Quantum.HJ.TensorCubic.Loop
