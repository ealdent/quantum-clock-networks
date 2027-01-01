import HJInverse

/-! # Inverse of a tensor mode width at fixed scale factor

At a positive scale factor and positive frequency, each nonzero
signed expansion parameter realizes every upper half-plane width
for a unique admissible cubic datum.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 620000

def modeArg (c a k : ℝ) := 4*k/(|c| * a)

def modeWidth (c a k : ℝ) (d : ℂ) : ℂ := ((c*a^3/8:ℝ):ℂ) * y d (modeArg c a k)

def fit (c a k : ℝ) (K : ℂ) : ℂ := inverseData (modeArg c a k) (K / ((c*a^3/8:ℝ):ℂ))

variable {c a k : ℝ} {K d : ℂ}

theorem modeArg_pos (hc : c ≠ 0) (ha : 0 < a) (hk : 0 < k) : 0 < modeArg c a k := by
  unfold modeArg
  positivity

theorem modeWidth_pos (hc : c ≠ 0) (ha : 0 < a) (hk : 0 < k) (d : ℂ) :
    0 < (modeWidth c a k d).im ↔ 0 < c*d.im := by
  rw [modeWidth, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    show c*a^3/8 * (y d (modeArg c a k)).im =
      c * (y d (modeArg c a k)).im * (a^3/8) by ring,
    mul_pos_iff_of_pos_right (by positivity : 0 < a^3/8), y_sign (modeArg_pos hc ha hk)]

theorem fit_iff (hc : c ≠ 0) (ha : 0 < a) (hk : 0 < k) (hK : 0 < K.im) :
    modeWidth c a k d = K ↔ d = fit c a k K := by
  have hn : c*a^3/8 ≠ 0 := by positivity
  have hw : (K / ((c*a^3/8:ℝ):ℂ)).im ≠ 0 := by
    rw [Complex.div_ofReal_im]
    exact div_ne_zero hK.ne' hn
  rw [modeWidth, mul_comm, ← eq_div_iff (Complex.ofReal_ne_zero.mpr hn),
    y_eq_iff (modeArg_pos hc ha hk) hw]
  rfl

theorem fit_exact (hc : c ≠ 0) (ha : 0 < a) (hk : 0 < k) (hK : 0 < K.im) :
    modeWidth c a k (fit c a k K) = K := (fit_iff hc ha hk hK).mpr rfl

theorem fit_sign (hc : c ≠ 0) (ha : 0 < a) (hk : 0 < k) (hK : 0 < K.im) :
    0 < c*(fit c a k K).im :=
  (modeWidth_pos hc ha hk _).mp (by rw [fit_exact hc ha hk hK]; exact hK)

theorem fit_unique (hc : c ≠ 0) (ha : 0 < a) (hk : 0 < k) (hK : 0 < K.im) :
    ∃! d : ℂ, 0 < c*d.im ∧ modeWidth c a k d = K :=
  ⟨fit c a k K, ⟨fit_sign hc ha hk hK, fit_exact hc ha hk hK⟩,
    fun _ h => (fit_iff hc ha hk hK).mp h.2⟩

#print axioms modeArg_pos
#print axioms modeWidth_pos
#print axioms fit_iff
#print axioms fit_exact
#print axioms fit_sign
#print axioms fit_unique
end ADM.Quantum.HJ.Riccati
