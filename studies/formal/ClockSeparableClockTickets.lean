import Formal.ClockSeparableClockTwirl

/-!
The same randomization leaves both detected amplitudes
and the entire diagonal invariant. The reader receives
only the mixed state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}

theorem constant_sum {K : Type} [Fintype K] [Nonempty K] (y : ℝ) :
    ∑ k : K, uniform K k * y = y := by rw [← sum_mul,(fair K).2,one_mul]

theorem constant_sum_complex {K : Type} [Fintype K] [Nonempty K] (y : ℂ) :
    ∑ k : K, (uniform K k:ℂ) * y = y := by
  rw [← sum_mul,← Complex.ofReal_sum,(fair K).2,Complex.ofReal_one,one_mul]

theorem product_state (h : weight a = 1) (g : weight b = 1) :
    Separable (twirl a b) :=
  ⟨Key,inferInstance,uniform Key,left a,right b,(fair Key).1,(fair Key).2,
    fun x => (reversible a b x).1.trans h, fun x => (reversible a b x).2.trans g,rfl⟩

theorem diagonal (a b : Site → ℂ) (i j : Site) :
    twirl a b (i,j) (i,j) = (Complex.normSq (a i) * Complex.normSq (b j) : ℂ) := by
  have d : ∀ x, ray (ticket a b x) (i,j) (i,j) =
      (Complex.normSq (a i) * Complex.normSq (b j) : ℂ) := by
    intro x
    change ticket a b x (i,j) * conj (ticket a b x (i,j)) = _
    rw [Complex.mul_conj]
    simp [ticket,Apparatus.product,left,right,Complex.normSq_eq_norm_sq,modulus,mul_pow]
  simp only [twirl,density,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,d]
  exact constant_sum_complex _

theorem sound (r : ℝ) (a b : Site → ℂ) :
    Fits r (twirl a b) (weight (a*b)) (amplitude (a*b)) := by
  have h := waves r (uniform Key) (ticket a b)
  have e (x) : code (ticket a b x) = a*b := unchanged a b x
  have k : tones (uniform Key) (ticket a b) = amplitude (a*b) := by
    funext j
    simp only [tones,e,constant_sum_complex]
  rw [k,mass] at h
  simpa only [e,constant_sum] using h

end ClockNetwork.SeparableClock
