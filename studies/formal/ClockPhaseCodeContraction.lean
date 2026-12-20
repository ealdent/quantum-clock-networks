import Formal.ClockPhaseCodeCertified

/-!
Apply the real inverse criterion to both trigonometric rows.
The residual is evaluated before the inverse is applied. This
form permits the independent integer verification.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial
variable {p t : ℝ}
open Matrix
namespace Certificate

open WindowCert
variable {r v : J → ℝ} {B M : Matrix J J ℝ} {q s δ : ℝ}

theorem contraction (h : 0 < p) (u : Function.Injective r) (g : ∀ i, 1000 < r i)
    (b : rows B s) (b' : 0 ≤ s) (c : rows (1-B*M) q) (c' : 0 ≤ q)
    (d : 0 ≤ δ) (e : ∀ i j, |M i j - system r i j| ≤ δ)
    (l : q + s*(745*δ) < 1)
    (f : ∀ i, (‖B *ᵥ (rhs p - M *ᵥ v)‖ + s*(745*δ)*‖v‖)/(1-(q+s*(745*δ))) < v i) :
    ∃ R : Rule levels 1 (Option J), Fintype.card (Option J) = 746 ∧
      Function.Injective R.time ∧ R.time none = 0 ∧ R.prob none = p ∧
      ∀ i, R.time (some i) = -r i ∧ R.time (some i) < -1000 := by
  have x : B *ᵥ rhs p + (1-B*M) *ᵥ v - v = B *ᵥ (rhs p - M *ᵥ v) := by
    rw [sub_mulVec,one_mulVec,mulVec_sub,mulVec_mulVec]
    abel
  have j := robust (b:=rhs p) (v:=v) (l:=0) b b' c c' d e (by simpa only [size,Nat.cast_ofNat] using l)
  simp only [size,Nat.cast_ofNat,zero_add,x] at j
  obtain ⟨w,z,k⟩ := j f
  exact realization z h k u g

end Certificate

end ClockNetwork.PhaseCode
