import Formal.ClockPortPolyReduce

/-!
A two-level law yields explicit calibration and sign statistics at the same lag. They depend only on the quadratic overlap and the cubic skew polynomial.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (qubit binary weights vector)
open ShellSign (Allowed)
open ToneRead (spin)
open PortPoly (Lab Wins Witness overlap skew)
open scoped Matrix ComplexConjugate Real
open BinarySign (mat)
open Filter Topology
variable {p t a u v : ℝ} {I Z : Type} [Fintype I] [Fintype Z]
variable {d : I → ℝ} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}

def gain (t : ℝ) := 1-Real.cos t
def factor (t : ℝ) := 2*Real.sin t*gain t/Real.sqrt 3

theorem gains (h : t ∈ Set.Ioo (0:ℝ) π) : 0 < gain t ∧ 0 < factor t := by
  have a : 0 < gain t := by
    apply sub_pos.mpr
    simpa using Real.strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc (0:ℝ) π from
      ⟨le_rfl,Real.pi_pos.le⟩) (show t ∈ Set.Icc (0:ℝ) π from ⟨h.1.le,h.2.le⟩) h.1
  exact ⟨a,div_pos (mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)) a)
    (by positivity)⟩

theorem wave (p t : ℝ) : OddLag.wave (weights p) binary t =
    (1-(p:ℂ)) + (p:ℂ) * spin t := by
  have h : spin 0 = 1 := by simp [spin,rotation]
  simp [OddLag.wave,Fin.sum_univ_two,binary,weights,h]

theorem length (p t : ℝ) :
    Complex.normSq (OddLag.wave (weights p) binary t) = 1-2*gain t*overlap p := by
  rw [wave,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.one_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.add_im,Complex.sub_im,(ToneRead.components t).1,(ToneRead.components t).2,
    gain,PortPoly.overlap]
  linear_combination p^2 * Real.sin_sq_add_cos_sq t

theorem angle (p t : ℝ) :
    (OddPower.triangle (weights p) binary 1 1 t).im =
      2*Real.sin t*gain t*skew p := by
  rw [OddPower.triangle,wave,wave,one_mul,show ((1:ℝ)+1)*t = t+t by ring,ToneRead.add]
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.one_re,
    Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,Complex.sub_im,
    Complex.conj_im,Complex.conj_re,(ToneRead.components t).1,(ToneRead.components t).2,
    gain,PortPoly.skew,PortPoly.overlap]
  linear_combination (-2*(1-p)*p^2*Real.sin t) * Real.sin_sq_add_cos_sq t

end ClockNetwork.PortRead
