import SliceFluxPlain
import SliceWeylTetrad

/-! # Proper-time graphs and physical normalization in the background tetrad -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open HJ.Flow

def conformal (c : ℝ) (τ : R) : R :=
  ⟨fun x => DeSitter.eta c (eval x τ),by
    simp only [DeSitter.eta]
    by_cases he : hubble c = 0
    · simp only [if_pos he]
      exact smooth τ
    simp only [if_neg he]
    exact contDiff_const.div (contDiff_const.mul
      (contDiff_const.mul (smooth τ)).exp) (fun _ => mul_ne_zero he (size_pos _ _).ne'),
    fun i x => congrArg (DeSitter.eta c) (periodic τ i x)⟩

theorem conformal_eval (c : ℝ) (τ : R) (x : Point) :
    eval x (conformal c τ) = DeSitter.eta c (eval x τ) := rfl

def gain (c ħ : ℝ) (τ : R) : R :=
  ⟨fun x => Tidal.scale c ħ (eval x τ),
    contDiff_const.div (contDiff_const.mul
      ((contDiff_const.mul (smooth τ)).exp.pow 3))
        (fun _ => mul_ne_zero two_ne_zero (pow_ne_zero _ (size_pos _ _).ne')),
    fun i x => congrArg (Tidal.scale c ħ) (periodic τ i x)⟩

theorem gain_eval (c ħ : ℝ) (τ : R) (x : Point) :
    eval x (gain c ħ τ) = Tidal.scale c ħ (eval x τ) := rfl

theorem gain_pos (c : ℝ) {ħ : ℝ} (hh : 0 < ħ) (τ : R) (x : Point) :
    0 < eval x (gain c ħ τ) :=
  div_pos (Real.sqrt_pos.mpr hh) (mul_pos zero_lt_two (pow_pos (size_pos c _) _))

theorem slope_eta (c : ℝ) (τ : R) (x : Point) (i : I) :
    eval x (chart.d i (conformal c τ)) =
      eval x (chart.d i τ) / size c (eval x τ) := by
  have he := hasDerivAt_axis i (conformal c τ) x 0
  have hd := hasDerivAt_axis i τ x 0
  simp only [_root_.zero_smul,add_zero,conformal_eval] at he hd
  rw [he.unique ((DeSitter.eta_deriv c _).comp 0 hd),_root_.zero_smul,add_zero]
  ring

#print axioms conformal_eval
#print axioms gain_eval
#print axioms gain_pos
#print axioms slope_eta

end ADM.Slice.GraphFlux
