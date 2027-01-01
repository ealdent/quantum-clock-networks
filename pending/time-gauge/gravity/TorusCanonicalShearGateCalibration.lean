import TorusCanonicalShearGateGraph
import TorusCanonicalSurfaceExchange

/-! # One fixed tidal phase comparator for any chosen nonzero mode -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
namespace Regraph
open TorusSpace ADM.Slice.GraphFlux ADM.Slice.Tidal
open Quantum.LatticeTT (freq)
open Surface (Source Trial)


def quadrature {T : R} (h : Spacelike T) (m : Label) : Surface.Trial where
  test := ⟨T,h,ADM.Slice.GraphFlux.gate T (ADM.Slice.GraphFlux.wave T (m,true))⟩
  reference := T
  admissible := h
  index := (m,false)

def period (m : Label) : ℝ := (freq m.val.1)⁻¹

theorem gain_eq (m : Label) (d : ℝ) : freq m.val.1*(period m*d) = d := by
  rw [period,← mul_assoc,mul_inv_cancel₀ (LatticeTT.freq_pos m.property).ne',one_mul]

theorem sweep (T : R) (m : Label) (d : ℝ) :
    avg (ADM.Slice.GraphFlux.dot (ADM.Slice.GraphFlux.gate T (ADM.Slice.GraphFlux.wave T (m,true)))
      (ADM.Slice.GraphFlux.wave (later T (period m*d)) (m,false))) = -2 * Real.sin d := by
  simp_rw [← density_gate]
  change flux T _ _ = _
  rw [flux_sym,← ADM.Slice.GraphFlux.test_apply,wave_cos,gain_eq,map_sub,map_smul,map_smul,
    test_apply,test_apply,wave_flux,wave_flux]
  simp
  ring

def response (d : ℝ) := (1+Real.sin (Real.sin d))/2

theorem quadrature_yes {T : R} (h : Spacelike T) (m : Label) (d : ℝ)
    {x : Fock.Space} (hx : ‖x‖ = 1) :
    let b := move (quadrature h m) (period m*d)
    chance b.admissible x b.index b.test.T b.test.F (-(1/4)) = response d := by
  dsimp only
  rw [chance_eq (move (quadrature h m) (period m*d)).test.space _ hx]
  simp only [quadrature,move,slide,sweep,response]
  ring_nf

theorem quadrature_phase {T : R} (h : Spacelike T) (m : Label) (d : ℝ) :
    (move (quadrature h m) (period m*d)).phase (-(1/4)) =
      ADM.Gowdy.Weyl.phase (-Real.sin d) := by
  simp only [Surface.Trial.phase,quadrature,move,slide,sweep,ADM.Gowdy.Weyl.phase]
  congr 3
  ring

private theorem half_bound {d : ℝ} (h : |d| ≤ 1/4) :
    |Real.sin d/2| ≤ 1/4 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [show |Real.sin d| ≤ |d| from Real.abs_sin_le_abs,h]

theorem sin_gap {d e : ℝ} (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) :
    7/8 * |d-e| ≤ |Real.sin d - Real.sin e| := by
  have hh {x : ℝ} (hx : |x| ≤ 1/4) : |x/2| ≤ 1/4 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hx]
  have hu := response_gap (hh hd) (hh he)
  rw [click,click,one_mul,one_mul,show 2*(d/2)=d by ring,show 2*(e/2)=e by ring,
    ← sub_div,← sub_div,add_sub_add_left_eq_sub,abs_div,abs_div] at hu
  norm_num at hu
  linarith only [hu]

theorem gap {d e : ℝ} (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) :
    3/8 * |d-e| ≤ |response d - response e| := by
  have hu := response_gap (half_bound hd) (half_bound he)
  rw [click,click,one_mul,one_mul,show 2*(Real.sin d/2)=Real.sin d by ring,
    show 2*(Real.sin e/2)=Real.sin e by ring,← sub_div,abs_div] at hu
  norm_num at hu
  unfold response
  linarith only [hu,sin_gap hd he,abs_nonneg (d-e)]

#print axioms quadrature_yes
#print axioms quadrature_phase
#print axioms gap
end Regraph
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
