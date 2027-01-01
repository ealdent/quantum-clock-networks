import GowdyArealReductionEvolution
import SplitArealOrbit

/-! # Canonical data of the axial vacuum family at the unit-area slice -/
noncomputable section
namespace ADM.Split.Areal
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped ContDiff
open SplitADM Repeat
open AxialData (Longitudinal)
open Gowdy (Field)
variable {p t : ℝ} {a : R}

open Gowdy (halfPlane)
variable {φ γ ψ η : Field}

open Gowdy.ArealReduction
open Gowdy.ArealLabel (pCos pSin)
open Gowdy.AxialTrace (data)

def originalData (p t : ℝ) (a : R) : Gowdy.Cauchy.Data :=
  data (start p t) ((profile_smooth p a).of_le (by simp))

def launch (p t : ℝ) (a : R) (φ γ : Field) : Gowdy.ArealReduction.Chart :=
  ⟨Real.log (scale p t),piAt (orient p t) (scale p t) φ γ 1,
    normalize (orient p t) (scale p t) 1 (originalData p t a)⟩

theorem launch_development (h : Evolved p t a φ γ) :
    Gowdy.Cauchy.Development (originalData p t a) (1/scale p t) (2*Real.log (start p t)) φ γ := by
  rw [one_div]
  exact h

theorem launch_realizes (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ) :
    Realizes (orient p t) (scale p t) 1 (launch p t a φ γ) φ γ :=
  chart_of_trace (launch_development h) (orient_sq _ _) (scale_pos hp ht) one_pos

theorem launch_shell (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ) :
    Shell (launch p t a φ γ) :=
  admissible (launch_realizes hp ht h) (orient_sq _ _) (scale_pos hp ht) one_pos

theorem launch_label (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ) (i : ℕ) :
    oscillators (launch p t a φ γ).data i =
      Gowdy.OrbitPack.label (orient p t * Real.sqrt (scale p t))
        (pCos (start p t) (selected p t φ) i) (pSin (start p t) (selected p t φ) i) := by
  have hc := normalized_read (launch_development h).trace (scale_pos hp ht)
    one_pos (orient p t) i
  rw [one_div,← show start p t = (scale p t)⁻¹ from rfl,originalData,
    Gowdy.ArealLabel.initial (start_pos hp ht)] at hc
  rw [selected_eq hp ht h]
  refine hc.trans ?_
  simp only [convertLabel,Gowdy.ArealLabel.label,Gowdy.OrbitPack.label,mul_zero]

theorem launch_variation (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ)
    (v : Gowdy.ArealReduction.Chart) (hv : v.data.Circle) :
    HasDerivAt (fun b => ham (orient p t) 1 ((launch p t a φ γ).along v b))
      (ratePair (orient p t) (scale p t) 1 φ γ v) 0 :=
  realized_variation (launch_realizes hp ht h) (orient_sq _ _) (scale_pos hp ht)
    one_pos v hv

#print axioms launch_development
#print axioms launch_realizes
#print axioms launch_shell
#print axioms launch_label
#print axioms launch_variation

end ADM.Split.Areal
