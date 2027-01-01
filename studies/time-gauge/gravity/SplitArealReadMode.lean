import SplitArealOrbit
import GowdyLocalRead
import GowdyOrbitClockHistory

/-! # A nonconstant longitudinal slice supplies a usable wave -/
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

open Gowdy.Weyl (Time)
open Gowdy.ArealLabel (pCos pSin bounded)
open Gowdy.OrbitMeter (radius)
open Gowdy.LocalCode (Design rectangle)
open Gowdy.LocalRead (fault report)
open Gowdy.Single.Design (lengthFor)

theorem occupied {u : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hu : Continuous u)
    (pu : Function.Periodic u (2*Real.pi)) (hv : ∃ x y, u x ≠ u y) :
    ∃ i : ℕ, 0 < radius (pCos s u) (pSin s u) i := by
  obtain ⟨x,y,hxy⟩ := hv
  by_contra! h
  have hz (i : ℕ) : (Gowdy.Cauchy.coordinates u).1 i = 0 ∧
      (Gowdy.Cauchy.coordinates u).2 i = 0 := by
    have e := Real.sqrt_eq_zero'.mp (le_antisymm (h i) (Real.sqrt_nonneg _))
    have hk := (Real.sqrt_pos.mpr (mul_pos hs (Gowdy.UV.freq_pos i))).ne'
    have h₁ : pCos s u i = 0 := by nlinarith [sq_nonneg (pSin s u i)]
    have h₂ : pSin s u i = 0 := by nlinarith [sq_nonneg (pCos s u i)]
    exact ⟨(div_eq_zero_iff.mp h₁).resolve_right hk,(div_eq_zero_iff.mp h₂).resolve_right hk⟩
  have hr : Gowdy.OrbitFourier.Rotates u u (y-x) := by
    intro i
    simp [(hz i).1,(hz i).2]
  have hh := Gowdy.OrbitFourier.recover hu pu hu pu hr x
  rw [show x+(y-x)=y by ring, sub_self, add_zero] at hh
  exact hxy hh

theorem area_report (hp : p ≠ 0) (ht : t ≠ 0) (φ γ : Field) (x : ℝ)
    (z : Gowdy.Single.Point) :
    (report ⟨start p t,start_pos hp ht⟩ z).2 = area p t φ γ (z.2.val,x) := by
  symm
  apply (time_of_area hp ht φ γ z.2.property x _).mpr
  exact (mul_div_cancel₀ _ (start_pos hp ht).ne').symm

#print axioms occupied
#print axioms area_report

end ADM.Split.Areal
