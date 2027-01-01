import SplitArealReadMode

/-! # Unknown area from an occupied physical harmonic on an exact vacuum development -/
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

/-- One prepared projected state per amplitude. The apparatus chooses a harmonic
and a compact parameter window. Its dials need neither the true final area nor
the precise size or spatial phase of that harmonic. -/
theorem local_clock (hp : p ≠ 0) (ht : t ≠ 0) (ha : Longitudinal a)
    (hv : ∃ x y, eval x a ≠ eval y a) (h : Evolved p t a φ γ) :
    let s : Time := ⟨start p t,start_pos hp ht⟩
    let X := pCos s.val (selected p t φ)
    let Y := pSin s.val (selected p t φ)
    ∃ i : ℕ, ∃ hρ : 0 < radius X Y i, ∀ T : Time, ∃ lo hi : Time,
      lo < T ∧ T < hi ∧
      let K := rectangle (radius X Y i/2) (2*radius X Y i) lo.val hi.val
      ∃ (hK : IsCompact K) (d : Design i s K), ∀ δ : ℝ, 0 < δ →
        ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ t' ∈ Set.Icc lo hi,
          let z : Gowdy.Single.Point := (⟨radius X Y i,hρ⟩,t')
          (∀ x : ℝ, (report s z).2 = area p t φ γ (t'.val,x)) ∧
          fault d hK (report s) δ X Y r (lengthFor r) z ≤ C / Real.sqrt r := by
  intro s X Y
  have hu : ContDiff ℝ 1 (selected p t φ) := by
    rw [selected_eq hp ht h]
    exact (profile_smooth p a).of_le (by simp)
  have pu : Function.Periodic (selected p t φ) (2*Real.pi) := by
    rw [selected_eq hp ht h]
    exact profile_periodic p a
  obtain ⟨i,hρ⟩ := occupied s.property hu.continuous pu
    (by rw [selected_eq hp ht h]; exact profile_ne hp ha hv)
  change 0 < radius X Y i at hρ
  obtain ⟨B,_,hB⟩ := bounded s.property hu pu
  refine ⟨i,hρ,?_⟩
  intro T
  obtain ⟨lo,hi,hlo,hhi,k⟩ := Gowdy.LocalRead.clock i s T
  obtain ⟨hK,d,hδ⟩ := k (M:=2*radius X Y i) (half_pos hρ)
  refine ⟨lo,hi,hlo,hhi,hK,d,?_⟩
  intro δ hpos
  obtain ⟨C,hC,hd⟩ := hδ B δ hpos
  refine ⟨C,hC,?_⟩
  intro r hr t' ht' z
  exact ⟨fun x => area_report hp ht φ γ x z,
    hd hr hB z ⟨⟨(half_lt_self hρ).le,by change radius X Y i ≤ 2*radius X Y i; linarith⟩,
      ht'⟩ rfl⟩

#print axioms local_clock

end ADM.Split.Areal
