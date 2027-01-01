import TorusDefectClosure
import TorusDefectMeter

/-! # Vacuum and charged chart packets give no interference for regular measurements -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (End)
open AntiWick.Infinite.Packet.Chart (canonical)
variable {ψ φ : ℝ → ↥neutral} {A : ℝ → End} {d d' : TorusAtlas.State}
  {e : ScaleTT.Frame} {σ : TorusQuantum.Width}

/-- Frequencies, widths and measurement protocols may vary, subject to regularity.
The separating charge is determined by the classical data. -/
theorem off_diagonal (hA : ∀ j, Regular j A)
    (hd : Ball s u.t d) (hd' : Ball s u.t d')
    (hp : Localized (canonical b ρ d.2.1 d.2.2) ψ)
    (hq : Localized (canonical e σ d'.2.1 d'.2.2) φ)
    (hn : u.charge d ≠ u.charge d') :
    Tendsto (fun h => ⟪ψ h,A h (φ h)⟫_ℂ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt funext hn)
  exact (hA j).decouple hp.unit hq.unit (escaped_chart hd hp j) (escaped_chart hd' hq j) hj

theorem vacuum_selection (hA : ∀ j, Regular j A)
    (hd : Ball s u.t d) (hd' : Ball s u.t d')
    (hp : Localized (canonical b ρ d.2.1 d.2.2) ψ)
    (hq : Localized (canonical e σ d'.2.1 d'.2.2) φ)
    (hv : LatticeExact.Vacuum c (u.z d) (u.W d))
    (hw : ¬ LatticeExact.Vacuum c (u.z d') (u.W d')) :
    Tendsto (fun h => ⟪ψ h,A h (φ h)⟫_ℂ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply off_diagonal hA hd hd' hp hq
  intro he
  exact hw ((u.vacuum_iff hd').mpr (he ▸ (u.vacuum_iff hd).mp hv))

#print axioms off_diagonal
#print axioms vacuum_selection

end ADM.Quantum.TorusAtlas.Clip.Defect
