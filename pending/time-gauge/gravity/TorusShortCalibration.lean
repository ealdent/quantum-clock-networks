import TorusShortReference

/-! # Two reusable detectors, an inverse on a full half-period and a single-copy limit -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open TorusRead (balanced_unit Ramp)
open AntiWick.Infinite.Packet (vacuum_localized)
variable {A : Family} {α : Labels} {L K κ ν : ℝ} {q : ℝ → ↥neutral}

structure Calibrated (A : Family) (κ s ν : ℝ) (q : ℝ → ↥neutral) : Prop where
  signal : ν ≠ 0
  unit : ∀ h > 0, ‖plus ground q h‖ = 1 ∧ ‖quad ground q h‖ = 1
  visibility : Survival A κ s ν (plus ground q)
  limit : ReferenceLimit A κ s ν q
  start : ∀ h > 0, first A κ s q h 0 = 1
  finish : Tendsto (fun h => first A κ s q h (halfPeriod ν)) (𝓝[>] 0) (𝓝 0)
  two_sided : ∃ r > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Ramp (quarter A κ s q h) 0 r (-ν/2)
  full : ∀ᶠ h in 𝓝[>] (0:ℝ), Separates (first A κ s q h) (quarter A κ s q h) ν

theorem calibrate (ha : Stable A s) (hl : Center A s 0 L) (hk : Center A s α K)
    (hq : Localized α q) (ho : ∀ h > 0, ⟪vacuum,q h⟫_ℂ = 0)
    (hκ : κ ≠ 0) (hne : K ≠ L) :
    Calibrated A κ s (κ*(K-L)) q := by
  have hn := mul_ne_zero hκ (sub_ne_zero.mpr hne)
  have hu (h : ℝ) (hh : 0 < h) : ‖plus ground q h‖ = 1 :=
    balanced_unit vacuum_unit (hq.unit h hh) (ho h hh) norm_one
  have hf := interference ha hl hk vacuum_localized hq ho κ
  have he := binary hf hu hn
  refine ⟨hn,fun h hh => ⟨hu _ hh,balanced_unit vacuum_unit (hq.unit h hh)
    (ho h hh) Complex.norm_I⟩,hf,reference_limit ha hl hk hq ho κ,he.1,he.2,?_,separate ha hl hk vacuum_localized hq ho hn⟩
  rw [show -(κ*(K-L))/2 = κ*(L-K)/2 by ring]
  exact ramp ha hl hk vacuum_localized hq ho hκ hne.symm

#print axioms calibrate

end ADM.Quantum.TorusAtlas.Clip.Short
