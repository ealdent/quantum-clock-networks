import TorusShortCalibration
import TorusBoundaryRisk

/-! # Explicit preparation and detector resources on one common finite occupation set -/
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

open TorusRead (balanced)
open AntiWick (basis basis_left)
open Boundary (particles)
open AntiWick.Infinite.Packet.Shear (packet packet_window packet_support packet_bound occ)

def Uses (R : Finset AllMode) (h C : ℝ) (x : ↥neutral) : Prop :=
  x ∈ particles ∧ ∀ μ : AllOcc, x.val μ ≠ 0 → (μ.card : ℝ)*h ≤ C ∧ ∀ i ∈ μ, i ∈ R

theorem vacuum_support {μ : AllOcc} (hμ : vacuum.val μ ≠ 0) : μ = 0 := by
  by_contra h
  apply hμ
  change basis AllMode 0 μ = 0
  rw [← basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg h]

theorem vacuum_uses (R : Finset AllMode) (h : ℝ) {C : ℝ} (hc : 0 ≤ C) :
    Uses R h C vacuum := by
  refine ⟨⟨{0},fun μ hμ => by
    by_contra hn; exact hμ (Finset.mem_singleton.mpr (vacuum_support hn))⟩,?_⟩
  intro μ hμ
  rw [vacuum_support hμ]
  simp [hc]

variable {x y : ↥neutral} {R : Finset AllMode} {h C : ℝ}

theorem Uses.balanced (hx : Uses R h C x) (hy : Uses R h C y) (r : ℂ) :
    Uses R h C (TorusRead.balanced x y r) := by
  refine ⟨particles.smul_mem _ (particles.add_mem hx.1 (particles.smul_mem r hy.1)),?_⟩
  intro μ hμ
  by_cases h1 : x.val μ = 0
  · apply hy.2
    intro h2
    apply hμ
    change coeff • (x.val μ + r • y.val μ) = 0
    rw [h1,h2,smul_zero,add_zero,smul_zero]
  · exact hx.2 _ h1

theorem shear_uses (g : Fin 5) (z : ℂ) (hh : 0 < h) :
    Uses {(.inl g : AllMode)} h (Real.exp 1 * ‖z‖^2 + h) (packet g z h) := by
  refine ⟨⟨AntiWick.Infinite.Packet.Shear.window g z
      (AntiWick.Infinite.Packet.Shear.parameter h),?_⟩,?_⟩
  · intro μ hμ
    by_contra hn
    exact hμ (packet_window hn)
  · intro μ hμ
    refine ⟨packet_bound hh hμ,?_⟩
    obtain ⟨n,_,rfl⟩ := packet_support g z h μ hμ
    intro i hi
    exact Finset.mem_singleton.mpr (Multiset.mem_replicate.mp hi).2

theorem devices {q : ℝ → ↥neutral} (hc : 0 ≤ C) (hq : Uses R h C (q h)) :
    Uses R h C (plus ground q h) ∧ Uses R h C (quad ground q h) :=
  ⟨(vacuum_uses R h hc).balanced hq 1,(vacuum_uses R h hc).balanced hq Complex.I⟩

#print axioms vacuum_uses
#print axioms Uses.balanced
#print axioms shear_uses
#print axioms devices

end ADM.Quantum.TorusAtlas.Clip.Short
