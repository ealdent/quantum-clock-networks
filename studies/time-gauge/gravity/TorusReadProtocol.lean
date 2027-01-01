import TorusReadBalanced
import TorusReadPersistence
import TorusReadDark

/-! # A two-phase clock from one off-diagonal entry of the physical Hamiltonian -/
noncomputable section
namespace ADM.Quantum.TorusRead
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 950000


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

/-- The preparation and the yes/no projection are kept fixed as time varies. -/
structure Protocol (A : Path E) (κ s : ℝ) (p q : E) (z : ℂ) : Prop where
  choice : z = 1 ∨ z = Complex.I
  unit : ‖balanced p q z‖ = 1
  target : ‖p‖ = 1
  initial : read A κ s p (balanced p q z) s = 1/2
  derivative : HasDerivAt (read A κ s p (balanced p q z)) (κ * (z * ⟪p,A.H s q⟫_ℂ).im) s
  nonzero : κ * (z * ⟪p,A.H s q⟫_ℂ).im ≠ 0
  sensitivity : κ^2 * ‖⟪p,A.H s q⟫_ℂ‖^2 ≤ 2 * (κ * (z * ⟪p,A.H s q⟫_ℂ).im)^2

variable (A : Path E) (κ s : ℝ) {p q : E}
theorem choose_phase (hk : κ ≠ 0) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ho : ⟪p,q⟫_ℂ = 0) (hne : ⟪p,A.H s q⟫_ℂ ≠ 0) :
    Protocol A κ s p q (phase ⟪p,A.H s q⟫_ℂ) := by
  refine ⟨phase_cases _,balanced_unit hp hq ho (phase_unit _),hp,?_,
    initial_slope hp ho A κ s _,mul_ne_zero hk (phase_nonzero hne),?_⟩
  · rw [read_initial,balanced_probability hp ho]
  · rw [mul_pow,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (phase_bound _) (sq_nonneg _)

namespace Protocol
variable {A κ s} {z : ℂ} (h : Protocol A κ s p q z)
include h

theorem local_clock :
    ∃ r > 0, Ramp (read A κ s p (balanced p q z)) s r (κ * (z * ⟪p,A.H s q⟫_ℂ).im) :=
  local_ramp _ _ _ _ h.derivative h.nonzero

/-- No change of input, detector, orientation or slope reserve with cutoff. -/
theorem common {α : Type} {l : Filter α} {a b : ℝ} (F : α → Path E)
    (hs : s ∈ Ioo a b)
    (hu : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc a b, ‖(F i).H t - A.H t‖ < ε) :
    ∃ r > 0, window s r ⊆ Ioo a b ∧
      Ramp (read A κ s p (balanced p q z)) s r (κ * (z * ⟪p,A.H s q⟫_ℂ).im) ∧
      ∀ᶠ i in l, Ramp (read (F i) κ s p (balanced p q z)) s r (κ * (z * ⟪p,A.H s q⟫_ℂ).im) :=
  persistent _ _ _ _ F hs hu h.derivative h.nonzero

end Protocol

open AntiWick.Infinite (momentum)
variable {μ ν : AllOcc}

theorem ket_orthogonal (hμ : momentum μ = 0) (hν : momentum ν = 0) (h : μ ≠ ν) :
    ⟪ket μ hμ,ket ν hν⟫_ℂ = 0 := by
  change ⟪AntiWick.basis AllMode μ,AntiWick.basis AllMode ν⟫_ℂ = 0
  rw [orthonormal_iff_ite.mp (AntiWick.basis AllMode).orthonormal,if_neg h]

variable (B : Path ↥neutral) {c d : ℝ}

theorem clock (hc : c ≠ 0) (hd : 0 < d)
    (hμ : momentum μ = 0) (hν : momentum ν = 0) (h : μ ≠ ν)
    (hne : ⟪ket μ hμ,B.H s (ket ν hν)⟫_ℂ ≠ 0) :
    Protocol B (rate c d) s (ket μ hμ) (ket ν hν) (phase ⟪ket μ hμ,B.H s (ket ν hν)⟫_ℂ) :=
  choose_phase B _ s (rate_ne hc hd) (ket_unit _ _) (ket_unit _ _)
    (ket_orthogonal hμ hν h) hne

theorem dark (hc : c ≠ 0) (hd : 0 < d)
    (hμ : momentum μ = 0) (hν : momentum ν = 0) (h : μ ≠ ν)
    (hne : ⟪ket μ hμ,B.H s (ket ν hν)⟫_ℂ ≠ 0) :
    let P := read B (rate c d) s (ket μ hμ) (ket ν hν)
    let L := (rate c d)^2 * ‖⟪ket μ hμ,B.H s (ket ν hν)⟫_ℂ‖^2
    P s = 0 ∧ HasDerivAt P 0 s ∧ Tendsto (fun t => P t / (t-s)^2) (𝓝[≠] s) (𝓝 L) ∧ 0 < L := by
  obtain ⟨hz,hz',hm⟩ := dark_launch B (rate c d) s (ket_orthogonal hμ hν h)
  exact ⟨hz,hz',hm,mul_pos (sq_pos_of_ne_zero (rate_ne hc hd)) (sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr hne))⟩

#print axioms clock
#print axioms dark
#print axioms Protocol.common

end ADM.Quantum.TorusRead
