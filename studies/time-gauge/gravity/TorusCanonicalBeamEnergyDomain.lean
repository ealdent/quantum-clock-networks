import TorusCanonicalBeamEnergyMoments

/-! # Establishing the strong energy domain from the second spectral moment -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
open Filter
open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (GroupLaw)
open ADM.Slice.WaveSharp (Momentum)
open ADM.Slice.Tidal (Slot)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Smear (Profile)
open ADM.Slice.Tidal.Scalar (omega)
open Fock (incl embed ground total flow code)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

namespace Displacement

theorem energy_entry (x : ↥(GroupLaw.domain Fock.flow)) (μ : Fock.Occ) :
    incl (GroupLaw.energy Fock.flow x) μ = (Fock.total μ:ℂ)*incl x.val μ := by
  have hd := ((incl.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
    0 (GroupLaw.domain_deriv x)
  let w : ↥(GroupLaw.domain Fock.evolution) := ⟨incl x.val,_,hd⟩
  have h : GroupLaw.energy Fock.evolution w = incl (GroupLaw.energy Fock.flow x) := by
    rw [GroupLaw.energy_eq,GroupLaw.energy_eq,map_smul]
    exact congrArg (fun z : Fock.H => Complex.I • z) ((GroupLaw.domain_deriv w).unique hd)
  rw [← h,Fock.energy_coeff]

theorem second (x : ↥(GroupLaw.domain Fock.flow)) :
    HasSum (fun μ => Fock.total μ^2 * ‖incl x.val μ‖^2) (‖GroupLaw.energy Fock.flow x‖^2) := by
  have h := ADM.Slice.WaveSharp.Particles.mass_sum (incl (GroupLaw.energy Fock.flow x))
  rw [incl.norm_map] at h
  exact h.congr_fun fun μ => by
    rw [energy_entry,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- Sufficiency is a graph statement about the strong generator. -/
theorem domain_iff (v : Fock.Space) :
    v ∈ GroupLaw.domain Fock.flow ↔ Summable (fun μ => Fock.total μ^2 * ‖incl v μ‖^2) := by
  refine ⟨fun hv => (second ⟨v,hv⟩).summable,fun hs => ?_⟩
  let y (μ : Fock.Occ) := (Fock.total μ:ℂ)*incl v μ
  have hy : Summable (fun μ => ‖y μ‖^2) := hs.congr fun μ => by
    unfold y
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  let w : Fock.H := ⟨y,memℓp_gen (by simpa using hy)⟩
  have hw : w ∈ Fock.radiative := by
    intro μ hμ
    change (Fock.total μ:ℂ)*incl v μ = 0
    rw [show incl v μ = 0 from v.property μ hμ,mul_zero]
  let u : Fock.Space := ⟨w,hw⟩
  have hv (x : ↥(GroupLaw.domain Fock.flow)) :
      ⟪GroupLaw.energy Fock.flow x,v⟫_ℂ = ⟪x.val,u⟫_ℂ := by
    rw [← incl.inner_map_map,← incl.inner_map_map x.val u]
    refine (lp.hasSum_inner (𝕜:=ℂ) (incl (GroupLaw.energy Fock.flow x)) (incl v)).unique
      ((lp.hasSum_inner (𝕜:=ℂ) (incl x.val) (incl u)).congr_fun fun μ => ?_)
    rw [energy_entry,show incl u μ = (Fock.total μ:ℂ)*incl v μ from rfl]
    simp [RCLike.inner_apply,mul_assoc,mul_left_comm]
  obtain ⟨x,hx,_⟩ := Fock.flow_law.maximal Fock.flow_law.domain_dense v u hv
  exact hx ▸ x.property

#print axioms energy_entry
#print axioms second
#print axioms domain_iff
end Displacement

variable {δ : ℝ} {p : Profile δ} {b : Slot} (S : Scan p b)

theorem Scan.beam_domain (R : ℝ) : S.beam R ∈ GroupLaw.domain Fock.flow :=
  (Displacement.domain_iff _).mpr (S.beam_energy_sums R).2.summable

def Scan.beamVector (R : ℝ) : ↥(GroupLaw.domain Fock.flow) :=
  ⟨S.beam R,S.beam_domain R⟩

theorem Scan.beam_energy (R : ℝ) :
    (⟪S.beam R,GroupLaw.energy Fock.flow (S.beamVector R)⟫_ℂ).re = R^2*(1+√2)/9 :=
  (Fock.flow_energy_sum (S.beamVector R)).unique (S.beam_energy_sums R).1

theorem Scan.beam_second (R : ℝ) :
    ‖GroupLaw.energy Fock.flow (S.beamVector R)‖^2 = (R^2*(1+√2)/9)^2 + R^2/3 :=
  (Displacement.second (S.beamVector R)).unique (S.beam_energy_sums R).2

#print axioms Scan.beam_domain
#print axioms Scan.beam_energy
#print axioms Scan.beam_second
end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
