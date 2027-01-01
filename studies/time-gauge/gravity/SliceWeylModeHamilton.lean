import LatticeTTSymbol
import DeSitterFlowDynamics

/-! # Canonical normalization of the wave and homogeneous branches -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open TorusSpace Wheeler HJ HJ.Flow LatticeTT
variable {p : Lattice} {A : Tensor ℝ}

theorem normalized_homogeneous (hu : pair A A = 1) :
    pairing (mode 0 A (π/2)) (mode 0 A (π/2)) = 1 := by
  have ho : LocalHessian.sine 0 (π/2) = 1 := by
    apply eval_ext
    intro x
    simp [LocalHessian.sine_eval,LocalHessian.phase]
  rw [pairing_formula,hu,ho,one_mul,one_mul,avg_one]

theorem canonical_amplitude (c t : ℝ) {r : ℝ}
    (hu : pairing (mode p A r) (mode p A r) = 1) :
    pairing (dual (logScale c t) p A r) (stretch (logScale c t) (mode p A r)) = 1 := by
  rw [dual_pair,hu]

/-- Momentum shifting leaves the canonical form unchanged, including the
constant trace-free mode with its own normalization. -/
theorem canonical_form {r : ℝ} (hu : pairing (mode p A r) (mode p A r) = 1)
    (c t x P y Q : ℝ) :
    let z := HJ.Flow.slice c t
    let v := stretch (logScale c t) (mode p A r)
    let d := dual (logScale c t) p A r
    pairing (movedTangent c z (y • v) (Q • d)) (x • v) -
      pairing (movedTangent c z (x • v) (P • d)) (y • v) = x*Q - y*P := by
  dsimp only
  rw [characteristic_canonical]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,canonical_amplitude c t hu]
  ring

/-- The ADM expansion uses precisely the amplitude x in g = a²(δ + e x A sin),
for the wave branch and for the spatially constant branch. -/
theorem stretch_component (c t x : ℝ) (p : Lattice) (A : Tensor ℝ) (r : ℝ)
    (i j : I) (y : Point) :
    eval y ((unpack (x • stretch (logScale c t) (mode p A r))).1 i j) =
      size c t ^ 2 * (x * eval y (LocalHessian.sine p r) * A i j) := by
  have he : Real.exp (logScale c t) = size c t ^ 2 := by
    rw [← size_eq,← Real.exp_nat_mul]
    norm_num
    ring
  rw [stretch_mode,he]
  change eval y (x • size c t ^ 2 • (unpack (mode p A r)).1 i j) = _
  rw [LatticeTT.mode,unpack_pack]
  simp only [tensor,map_smul,smul_eq_mul]
  ring

/-- No positivity assumption on the frequency is needed at this step.
For nonzero p the pairing premise follows from pair A A = 2 by
LatticeTT.normalized. For p = 0 use phase π/2 and pair A A = 1. -/
theorem adm_limit {Λ c : ℝ} (hc : c^2 = 16*Λ/3) (t : ℝ) (h : TT p A) {r : ℝ}
    (hu : pairing (mode p A r) (mode p A r) = 1) (x P : ℝ) :
    Tendsto (fun e : ℝ => movingADM Λ c (region.move (HJ.Flow.slice c t)
        (x • stretch (logScale c t) (mode p A r)) e)
        (e • P • dual (logScale c t) p A r) / e^2)
      (𝓝[≠] 0) (𝓝 (DeSitter.energy c (freq p) t x P)) := by
  have he := movingADM_limit hc (scaledOrigin_critical (logScale c t))
    (x • stretch (logScale c t) (mode p A r)) (P • dual (logScale c t) p A r)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,kinetic_mixed _ p A h,
    hessian_mixed _ h,hu,size_eq] at he
  unfold DeSitter.energy
  rw [freq_sq]
  convert he using 2
  ring

/-- The two scalar Hamilton equations refer to the same quadratic energy
whose ADM origin is proved in adm_limit. -/
theorem hamilton {c k : ℝ} (f : DeSitter.Mode c k) (t : ℝ) :
    HasDerivAt f.x (deriv (DeSitter.energy c k t (f.x t)) (f.p t)) t ∧
    HasDerivAt f.p (-(deriv (fun x => DeSitter.energy c k t x (f.p t)) (f.x t))) t := by
  rw [(DeSitter.energy_p _ _ _ _ _).deriv,(DeSitter.energy_x _ _ _ _ _).deriv]
  exact ⟨f.dx t,f.dp t⟩

#print axioms canonical_form
#print axioms canonical_amplitude
#print axioms normalized_homogeneous
#print axioms stretch_component
#print axioms adm_limit
#print axioms hamilton
end ADM.Slice.Tidal.Mode
