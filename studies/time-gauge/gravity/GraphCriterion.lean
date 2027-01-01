import GraphCollapse
import DustKernel

/-! # Exactly which polynomials look constrained to all fixed smooth jets?

Only the spatial equations remain effective in this closure. This is a
criterion for approximation, not a change in the exact kernel.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler Filter MeasureTheory
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1000000

theorem shift_derivative (s : region.calculus.Shift) (p : Wave) (z : Q) :
    (Calculus.D s p).val z = -Complex.I * iterated p.val [s.X z] z := by
  rw [← jet_eq_iterated, jet, jet_nil]
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  let r := region.shift (region.formLine (s.X z))
  rw [Calculus.D_wave,directional,Domain.Preserves.op_wave]
  change -Complex.I * Domain.amp region.calculus.value (Poly.delta s.S a) (Poly.delta s.S b) z =
    -Complex.I * Domain.amp region.calculus.value (Poly.delta r.S a) (Poly.delta r.S b) z
  have e : r.X z = s.X z := rfl
  simp only [Domain.amp, region.calculus.delta_value z _ _ (s.value z),
    region.calculus.delta_value z _ _ (r.value z), e]

theorem force_shift {F : ℕ → Wave} {p q : Wave}
    (s : region.calculus.Shift) (hf : JetLimit F p)
    (hs : JetLimit (fun k => Calculus.D s (F k)) q) : Calculus.D s p = q := by
  apply Subtype.ext
  funext z
  have h := (hf [s.X z] z).const_mul (-Complex.I)
  simp only [← shift_derivative] at h
  exact tendsto_nhds_unique h (hs [] z)

theorem spatial_structure {p : Wave} (hp : p ∈ spatialKernel) (N M : R) : S N M p = 0 := by
  apply Subtype.ext
  funext z
  have h := shift_derivative (tangent ((g z).metricShift N M)) p z
  rw [← show D ((g z).metricShift N M) = Calculus.D (tangent _) from rfl,
    mem_spatialKernel.mp hp _, tangent_X] at h
  rw [S,shift_derivative,deform_X]
  exact h.symm

def Approximate (u : Interaction) (Λ : ℝ) (p : Wave) : Prop :=
  ∃ F : ℕ → Wave, JetLimit F p ∧
    (∀ N, JetLimit (fun k => H u Λ N (F k)) 0) ∧
    (∀ X, JetLimit (fun k => D X (F k)) 0) ∧
    (∀ N M, JetLimit (fun k => S N M (F k)) 0)

theorem approximate_iff (u : Interaction) (Λ : ℝ) (p : Wave) :
    Approximate u Λ p ↔ p ∈ spatialKernel := by
  constructor
  · rintro ⟨F,hf,_,hd,_⟩
    exact mem_spatialKernel.mpr (fun X => force_shift (tangent X) hf (hd X))
  · intro hp
    obtain ⟨F,hf,hh,hd,hs⟩ := normal_collapse u Λ p
    refine ⟨F,hf.jetLimit,fun N => (hh N).jetLimit,fun X => ?_,fun N M => ?_⟩
    · rw [← mem_spatialKernel.mp hp X]
      exact (hd X).jetLimit
    · rw [← spatial_structure hp N M]
      exact (hs N M).jetLimit

theorem exact_iff (u : Interaction) (Λ : ℝ) (p : Wave) :
    (∀ N, H u Λ N p = 0) ↔ p = 0 := by
  constructor
  · intro h
    exact H_injective u Λ 1 one_ne_zero ((h 1).trans (map_zero _).symm)
  · rintro rfl N
    exact map_zero _

theorem seed_gap (u : Interaction) (Λ : ℝ) :
    Approximate u Λ seed ∧ ∀ N, N ≠ 0 → H u Λ N seed ≠ 0 := by
  refine ⟨(approximate_iff u Λ seed).mpr (mem_spatialKernel.mpr D_seed),fun N hN he => ?_⟩
  have e := H_injective u Λ N hN (he.trans (map_zero _).symm)
  have h := seed_apply (flat 0)
  rw [e] at h
  exact zero_ne_one h

#print axioms shift_derivative
#print axioms force_shift
#print axioms spatial_structure
#print axioms approximate_iff
#print axioms exact_iff
#print axioms seed_gap
end ADM.Quantum.HJ.Oscillation
