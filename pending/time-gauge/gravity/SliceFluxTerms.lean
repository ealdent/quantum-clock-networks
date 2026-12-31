import SliceFluxQuantum

/-! # Individual momentum terms on the full radiative core -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open WaveSharp.Particles (D H term j trunc trunc_apply Below below toll)
open Tidal.Fock (Mode code Core vector)

def quantumTerm (a : Mode → ℂ) (m : Label) (x : Core) : H :=
  term (Tidal.Fock.reindex a) (code m.val) (vector x)

theorem quantumTerm_eq (a : Mode → ℂ) (m : Label) (x : Core) :
    quantumTerm a m x =
      a m.val • j (WaveSharp.Particles.raise (code m.val) (vector x)) +
      conj (a m.val) • j (WaveSharp.Particles.lower (code m.val) (vector x)) := by
  simp only [quantumTerm,term,Tidal.Fock.reindex,Equiv.symm_apply_apply]

theorem quantumTerm_bound (x : Core) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Mode → ℂ) (m : Label), ‖quantumTerm a m x‖ ≤ B * ‖a m.val‖ := by
  obtain ⟨n,hx⟩ := below (vector x)
  refine ⟨Real.sqrt (toll n (vector x)), Real.sqrt_nonneg _,?_⟩
  intro a m
  have he := WaveSharp.Particles.trunc_bound hx {code m.val} (Tidal.Fock.reindex a)
  rw [trunc_apply,Finset.sum_singleton,Finset.sum_singleton] at he
  have hz : 0 ≤ toll n (vector x) := by unfold toll; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hz,mul_comm]
  refine he.trans_eq ?_
  simp [Tidal.Fock.reindex]

theorem quantumTerm_deriv (m : Label) (x : Core) {a : ℝ → Mode → ℂ}
    {b : Mode → ℂ} {s : ℝ}
    (ha : HasDerivAt (fun t => a t m.val) (b m.val) s) :
    HasDerivAt (fun t => quantumTerm (a t) m x) (quantumTerm b m x) s := by
  have hc : HasDerivAt (fun t => conj (a t m.val)) (conj (b m.val)) s :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s ha
  simp only [quantumTerm_eq]
  exact (ha.smul_const _).add (hc.smul_const _)

#print axioms quantumTerm_eq
#print axioms quantumTerm_bound
#print axioms quantumTerm_deriv

end ADM.Slice.GraphFlux
