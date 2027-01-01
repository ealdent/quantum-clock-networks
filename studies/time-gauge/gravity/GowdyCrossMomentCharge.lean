import GowdyCrossMoment
import GowdyCrossFold

/-! # Conserved canonical momentum and the interaction linear in that momentum -/
noncomputable section
namespace ADM.Gowdy.Cross.Moment
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Noether Cauchy Real
open ArealMean (center)
variable {ε L T S : ℝ} {φ ψ γ : Field} {d j e k : Data}

theorem Sample.noether (h : Sample ε L T φ ψ d j) (ht : 0 < T) :
    P d j = ε*L*N φ ψ T ∧ D (shape d j) = ε*L*transfer φ ψ T := by
  rw [h.P_eq ht,h.D_eq ht,N_eq,transfer_eq]
  exact ⟨rfl,rfl⟩

theorem Sample.conserved (h : Sample ε L T φ ψ d j) (hs : Sample ε L S φ ψ e k)
    (ht : 0 < T) (hs' : 0 < S) (hw : Char.Waves φ ψ) :
    P d j = P e k := by
  rw [(h.noether ht).1,(hs.noether hs').1,
    N_conserved hw.phi hw.psi (fun p hp => ⟨hw.one p hp,hw.two p hp⟩)
      hw.period_phi hw.period_psi hs' ht]

/-- The mixed term is linear in the conserved momentum. Its coefficient is
an observable of the other variables and generally evolves. -/
theorem expansion (hL : 0 < L) (T : ℝ) (d j : Data) :
    logHamiltonian L T d j = (P d j)^2/(4*π*L) +
      P d j * D (shape d j)/(2*π*L) + reduced L T 0 (center d) (shape d j) := by
  rw [hamiltonian_split hL]
  unfold reduced
  ring

#print axioms Sample.noether
#print axioms Sample.conserved
#print axioms expansion

end ADM.Gowdy.Cross.Moment
