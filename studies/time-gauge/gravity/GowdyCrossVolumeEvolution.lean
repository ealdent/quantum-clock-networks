import GowdyCrossVolumeMotion

/-! # From marked vacuum Cauchy data to evolution at any geometric volume -/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Canonical
open ArealForm (u)
variable {ε L t : ℝ} {φ ψ γ : Field}

variable {R m : ℝ} {d j : Cauchy.Data}

theorem same_volume {φ' ψ' γ' : Field} (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (h : Development ε L R m d j φ ψ γ) (h' : Development ε L R m d j φ' ψ' γ') :
    atLogArea L φ ψ γ = atLogArea L φ' ψ' γ' := by
  obtain ⟨hf,_,hg⟩ := h.unique h' hε hL hR
  funext b
  have hp (x : ℝ) : (exp b/L,x) ∈ halfPlane := div_pos (exp_pos _) hL
  unfold atLogArea geometric
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← Volume.rho_volume hL φ ψ γ (hp x),← Volume.rho_volume hL φ' ψ' γ' (hp x)]
  rw [Volume.rho,Volume.rho,hf (hp x),hg (hp x)]

/-- The same marked initial data determine the volume slice, even
when the mean of one polarization has multiple turning points. -/
theorem cauchy_in_volume (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hd : d.Circle) (hj : j.Circle) (hz : d.momentum + j.momentum = 0) (m : ℝ) :
    ∃ φ ψ γ, Development ε L R m d j φ ψ γ ∧ AreaEvolution ε L φ ψ γ ∧
      LipschitzWith (4/3) (logAreaAt L φ ψ γ) ∧
      (∀ g, ∃! b, atLogArea L φ ψ γ b = g) ∧
      (∀ g x, follows ε L φ ψ γ g x) ∧
      ∀ φ' ψ' γ', Development ε L R m d j φ' ψ' γ' →
        logAreaAt L φ' ψ' γ' = logAreaAt L φ ψ γ := by
  obtain ⟨φ,ψ,γ,h,ha⟩ := develop hε hL hR hd hj hz m
  have he := h.metric.equations hL h.phi h.psi
  have hc := volume_clock hL h.phi h.psi h.metric.smooth he
  refine ⟨φ,ψ,γ,h,ha,hc.lipschitz,?_,motion_by_volume hε hL h.phi h.psi h.metric.smooth he,?_⟩
  · exact fun g => ⟨_,hc.read g,fun _ eq => hc.strict.injective (eq.trans (hc.read g).symm)⟩
  · intro φ' ψ' γ' h'
    exact congrArg Function.invFun (same_volume hε hL hR h' h)

#print axioms same_volume
#print axioms cauchy_in_volume

end ADM.Gowdy.Cross.VolumeForm
