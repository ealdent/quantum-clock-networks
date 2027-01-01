import GowdyCrossVolumeRead
import GowdyCrossVolumeSharp
import GowdyCrossVacuum

/-! # Geometric volume clocks of the nonlinear vacuum development

The clock results apply to every positive scale and either choice of
orientation, without an assumption on either polarization's mean.
The density and integrated clock are fixed by the marked Cauchy data.
Strict increase refers to the increasing areal parameter. -/

noncomputable section
namespace ADM.Gowdy.Cross.Volume
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {L s t : ℝ} {p : ℝ × ℝ} {φ ψ γ : Field}

theorem completion_clock (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (h : Canonical.Completion L φ ψ γ) :
    Clock (G L φ γ) ∧ ∀ x, Clock (pointLog L φ γ x) := by
  have he := h.equations hL hφ hψ
  exact ⟨clock hL hφ h.smooth he,point_clock hL hφ h.smooth he⟩

variable {ε R m : ℝ} {d j : Cauchy.Data}

theorem development_clock (hL : 0 < L) (h : Canonical.Development ε L R m d j φ ψ γ) :
    Clock (G L φ γ) ∧ ∀ x, Clock (pointLog L φ γ x) :=
  completion_clock hL h.phi h.psi h.metric

theorem development_inverse (hL : 0 < L) (h : Canonical.Development ε L R m d j φ ψ γ) :
    Differentiable ℝ (G L φ γ) ∧ StrictMono (G L φ γ) ∧
    Function.Surjective (G L φ γ) ∧ LipschitzWith (4/3) (Function.invFun (G L φ γ)) := by
  have hc := (development_clock hL h).1
  exact ⟨hc.differentiable,hc.strict,hc.onto,hc.lipschitz⟩

theorem development_unique {φ' ψ' γ' : Field} (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (h : Canonical.Development ε L R m d j φ ψ γ)
    (k : Canonical.Development ε L R m d j φ' ψ' γ') :
    G L φ γ = G L φ' γ' ∧ ∀ x, pointLog L φ γ x = pointLog L φ' γ' x := by
  obtain ⟨hf,_,hg⟩ := h.unique k hε hL hR
  have he (τ x : ℝ) : rho L φ γ (exp τ,x) = rho L φ' γ' (exp τ,x) := by
    have hp : (exp τ,x) ∈ halfPlane := exp_pos τ
    rw [rho,rho,hf hp,hg hp]
  constructor
  · funext τ
    exact congrArg log (intervalIntegral.integral_congr fun x _ => he τ x)
  intro x
  funext τ
  exact congrArg log (he τ x)

theorem cauchy_clock (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hd : d.Circle) (hj : j.Circle) (hz : d.momentum + j.momentum = 0) (m : ℝ) :
    ∃ φ ψ γ, Canonical.Development ε L R m d j φ ψ γ ∧
      Canonical.AreaEvolution ε L φ ψ γ ∧ Clock (G L φ γ) ∧
      ∀ x, Clock (pointLog L φ γ x) := by
  obtain ⟨φ,ψ,γ,h,he⟩ := Canonical.develop hε hL hR hd hj hz m
  exact ⟨φ,ψ,γ,h,he,development_clock hL h⟩

#print axioms completion_clock
#print axioms development_clock
#print axioms development_inverse
#print axioms development_unique
#print axioms cauchy_clock

end ADM.Gowdy.Cross.Volume
