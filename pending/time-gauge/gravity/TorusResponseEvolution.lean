import TorusResponseNoether
import LatticeChartFlowODE

/-! # Local canonical evolution in the enlarged chart

Time on the trajectory is elapsed log scale. Solutions passing through the
zero-charge set reconstruct exact ADM constraint data throughout their interval.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli.Response
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open LatticeShear (Probe shear shear_probe bending unit_norm unit_planar)
open LatticeChart (unitCoord)
open LatticeLift

variable {S : Finset Site} {s c r : ℝ}

def window (ε : ℝ) := Ioo (-ε) ε

structure Evolution (u : Chart S s c) (d : Input S) (ε : ℝ) (γ : ℝ → Input S) : Prop where
  pos : 0 < ε
  initial : γ 0 = d
  ode : ∀ t ∈ window ε, HasDerivAt γ (flow u (γ t)) t
  inside : ∀ t ∈ window ε, Inside s u.t (γ t)

variable {u : Chart S s c} {d : Input S} {ε : ℝ} {γ : ℝ → Input S}

theorem flow_smooth (u : Chart S s c) (hd : Inside s u.t d) :
    ContDiffAt ℝ ∞ (flow u) d :=
  canonicalField_smooth _ (u.analytic_at hd).contDiffAt

theorem local_family (u : Chart S s c) (hd : Inside s u.t d) :
    ∃ (ε : ℝ) (_ : 0 < ε) (Φ : Input S → ℝ → Input S),
      ∀ᶠ y in 𝓝 d, Evolution u y ε (Φ y) := by
  obtain ⟨ε,hε,U,hU,hdU,Φ,_,h₀,h,_,_⟩ := LatticeChart.local_ode_family
    ((flow_smooth u hd).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)) hd.nhds
  refine ⟨ε,hε,Φ,?_⟩
  filter_upwards [hU.mem_nhds hdU] with y hy
  exact ⟨hε,h₀ _ hy,fun t ht => (h y hy t ht).1,fun t ht => (h y hy t ht).2⟩

namespace Evolution

variable (e : Evolution u d ε γ)
include e

theorem start : 0 ∈ window ε := ⟨neg_lt_zero.mpr e.pos,e.pos⟩

theorem time {t : ℝ} (ht : t ∈ window ε) : (γ t).1 = d.1 + t := by
  have h (x : ℝ) (hx : x ∈ window ε) :
      HasDerivAt (fun y => (γ y).1) 1 x :=
    (lengthAngle S).hasFDerivAt.comp_hasDerivAt x (e.ode x hx)
  exact isOpen_Ioo.eqOn_of_deriv_eq (g := fun y => d.1 + y) isPreconnected_Ioo
    (fun y hy => (h y hy).differentiableAt.differentiableWithinAt)
    (fun y _ => ((hasDerivAt_id' y).const_add d.1).differentiableAt.differentiableWithinAt)
    (fun y hy => (h y hy).deriv.trans ((hasDerivAt_id' y).const_add d.1).deriv.symm)
    e.start (by simp [e.initial]) ht

theorem conserved {t : ℝ} (ht : t ∈ window ε) : moment (γ t) = moment d := by
  funext j
  have h (x : ℝ) (hx : x ∈ window ε) := moment_derivative u (e.inside x hx) (e.ode x hx) j
  rw [← e.initial]
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (h r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (h r hr).deriv) ht e.start

theorem vacuum (hd : moment d = 0) {t : ℝ} (ht : t ∈ window ε) :
    LatticeExact.Vacuum c (u.z (γ t)) (u.W (γ t)) :=
  (u.vacuum_iff (e.inside _ ht)).mpr ((e.conserved ht).trans hd)

theorem unique {η : ℝ → Input S} (hη : η 0 = d)
    (he : ∀ᶠ t in 𝓝 0, HasDerivAt η (flow u (η t)) t) :
    γ =ᶠ[𝓝 0] η := by
  have hg : ∀ᶠ t in 𝓝 0, HasDerivAt γ (flow u (γ t)) t :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds e.start)).mono e.ode
  obtain ⟨K,W,hW,hL⟩ := ((flow_smooth u (e.inside 0 e.start)).of_le
    (show (1:WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  have hz := e.initial.trans hη.symm
  refine ODE_solution_unique_of_eventually (v := fun _ => flow u)
    (s := fun _ => W) (Eventually.of_forall fun _ => hL) (hg.and ?_) (he.and ?_) hz
  · exact hg.self_of_nhds.continuousAt.preimage_mem_nhds hW
  · rw [hz] at hW
    exact he.self_of_nhds.continuousAt.preimage_mem_nhds hW

theorem initial_rate {θ : Tensor R} (hθ : Probe θ) :
    HasDerivAt (fun t => shearReading u θ (γ t)) (rate u θ d) 0 := by
  simpa only [e.initial] using reading_derivative u hθ (e.ode 0 e.start)

end Evolution

#print axioms local_family
#print axioms Evolution.time
#print axioms Evolution.conserved
#print axioms Evolution.vacuum
#print axioms Evolution.unique
#print axioms Evolution.initial_rate
end ADM.Quantum.TorusModuli.Response
