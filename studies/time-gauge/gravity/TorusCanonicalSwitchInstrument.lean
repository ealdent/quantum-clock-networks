import TorusCanonicalSwitchHistory
import TorusCanonicalCausal
/-! # Transport adaptive instruments, their updates and their interference reports -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
open Pair.Sample (ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
variable {s c a t r h δ ε : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {ρ : TorusQuantum.Width} {w : Window u a}
  {b p x y : ↥neutral}

open Pair.Sample (ev_eq)
variable (V : Physical)

theorem carry_unitary {A : End} (hA : A ∈ unitary End) : carry V A ∈ unitary End := by
  rw [unitary.mem_iff] at hA ⊢
  have h1 : observe V.symm 1 = 1 := map_one (relabel V.symm)
  simp only [carry,← observe_star,← observe_mul,hA.1,hA.2,h1,and_self]

theorem carry_report {U W : End} {ω : ℂ} (hr : Causal.Report U W ω x ε) :
    Causal.Report (carry V U) (carry V W) ω (V x) ε := by
  refine ⟨carry_unitary V hr.first,carry_unitary V hr.second,hr.unit,?_⟩
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    carry_apply,carry_apply,carry_apply,carry_apply,← map_smul,← map_sub,V.norm_map]
  exact hr.gap

variable {ι : Type*} {n : ℕ} (A : ι → End)

theorem carry_tape (r : Trials.Record ι n) :
    Cascade.W (fun i => carry V (A i)) r = carry V (Cascade.W A r) := by
  induction n with
  | zero =>
    rw [Cascade.W,Cascade.W]
    exact (map_one (relabel V.symm)).symm
  | succ n ih =>
    rw [Cascade.W,Cascade.W,ih,carry,carry,carry,observe_mul]

theorem carry_update (r : Trials.Record ι n) (x : ↥neutral) :
    Cascade.W (fun i => carry V (A i)) r (V x) = V (Cascade.W A r x) := by
  rw [carry_tape,carry_apply]

theorem carry_complete [Fintype ι] (ha : ∑ i, star (A i) * A i = 1) :
    ∑ i, star (carry V (A i)) * carry V (A i) = 1 := by
  change ∑ i, star (relabel V.symm (A i)) * relabel V.symm (A i) = 1
  simp only [← map_star,← map_mul,← map_sum,ha,map_one]

theorem carry_joint {m : Trials.Record ι n → ℕ}
    (F : (r : Trials.Record ι n) → Fin (m r) → End) (j : Cascade.Joint m) :
    Cascade.jointEffect (fun i => carry V (A i)) (fun r k => carry V (F r k)) j =
      carry V (Cascade.jointEffect A F j) := by
  simp only [Cascade.jointEffect,carry_tape]
  simp only [carry,observe_mul,observe_star]

theorem carry_ev (x : ↥neutral) (B : End) : ev (V x) (carry V B) = ev x B := by
  rw [ev_eq,ev_eq,carry_apply,LinearIsometryEquiv.inner_map_map]

#print axioms carry_unitary
#print axioms carry_report
#print axioms carry_tape
#print axioms carry_update
#print axioms carry_complete
#print axioms carry_joint
#print axioms carry_ev

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
