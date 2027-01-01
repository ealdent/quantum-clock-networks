import SliceFluxNormal
import SliceFluxCombined

/-! # First variations of the two components of a marked lapse and shift -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}

structure MarkedTangent (T W W' M N : R) (X Y : Vec R)
    (U A J : ℝ → R) (Z : ℝ → Vec R) : Prop where
  graph : U 0 = T
  scale : A 0 = W
  lapse : J 0 = N
  shift : Z 0 = Y
  graphJet : JetVariation U (b T W M)
  scaleJet : JetVariation A (W' * b T W M)
  lapseJet : JetVariation J (-(adv (velocity T W M X) N))
  shiftJet : ∀ i, JetVariation (fun s => Z s i) (flowBracket Y (velocity T W M X) i)

variable {W W' M N : R} {X Y : Vec R} {U A J : ℝ → R} {Z : ℝ → Vec R}

theorem adv_velocity (T W M N : R) (X : Vec R) :
    adv (velocity T W M X) N = adv (v T W M) N + adv X N := by
  simp only [adv,velocity,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem MarkedTangent.nextB_jet (q : MarkedTangent T W W' M N X Y U A J Z)
    (h : Spacelike T) :
    JetVariation (fun s => b (U s) (A s) (J s)) (nextB T W W' M N X) := by
  have hp := (q.scaleJet.mul (root_jet (show Spacelike (U 0) by rw [q.graph]; exact h)
    q.graphJet)).mul q.lapseJet
  rw [q.graph,q.scale,q.lapse,adv_velocity] at hp
  unfold b verticalFactor
  convert hp using 1
  unfold nextB db dVertical temporal b verticalFactor
  ring

theorem MarkedTangent.nextV_jet (q : MarkedTangent T W W' M N X Y U A J Z)
    (h : Spacelike T) (i : I) :
    JetVariation (fun s => velocity (U s) (A s) (J s) (Z s) i)
      (nextV T W W' M N X Y i) := by
  have hp := (((q.scaleJet.mul (invRoot_jet (show Spacelike (U 0) by rw [q.graph]; exact h)
    q.graphJet)).mul q.lapseJet).mul (q.graphJet.d i)).add (q.shiftJet i)
  rw [q.graph,q.scale,q.lapse,adv_velocity] at hp
  change JetVariation (fun s => v (U s) (A s) (J s) i + Z s i) _
  unfold v temporal normal
  convert hp using 1
  simp only [nextV,Pi.add_apply,Pi.sub_apply,dv,dTemporal,v,temporal,normal]
  ring

#print axioms MarkedTangent.nextB_jet
#print axioms MarkedTangent.nextV_jet
end ADM.Slice.GraphFlux.ProperNormal
