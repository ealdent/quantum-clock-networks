import SliceFluxMarkedSpatial
import SliceFluxMarkedPush

/-! # Spacetime velocity at moving marks, with independent lapse and shift -/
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

def spacetimeStep (T W M : R) (X : Vec R) : R × Vec R :=
  (b T W M + adv (velocity T W M X) T,velocity T W M X)

theorem spacetime_split (T W M : R) (X : Vec R) :
    spacetimeStep T W M X = marked T W M + tangent T X := by
  apply Prod.ext
  · change b T W M + adv (velocity T W M X) T = b T W M + adv (v T W M) T + adv X T
    rw [adv_velocity,add_assoc]
  rfl

def markedTimeRate (T W W' M N : R) (X Y : Vec R) : R :=
  nextB T W W' M N X +
    (adv (nextV T W W' M N X Y) T + adv (velocity T W N Y) (b T W M)) +
    adv (velocity T W M X) (spacetimeStep T W N Y).1

theorem mixed_time (h : Spacelike T) (W W' M N : R) (X Y : Vec R) :
    markedTimeRate T W W' M N X Y - markedTimeRate T W W' N M Y X =
      (spacetimeStep T W (lapseBracket M N X Y) (shiftBracket T W M N X Y)).1 := by
  simp only [markedTimeRate,spacetimeStep,adv_add_height]
  rw [← nextB_sub T W W' M N X Y,← nextV_sub h W W' M N X Y,
    adv_add_field,adv_sub_field,← adv_flow]
  abel

variable {W W' M N : R} {X Y : Vec R} {U A J : ℝ → R} {Z : ℝ → Vec R}
  {ψ : ℝ → Point → Point}

theorem MarkedTangent.embedding (q : MarkedTangent T W W' M N X Y U A J Z)
    (hq : Tracks (velocity T W M X) ψ) (x : Point) :
    HasDerivAt (fun s => event (U s) (ψ s x)) (readVector (spacetimeStep T W M X) x) 0 := by
  have hp := material_deriv q.graphJet.base (hq.start x) (hq.tangent x)
  rw [q.graph] at hp
  exact hp.prodMk (hq.tangent x)

theorem MarkedTangent.marked_time (q : MarkedTangent T W W' M N X Y U A J Z)
    (h : Spacelike T) (hq : Tracks (velocity T W M X) ψ) (x : Point) :
    HasDerivAt (fun s => eval (ψ s x) (spacetimeStep (U s) (A s) (J s) (Z s)).1)
      (eval x (markedTimeRate T W W' M N X Y)) 0 := by
  have he := label_adv_jet (Z:=fun s => velocity (U s) (A s) (J s) (Z s))
    (q.nextV_jet h) q.graphJet
  have hp := material_deriv ((q.nextB_jet h).add he).base (hq.start x) (hq.tangent x)
  simp only [q.graph,q.scale,q.lapse,q.shift] at hp
  exact hp

theorem MarkedTangent.marked_space (q : MarkedTangent T W W' M N X Y U A J Z)
    (h : Spacelike T) (hq : Tracks (velocity T W M X) ψ) (x : Point) (i : I) :
    HasDerivAt (fun s => eval (ψ s x) (velocity (U s) (A s) (J s) (Z s) i))
      (eval x (nextV T W W' M N X Y i + adv (velocity T W M X) (velocity T W N Y i))) 0 := by
  have hp := material_deriv (q.nextV_jet h i).base (hq.start x) (hq.tangent x)
  rw [q.graph,q.scale,q.lapse,q.shift] at hp
  exact hp

#print axioms spacetime_split
#print axioms mixed_time
#print axioms MarkedTangent.embedding
#print axioms MarkedTangent.marked_time
#print axioms MarkedTangent.marked_space
end ADM.Slice.GraphFlux.ProperNormal
