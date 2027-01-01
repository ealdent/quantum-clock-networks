import TorusCanonicalSwitchExperiment
/-! # The entire adaptive record and order-port law are unchanged -/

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

open ADM.Slice.Tidal
open Smear (Profile)
open Spectrum (ArrayClock Protocol)
open Fock.Lift (Reserve)
open Causal (Question)
variable {E : Fock.Lift.Scheme} {J : Reserve E} {D : Layout J} {P : Apparatus ρ w D}
  {τ σ : ℝ} {p₀ : Profile τ} {b₀ : Slot} {L : ArrayClock p₀ b₀ s c a} {K : Set Fock.Space}

variable (R : Protocol P L K) (n : ℕ) (p : Profile δ) (q : Profile σ) (b d : Slot)
  (h : ℝ) (β : ScaleTT.Frame) (t : Reading a)

/-- Carry every clock step and every tape-dependent intervention. -/
def record (Q : R.Tape h → Question a) : Causal.Record R h → End :=
  Cascade.jointEffect (m:=fun _ : R.Tape h => 2)
    (fun i => carry (reindex ρ w h β t) (R.kraus h i))
    (fun r k => carry (reindex ρ w h β t) ((Q r).present P n p q b d h β t k))

theorem record_eq (Q : R.Tape h → Question a) (j : Causal.Record R h) :
    record R n p q b d h β t Q j =
      carry (reindex ρ w h β t) (Causal.joint R n p q b d h β t Q j) :=
  carry_joint _ _ (m:=fun _ : R.Tape h => 2)
    (fun r => (Q r).present P n p q b d h β t) j

theorem record_povm (Q : R.Tape h → Question a) :
    IsPOVM (fun k => record R n p q b d h β t Q
      ((Fintype.equivFin (Causal.Record R h)).symm k)) := by
  simp_rw [record_eq]
  exact carry_povm _ (Causal.joint_valid R n p q b d h β t Q)

theorem record_physical (Q : R.Tape h → Question a) :
    Pair.History.Physical (Pair.History.flow β ρ w h) 0
      (fun k => observe (clock β ρ w h t.val) (record R n p q b d h β t Q
        ((Fintype.equivFin (Causal.Record R h)).symm k))) :=
  physical _ _ (record_povm R n p q b d h β t Q)

/-- The record agrees for every history class, with no localization,
calibration, asymptotic or product-state assumption. -/
theorem record_born (Q : R.Tape h → Question a) (j : Causal.Record R h)
    (z : (Pair.History.flow β ρ w h).Reduced) :
    ev (switched β ρ w h t.val z) (record R n p q b d h β t Q j) =
    ev ((Pair.History.flow β ρ w h).read t.val z) (Causal.joint R n p q b d h β t Q j) := by
  have hv : switched β ρ w h t.val z =
      reindex ρ w h β t ((Pair.History.flow β ρ w h).read t.val z) := by
    rw [switched,view_apply,on_history β ρ w h t.val,reindex,between,
      LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  rw [record_eq,hv,carry_ev]

open scoped Classical

def success (x : Fock.Space) (Q : Question a) (i : Fin 2) (e : ℝ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : R.Tape h => ¬ L.bad e t r),
    ev (switched β ρ w h t.val (loaded R h β x))
      (record R n p q b d h β t (fun _ => Q) ⟨r,i⟩)

theorem success_eq (x : Fock.Space) (Q : Question a) (i : Fin 2) (e : ℝ) :
    success R n p q b d h β t x Q i e = Causal.success R n p q b d h β t x Q i e := by
  unfold success Causal.success
  apply Finset.sum_congr rfl
  intro r _
  rw [record_eq,← reindex_live,carry_ev]

#print axioms record_eq
#print axioms record_povm
#print axioms record_physical
#print axioms record_born
#print axioms success_eq

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
