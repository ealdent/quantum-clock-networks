import TorusOsgoodSpectator
import TorusOsgoodPhysical

/-! # The exact product representation on every complementary occupation -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 750000
variable {κ ι : Type} {e : ι ↪ κ}
  {B C : Fock ι →L[ℂ] Fock ι} {U V : Fock κ →L[ℂ] Fock κ}

open AntiWick.Infinite (AllMode neutral marginal)
variable [DecidableEq ι] [DecidableEq κ]

def Probe.extend (F : Probe ι) (e : ι ↪ κ) : Probe κ where
  value z := F.value (z ∘ e)
  measurable := F.measurable.comp (marginal e).measurable
  cap := F.cap
  bounded z := F.bounded (z ∘ e)

omit [DecidableEq ι] in
theorem Probe.same {F G : Probe κ} (h : ∀ z, F.value z = G.value z) : F.op = G.op := by
  apply ContinuousLinearMap.ext
  intro y
  refine ext_inner_left ℂ fun x => ?_
  simp only [Probe.op,AntiWick.Infinite.operator_inner,h]

variable [Fintype ι]

theorem spectator_extend (e : ι ↪ κ) (F : Probe ι) :
    Spectator e F.op (F.extend e).op := by
  refine Spectator.of_basis fun a b μ ν => ?_
  rw [Probe.op,Probe.op,AntiWick.Infinite.operator_matrix,AntiWick.Infinite.operator_matrix,
    AntiWick.Infinite.matrix_finite (ι:=ι)]
  exact AntiWick.Infinite.matrix_tensor e F.value F.measurable μ ν a.val b.val
    a.property b.property

theorem spectator_error (e : ι ↪ κ) (F G P : Probe ι) (h : ℝ) :
    Spectator e (bracket h F.op G.op - P.op)
      (bracket h (F.extend e).op (G.extend e).op - (P.extend e).op) :=
  ((spectator_extend e F).bracket (spectator_extend e G) h).sub (spectator_extend e P)

/-- The finite coefficient estimate on an arbitrary state of the larger
tower. The input can be entangled with the unmeasured modes. -/
theorem tower_bound (e : ι ↪ κ) (F G : Symbol2 ι) {h b d : ℝ} {S : Finset ι}
    (hh : 0 < h) (hb : 0 ≤ b) (hd : 0 ≤ d) (hG : Cyl S G)
    (hf : ∀ z, secondCost S F z ≤ h^2*b^2) (hg : ∀ z, secondCost S G z ≤ h^2*d^2) :
    ‖bracket h (F.extend e).op (G.extend e).op - ((poisson h F G).extend e).op‖ ≤ b*d*h :=
  (spectator_error e F.toProbe G.toProbe (poisson h F G) h).norm_le (fixed_test hh hb hd hG hf hg)

def Detector.Lifts (A : Detector) (e : ι ↪ AllMode) (F : Probe ι) :=
  ∀ z, A.value z = F.value (z ∘ e)

omit [DecidableEq ι] [Fintype ι] [DecidableEq κ] in
theorem Detector.Lifts.op_eq {A : Detector} {e : ι ↪ AllMode} {F : Probe ι} (ha : A.Lifts e F) :
    A.op = (F.extend e).op := Probe.same ha

theorem Detector.Lifts.spectator {A : Detector} {e : ι ↪ AllMode} {F : Probe ι}
    (ha : A.Lifts e F) : Spectator e F.op A.op := by
  rw [ha.op_eq]
  exact spectator_extend e F

theorem physical_fixed_test {e : ι ↪ AllMode} {F G : Symbol2 ι} {A B P : Detector}
    {h b d : ℝ} {S : Finset ι} (hh : 0 < h) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hG : Cyl S G) (hf : ∀ z, secondCost S F z ≤ h^2*b^2)
    (hg : ∀ z, secondCost S G z ≤ h^2*d^2) (ha : A.Lifts e F.toProbe)
    (hm : B.Lifts e G.toProbe) (hp : P.Lifts e (poisson h F G)) :
    ‖bracket h A.act B.act - P.act‖ ≤ b*d*h := by
  have hs := ((ha.spectator.bracket hm.spectator h).sub hp.spectator).norm_le
    (fixed_test hh hb hd hG hf hg)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  exact (bracket h A.op B.op - P.op).le_of_opNorm_le hs x.val

#print axioms spectator_error
#print axioms tower_bound
#print axioms physical_fixed_test
end ADM.Quantum.Osgood
