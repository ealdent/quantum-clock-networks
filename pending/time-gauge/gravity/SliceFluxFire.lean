import SliceFluxSweepSafe

/-! # Recovering three responses from a nested tail of binary laws -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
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
open Tidal.Fock (Space ground)
variable {V U : R} {x y : Space} {c d : ℝ} {a b : Rig} {i : Index} {k : Spacelike V}

def fire (k : Spacelike V) (x : Space) (i : Index) (c : ℝ) (a : Rig) (n m : ℕ) :=
  chance k x i (settled c a n m).1 (settled c a n m).2 (1/16)

def Agrees (k : Spacelike V) (x y : Space) (i : Index) (c d : ℝ) (a b : Rig) : Prop :=
  ∀ᶠ n in atTop, ∀ᶠ m in atTop, admissible c a.1 n m → admissible d b.1 n m →
    fire k x i c a n m = fire k y i d b n m

theorem Agrees.jets (e : Agrees k x y i c d a b) (h : Charted c a.1) (g : Charted d b.1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ha : |reading k x i a.1 a.2| < 8) (hb : |reading k y i b.1 b.2| < 8) :
    reading k x i a.1 a.2 = reading k y i b.1 b.2 ∧
    coefficientPort i (changeReading a.1 (reciprocalScale c a.1) 1 0 a.2 ground) =
      coefficientPort i (changeReading b.1 (reciprocalScale d b.1) 1 0 b.2 ground) ∧
    orderPort k x i a.1 (reciprocalScale c a.1) (reciprocalSlope c) 1 1 a.2 =
      orderPort k y i b.1 (reciprocalScale d b.1) (reciprocalSlope d) 1 1 b.2 := by
  have hd := normal_deriv (a:=a) h.space k hx i c
  have hf := normal_deriv (a:=b) g.space k hy i d
  have hr := normal_repeat (a:=a) h.space k hx i c
  have hu := normal_repeat (a:=b) g.space k hy i d
  rw [← normal_value k x i c a,← normal_value k y i d b,
    ← hd.deriv,← hf.deriv,← hr.deriv,← hu.deriv]
  refine mixed_sample_equal (f:=sweep k x i c a) (g:=sweep k y i d b)
    hd.differentiableAt hf.differentiableAt hr.differentiableAt hu.differentiableAt ?_
  filter_upwards [small_sweep h hx ha,small_sweep g hy hb,e] with n hn hj he
  refine ⟨hn.1,hj.1,?_⟩
  filter_upwards [hn.2,hj.2,he] with m ha' hb' he'
  exact decode_probability (F:=(settled c a n m).2) (G:=(settled d b n m).2)
    ha'.1.final hb'.1.final k hx hy ha'.2 hb'.2 (he' ha'.1 hb'.1)
#print axioms Agrees.jets

end ADM.Slice.GraphFlux.ProperNormal
