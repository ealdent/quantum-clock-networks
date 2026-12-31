import SliceFluxSweep

/-! # Two sufficiently small moves stay admissible and within the sine window -/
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

def admissible (c : ℝ) (T : R) (n m : ℕ) :=
  Safe c T (amount n) ∧ Safe c (stepHeight c T (amount n)) (amount m)

def settled (c : ℝ) (a : Rig) (n m : ℕ) :=
  step c (step c a (amount n)) (amount m)

theorem admissible.final {n m : ℕ} (h : admissible c T n m) :
    Spacelike (stepHeight c (stepHeight c T (amount n)) (amount m)) :=
  (h.2.finish (amount_pos m).le).space

theorem small_sweep (h : Charted c a.1) (hx : ‖x‖=1)
    (he : |reading k x i a.1 a.2| < 8) :
    ∀ᶠ n in atTop, DifferentiableAt ℝ (sweep k x i c a (amount n)) 0 ∧
      ∀ᶠ m in atTop, admissible c a.1 n m ∧ |sweep k x i c a (amount n) (amount m)| < 8 := by
  rw [← normal_value k x i c a] at he
  have ht := (normal_deriv (a:=a) h.space k hx i c).continuousAt.abs.tendsto.comp amount_zero
  filter_upwards [ht.eventually (gt_mem_nhds he),h.safe] with n hn hs
  have hb := hs.finish (amount_pos n).le
  have hd := normal_inner (a:=a) hb.space k hx i
  refine ⟨hd,?_⟩
  filter_upwards [(hd.continuousAt.abs.tendsto.comp amount_zero).eventually
    (gt_mem_nhds hn),hb.safe] with m hm hg
  exact ⟨⟨hs,hg⟩,hm⟩
#print axioms admissible.final
#print axioms small_sweep

end ADM.Slice.GraphFlux.ProperNormal
