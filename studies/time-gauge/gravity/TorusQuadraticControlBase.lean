import TorusQuadraticPointer
import TorusQuadraticBernstein

/-! # One finite-support physical detector for a target path -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Control
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral)
open Pair.Sample (signal)
open Sequence (origin)
open Bernstein (blend instBlend node cost)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n m : ℕ}

variable (w : Window u a) {F : Reading a → instruments}

def decoder (w : Window u a) (y : ℝ) : Reading a :=
  ⟨Pair.Sample.decode a y,(Pair.Sample.decode_spec w.pos.le y).1⟩

@[simp] theorem decoder_signal (t : Reading a) : decoder w (signal t.val) = t :=
  Subtype.ext (Pair.Sample.decode_signal t.property)

theorem decoder_continuous : Continuous (decoder w) := by
  have hc : Continuous (Pair.Sample.clampSignal a) :=
    continuous_const.max (continuous_id.min continuous_const)
  refine Continuous.subtype_mk (f:=Pair.Sample.decode a)
    (continuous_iff_continuousAt.mpr fun x => ?_) _
  have hp := sq_pos_of_pos (Real.cosh_pos a)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [(hc.tendsto x).eventually
    (Metric.ball_mem_nhds _ (div_pos he hp))] with y hy
  have hh := Pair.Sample.signal_gap (Pair.Sample.decode_spec w.pos.le y).1
    (Pair.Sample.decode_spec w.pos.le x).1
  rw [(Pair.Sample.decode_spec w.pos.le y).2,(Pair.Sample.decode_spec w.pos.le x).2] at hh
  rw [Real.dist_eq]
  have hd := Metric.mem_ball.mp hy
  rw [Real.dist_eq] at hd
  exact hh.trans_lt ((lt_div_iff₀' hp).mp hd)

/-- No queried time or Planck parameter appears in this operation. The
only readings used to tabulate the path are fixed at manufacture. -/
def detector (w : Window u a) (F : Reading a → instruments) (n m : ℕ) : instruments :=
  instBlend (Pointer.read m) n (fun k => F (decoder w (node n k)))

theorem detector_val (F : Reading a → instruments) (n m : ℕ) :
    (detector w F n m).val =
      blend (Pointer.read m).val n (fun k => (F (decoder w (node n k))).val) :=
  Bernstein.instBlend_val _ _ _

theorem detector_support (hp : ∀ t, Supported A (F t).val) (n m : ℕ) :
    Supported (A ∪ Pair.band m) (detector w F n m).val := by
  rw [detector_val]
  exact Bernstein.blend_supported ((Pointer.supported m).1.mono Finset.subset_union_right)
    (fun k => (hp _).mono Finset.subset_union_left)

theorem detector_norm (hp : ∀ t, Supported A (F t).val) (hb : ∀ t, ‖(F t).val‖ ≤ 1)
    (hm : Disjoint A (Pair.band m)) (n : ℕ) : ‖(detector w F n m).val‖ ≤ 1 := by
  rw [detector_val]
  exact Bernstein.blend_norm (Pointer.read_sa m) (Pointer.norm_read_val m) (fun _ => hb _)
    (fun _ => Canonical.separate (hp _) (Pointer.supported m).1 hm)

theorem detector_sa (hp : ∀ t, Supported A (F t).val)
    (hs : ∀ t, IsSelfAdjoint (F t).val) (hm : Disjoint A (Pair.band m)) (n : ℕ) :
    IsSelfAdjoint (detector w F n m).val := by
  rw [detector_val]
  exact Bernstein.blend_sa (Pointer.read_sa m) (fun _ => hs _)
    (fun _ => Canonical.separate (hp _) (Pointer.supported m).1 hm)

theorem detector_star (hp : ∀ t, Supported A (F t).val)
    (hs : ∀ t, IsSelfAdjoint (F t).val) (hm : Disjoint A (Pair.band m)) (n : ℕ) :
    star (detector w F n m) = detector w F n m :=
  Subtype.ext (detector_sa w hp hs hm n).star_eq

theorem detector_dynamics (F : Reading a → instruments) (n m : ℕ) (r t : Reading a) :
    (dynamics w r t (detector w F n m)).val =
      blend (dynamics w r t (Pointer.read m)).val n
        (fun k => (dynamics w r t (F (decoder w (node n k)))).val) := by
  rw [detector,Bernstein.dynamics_blend,Bernstein.instBlend_val]

theorem detector_commute (hp : ∀ t, Supported A (F t).val)
    (hm : Disjoint A (Pair.band m)) (r t z : Reading a) :
    Commute (dynamics w r t (F z)).val (dynamics w r t (Pointer.read m)).val :=
  Canonical.separate (evolveOp_support w r t _ (hp z))
    (evolveOp_support w r t _ (Pointer.supported m).1) hm

#print axioms decoder_continuous
#print axioms detector_support
#print axioms detector_norm
#print axioms detector_sa
#print axioms detector_dynamics
end ADM.Quantum.Osgood.Quadratic.Control
