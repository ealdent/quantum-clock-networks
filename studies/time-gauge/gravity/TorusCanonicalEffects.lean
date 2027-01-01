import TorusCanonicalEffectsWeight
import TorusCanonicalEffectsLaw

/-! # State-independent, finite physical measurements

The apparatus implements a completely positive, subunital linear map.
A failure effect completes any finite POVM without changing its success effects.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllOcc neutral End momentum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
open Fock.Convention (convert)
open Pair.Sample (Positive ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E}
  {D : Layout J} (P : Apparatus ρ w D)
variable {ι : Type*} [Fintype ι]

theorem detector_block {A : Finset Site} {M : ι → ι → instruments}
    (hp : ∀ i j, Supported A (M i j).val)
    (ha : BlockPos (fun i j => (M i j).val)) {m : ℕ} (hm : Disjoint A (Pair.band m))
    (n : ℕ) : BlockPos (fun i j => (Stationary.detector w (M i j) n m).val) := by
  simp only [Stationary.detector,Control.detector_val,Bernstein.blend]
  refine block_sum (B:=fun k i j => Bernstein.W (Pointer.read m).val n k *
    (Stationary.installed s c (M i j) (Control.decoder w (Bernstein.node n k))).val) ?_
  intro k
  let t := Control.decoder w (Bernstein.node n k)
  refine bernstein_block ?_ (Pointer.read_sa m) (Pointer.norm_read_val m) ?_ n k
  · simp only [Stationary.installed,install_apply s c _ (hp _ _)]
    exact observe_block _ ha
  · intro i j
    exact separate (install_support s c t.val (hp i j)) (Pointer.supported m).1 hm

/-- Complete positivity in the finite-matrix quadratic-form characterization. -/
theorem fixed_block (h : ℝ) {B : ι → ι → Device} (hb : BlockPos B) :
    BlockPos (fun i j => (P.fixed h (B i j)).val) :=
  detector_block (M:=fun i j => P.encoded h (B i j))
    (fun i j => P.encoded_support h (B i j)) (P.encoded_block h hb)
    (P.schedule.disjoint h) (P.degree h)

theorem value_block (h : ℝ) (β : ScaleTT.Frame) (t : Reading a)
    {B : ι → ι → Device} (hb : BlockPos B) :
    BlockPos (fun i j => P.value h β t (B i j)) :=
  observe_block _ (P.fixed_block h hb)

#print axioms detector_block
#print axioms fixed_block
#print axioms value_block
#print axioms povm
#print axioms clock_povm
#print axioms law_limit
#print axioms event_limit
end ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
