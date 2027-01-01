import SliceFluxDeformCurve
import SliceFluxEntry

/-! # Smooth component curves and explicit test entries -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum
open Quantum.LatticeTT (Lattice freq)
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


open Tidal (Slot)

def readSlot (i : Slot) : Data →ₗ[R] R := left (single 1 i)

theorem readSlot_apply (i : Slot) (F : Data) : readSlot i F = slot F i := by
  change dot F (single 1 i) = _
  rw [dot_sym,dot_single,one_mul]

theorem slot_ext {F G : Data} (h : ∀ i, slot F i = slot G i) : F = G := by
  apply Prod.ext <;> funext j k
  · exact h (.E j k)
  · exact h (.B j k)

abbrev Entry := Bool × I × I

def address (i : Entry) : Slot :=
  if i.1 then .B i.2.1 i.2.2 else .E i.2.1 i.2.2

private theorem read_basis (i j : Entry) :
    readSlot (address i) (single 1 (address j)) = if i=j then 1 else 0 := by
  rcases i with ⟨_|_,a,b⟩ <;> rcases j with ⟨_|_,c,d⟩ <;>
    simp [readSlot_apply,address,single,unitEntry,slot,eq_comm]

theorem slot_expand (F : Data) :
    (∑ i : Entry, slot F (address i) • single 1 (address i)) = F := by
  have main (j : Entry) : readSlot (address j)
      (∑ i : Entry, slot F (address i) • single 1 (address i)) = readSlot (address j) F := by
    simp only [map_sum,map_smul,read_basis,smul_eq_mul]
    simp [readSlot_apply]
  apply slot_ext
  intro i
  simp only [readSlot_apply] at main
  cases i with
  | E j k => exact main (false,j,k)
  | B j k => exact main (true,j,k)

theorem slot_test (F : Data) (L : Data →ₗ[R] R) :
    (∑ i : Entry, slot F (address i) * L (single 1 (address i))) = L F := by
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L (slot_expand F)

private theorem sum_variation {ι : Type} (S : Finset ι) {f : ι → ℝ → R} {g : ι → R}
    (h : ∀ i, Variation (f i) (g i)) :
    Variation (fun t => ∑ i ∈ S, f i t) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Variation.const 0
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

variable {F : ℝ → Data} {G : Data}

theorem velocity_iff :
    Velocity F G ↔ ∀ i, Variation (fun s => slot (F s) i) (slot G i) := by
  constructor
  · intro hv i
    simpa only [readSlot_apply] using hv (readSlot i)
  intro h L
  have hv (i : Entry) : Variation (fun s => slot (F s) (address i) * L (single 1 (address i)))
      (slot G (address i) * L (single 1 (address i))) := by
    simpa only [mul_zero,add_zero] using
      (h (address i)).mul (Variation.const (L (single 1 (address i))))
  simpa only [slot_test] using sum_variation Finset.univ hv

theorem Velocity.of_joint
    (hd : ∀ i x, ContDiffAt ℝ 1 (fun y : ℝ × Point => eval y.2 (slot (F y.1) i)) (0,x))
    (hv : ∀ i x, HasDerivAt (fun s => eval x (slot (F s) i)) (eval x (slot G i)) 0) :
    Velocity F G :=
  velocity_iff.mpr fun i => variation_of_contDiffAt (hd i) (hv i)

theorem flat_point (h : Spacelike T) (M N : R) (F : Data) (i : Slot) (x : Point) :
    HasDerivAt (fun s : ℝ => eval x (slot
      (rate (T+s • M) N (F+s • rate T M F) - rate (T+s • N) M (F+s • rate T N F)) i))
      0 0 := by
  simpa only [readSlot_apply,map_zero] using (flatness h M N F (readSlot i)).pointwise x

theorem flat_mean (h : Spacelike T) (M N : R) (F : Data) (L : Data →ₗ[R] R) :
    HasDerivAt (fun s : ℝ => avg (L
      (rate (T+s • M) N (F+s • rate T M F) - rate (T+s • N) M (F+s • rate T N F))))
      0 0 := by
  simpa only [map_zero] using (flatness h M N F L).average

#print axioms velocity_iff
#print axioms Velocity.of_joint
#print axioms flat_point
#print axioms flat_mean
end ADM.Slice.GraphFlux
