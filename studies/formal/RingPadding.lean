import Formal.RingStation
import Formal.RingMemory

/-!
A station receives just two probe qubits and its own Bell halves.
Writing a common array of slots at every site adds only local zeros.
Appending zeros is an isometry. Discarding unused slots is a complete
channel that recovers every true basis test after that embedding.
-/
noncomputable section
namespace RingPadding
open RingStation RingGraph RingTensor RingGram RingChannel RingImplementation
open RingMemory RingObservation RingProduct RingRun Matrix
open scoped ComplexOrder MatrixOrder

variable {E L : Type} [DecidableEq E] (X : Links E L) (i : E)

abbrev Port := (Bit × Bit) × ({k // hit X i k} → Bit)
abbrev Spare := {k // ¬ hit X i k} → Bit

def read (x : Input L) : Port X i := (x.1,fun k => x.2 k)
def rest (x : Input L) : Spare X i := fun k => x.2 k

def pad (x : Port X i) : Input L := (x.1,fun k => if h : hit X i k then x.2 ⟨k,h⟩ else 0)

def actual (R : RingHaar.Ring E) (s : Finset E) (u : Aux L) : Port X i :=
  ((value s i,value s (R.next.symm i)),fun k => u k)

theorem recover (x : Port X i) : read X i (pad X i x) = x := by
  refine Prod.ext rfl ?_
  funext k; simp [read,pad,k.property]

theorem empty (x : Port X i) : rest X i (pad X i x) = 0 := by
  funext k; simp [rest,pad,k.property]

theorem physical (R : RingHaar.Ring E) (s : Finset E) (u : Aux L) :
    pad X i (actual X i R s u) = atSite R X s u i := by
  simp [pad,actual,atSite]

theorem unique (x y : Input L) (a : read X i x = read X i y)
    (b : rest X i x = rest X i y) : x = y := by
  have a' := congrArg Prod.fst a
  refine Prod.ext a' ?_
  funext k
  by_cases h : hit X i k
  · exact congrFun (congrArg Prod.snd a) ⟨k,h⟩
  · exact congrFun b ⟨k,h⟩

variable [Fintype L] [DecidableEq L]

def insert : Matrix (Input L) (Port X i) ℂ :=
  Matrix.of fun x p => if x = pad X i p then 1 else 0

theorem inserted (V : Entries (Input L)) (p q : Port X i) :
    pull (insert X i) V p q = V (pad X i p) (pad X i q) := by
  change ((insert X i)ᴴ * Matrix.of V * insert X i) p q = _
  simp [Matrix.mul_apply,insert,ite_mul,mul_ite]

theorem isometry : gram (insert X i) = 1 := by
  ext p q
  have h := inserted X i (entries 1) p q
  rw [pull_one] at h
  have inj : Function.Injective (pad X i) := Function.LeftInverse.injective (recover X i)
  simpa only [entries,Matrix.one_apply,inj.eq_iff] using h

def remove (w : Spare X i) : Matrix (Port X i) (Input L) ℂ :=
  Matrix.of fun p x => if p = read X i x ∧ w = rest X i x then 1 else 0

def discard : Map (Input L) (Port X i) := ∑ w, pull (remove X i w)

theorem removed (V : Entries (Port X i)) (x y : Input L) :
    discard X i V x y =
    if rest X i x = rest X i y then V (read X i x) (read X i y) else 0 := by
  have e (w) : pull (remove X i w) V x y =
      if w = rest X i x then
        (if w = rest X i y then V (read X i x) (read X i y) else 0) else 0 := by
    change ((remove X i w)ᴴ * Matrix.of V * remove X i w) x y = _
    by_cases a : w = rest X i x <;> by_cases b : w = rest X i y <;>
      simp [Matrix.mul_apply,remove,a,b,ite_mul,mul_ite] <;>
      split <;> rename_i h <;> simp [h]
  simp only [discard,ContinuousLinearMap.sum_apply,Finset.sum_apply,e,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

theorem unital : discard X i (entries 1) = entries 1 := by
  funext x y
  rw [removed]
  by_cases a : rest X i x = rest X i y
  · by_cases b : read X i x = read X i y
    · rw [unique X i _ _ b a,if_pos rfl]
      simp [entries]
    · have ne : x ≠ y := fun h => b (congrArg _ h)
      simp [a,b,ne,entries]
  have ne : x ≠ y := fun h => a (congrArg _ h)
  simp [a,ne,entries]

theorem positive : RingChannel.Positive (discard X i) := by
  intro V h
  have d : Matrix.of (discard X i V) = ∑ w, Matrix.of (pull (remove X i w) V) := by
    ext j k
    simp only [discard,ContinuousLinearMap.sum_apply,Matrix.sum_apply,Matrix.of_apply,
      Finset.sum_apply]
  rw [d]
  exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun w _ =>
    (pull_positive (remove X i w) _ h).nonneg)

theorem faithful (V : Entries (Port X i)) : pull (insert X i) (discard X i V) = V := by
  funext p q
  rw [inserted,removed,empty,empty,if_pos rfl,recover,recover]

def labs : Lab E (Input L) := fun j => ⟨Port X j,discard X j,positive X j⟩

theorem fresh : effects (labs X) = identity E (Input L) := by
  funext j
  exact congrArg Matrix.of (unital X j)

end RingPadding
