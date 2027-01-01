import SplitLimitGrid

/-!
Signed permutations preserve the cubic lattice. The smooth pullback and
its grid restriction agree even across a wrap at a coordinate hyperplane.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

/-- The full signed permutation group of the three coordinate axes,
including both proper rotations and reflections. -/
structure Spatial where
  perm : Equiv.Perm Axis
  flip : Axis → Bool

namespace Spatial

variable (ρ : Spatial) {A : Type} [AddCommGroup A]

def read (x : Axis → A) : Axis → A :=
  fun i => if ρ.flip i then -x (ρ.perm i) else x (ρ.perm i)

def write (x : Axis → A) : Axis → A :=
  fun i => if ρ.flip (ρ.perm.symm i) then -x (ρ.perm.symm i) else x (ρ.perm.symm i)

theorem read_write (x : Axis → A) : ρ.read (ρ.write x) = x := by
  funext i
  cases h : ρ.flip i <;> simp [read, write, h]

theorem write_read (x : Axis → A) : ρ.write (ρ.read x) = x := by
  funext i
  cases h : ρ.flip (ρ.perm.symm i) <;> simp [read, write, h]

theorem read_add (x y : Axis → A) : ρ.read (x+y) = ρ.read x + ρ.read y := by
  funext i
  cases h : ρ.flip i <;> simp [read, h, add_comm]

def sites (n : ℕ) : Equiv.Perm (Site n) where
  toFun := ρ.read
  invFun := ρ.write
  left_inv := ρ.write_read
  right_inv := ρ.read_write

theorem read_rot (n : ℕ) (k : Offset) : ρ.read (rot n k) = rot n (ρ.read k) := by
  funext i
  cases h : ρ.flip i <;> simp [read, rot, h]

theorem read_offset (n : ℕ) (k : Offset) : ρ.read (offset n k) = offset n (ρ.read k) := by
  funext i
  cases h : ρ.flip i <;> simp [read, offset, h]

theorem write_offset (n : ℕ) (k : Offset) : ρ.write (offset n k) = offset n (ρ.write k) := by
  funext i
  cases h : ρ.flip (ρ.perm.symm i) <;> simp [write, offset, h]

theorem read_arm (i : Axis) (r : Radius) (n : ℕ) :
    ρ.read (arm (ρ.perm i) r n) = if ρ.flip i then -(arm i r n) else arm i r n := by
  funext j
  by_cases hij : i = j
  · subst j
    cases h : ρ.flip i <;> simp [read, arm, h]
  · cases ρ.flip i <;> cases hj : ρ.flip j <;> simp [read, arm, hj, hij]

theorem read_axis (i : Axis) (c : ℝ) :
    ρ.read (c • axis (ρ.perm i)) = if ρ.flip i then -(c • axis i) else c • axis i := by
  funext j
  by_cases hij : i = j
  · subst j
    cases h : ρ.flip i <;> simp [read, axis, h]
  · cases ρ.flip i <;> cases hj : ρ.flip j <;> simp [read, axis, hj, hij]

def move (u : Near) : Near where
  steps n := ρ.write (u.steps n)
  small := by
    simp only [← write_offset]
    apply tendsto_pi_nhds.mpr
    intro i
    have hi := tendsto_pi_nhds.mp u.small (ρ.perm.symm i)
    cases h : ρ.flip (ρ.perm.symm i)
    · simpa only [write, h, Bool.false_eq_true, if_false] using hi
    · simpa only [write, h, if_true, Pi.zero_apply, neg_zero] using hi.neg

def pull (f : R) : R := ⟨fun x => eval (ρ.read x) f, by
  apply (smooth f).comp
  apply contDiff_pi.mpr
  intro i
  cases h : ρ.flip i
  · simpa only [read, h, Bool.false_eq_true, if_false] using
      (contDiff_apply ℝ ℝ (ρ.perm i) : ContDiff ℝ ∞ (fun x : Point => x (ρ.perm i)))
  · simpa only [read, h, if_true] using
      (contDiff_apply ℝ ℝ (ρ.perm i) : ContDiff ℝ ∞ (fun x : Point => x (ρ.perm i))).neg,
  by
    intro i x
    obtain ⟨j, rfl⟩ := ρ.perm.surjective i
    change eval (ρ.read (x + (2 * Real.pi) • axis (ρ.perm j))) f = eval (ρ.read x) f
    rw [read_add, read_axis]
    cases ρ.flip j
    · exact periodic f j _
    · exact (periodic f j).neg _⟩

theorem sample_pull (n : ℕ) (f : R) (s : Site n) :
    sample n (ρ.pull f) s = sample n f (ρ.read s) := by
  change eval (ρ.read (offset n (lift n s))) f = eval (offset n (lift n (ρ.read s))) f
  rw [read_offset]
  have he : rot n (ρ.read (lift n s)) = rot n (lift n (ρ.read s)) := by
    rw [← read_rot, rot_lift, rot_lift]
  simpa only [zero_add] using eval_rot he 0 f

end Spatial

#print axioms Spatial.read_write
#print axioms Spatial.write_read
#print axioms Spatial.read_add
#print axioms Spatial.read_rot
#print axioms Spatial.read_offset
#print axioms Spatial.write_offset
#print axioms Spatial.read_arm
#print axioms Spatial.read_axis
#print axioms Spatial.move
#print axioms Spatial.pull
#print axioms Spatial.sample_pull

end ADM.SplitLimit
