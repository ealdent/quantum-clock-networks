import Formal.RingCap

/-!
Rank-one frames are concrete single-site instruments. A one-way scheme
measures all non-hub sites, transmits their classical labels, and then
chooses the hub frame. Rank-one rows may include outcomes that never
occur on the signal.
-/
noncomputable section
namespace RingFrames
open RingGram RingTrace RingObservation RingAffine RingCap RingRun RingInstruments Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

variable {I A E J K : Type} [Fintype I] [DecidableEq K] {f : I → K → ℂ}

def Frame (f : I → K → ℂ) := ∑ i, pureBlock (f i) = 1

theorem entry : Frame f ↔ ∀ x y, (∑ i, conj (f i x) * f i y) = if x = y then 1 else 0 := by
  unfold Frame
  constructor
  · intro h x y
    simpa only [Matrix.sum_apply,pure_apply,Matrix.one_apply] using congrArg (fun m => m x y) h
  · intro h
    ext x y
    simpa only [Matrix.sum_apply,pure_apply,Matrix.one_apply] using h x y

theorem transport [DecidableEq A] (h : Frame f) (k : A ≃ K) (g : A → ℂ) (unit : ∀ a, ‖g a‖ = 1) :
    Frame (fun i a => g a * f i (k a)) := by
  refine entry.mpr ?_
  intro x y
  calc
    _ = conj (g x) * g y * ∑ i, conj (f i (k x)) * f i (k y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
    _ = _ := by
      rw [entry.mp h]
      by_cases eq : x = y
      · subst y
        simp [star_square,unit]
      · simp [eq]

variable [Fintype E] [DecidableEq E] [Nonempty E] [Fintype J] [Fintype K]
    {e : Basis E J K} {R : RingHaar.Ring E}

def braMap (f : K → ℂ) := Matrix.of (fun (_ : Fin 1) k => f k)

omit [Fintype K] [DecidableEq K] in
theorem bra_effect (f : K → ℂ) : gram (braMap f) = pureBlock f := by
  ext i j
  simp [gram_apply,braMap,pure_apply]

omit [Nonempty E] in
theorem measure {M : States E K} (ok : Positive M) {a : E} (fresh : M a = 1)
    (frame : Frame f)
    (after : ∀ i, Perfect e R (Function.update M a (pureBlock (f i)))) :
    Perfect e R M := by
  let N (i : I) := Function.update M a (pureBlock (f i))
  have pass (i : I) : Change a M (N i) := fun j hj => Function.update_of_ne hj _ _
  have at_a (i : I) : N i a = pureBlock (f i) := Function.update_self _ _ _
  have sum : ∑ i, N i a = M a := by simp only [at_a,fresh]; exact frame
  unfold Perfect
  rw [← cap_sum e pass sum]
  apply Procedure.act (a := a) (O := fun _ => Fin 1) (1 : Mat K) (fun i => braMap (f i)) ok
    _ _ _ pass after
  · simp [gram,fresh]
  · simp only [bra_effect,show ∑ i, pureBlock (f i) = 1 from frame,Matrix.one_mul]
  · intro i
    rw [at_a,Matrix.mul_one,bra_effect]

def pending (h : E) (s : Finset E) (u : Rows E K) : States E K :=
  fun i => if i = h ∨ i ∈ s then 1 else pureBlock (u i)

omit [Fintype E] [Nonempty E] in
theorem positive (h : E) (s : Finset E) (u : Rows E K) : Positive (pending h s u) := by
  intro i
  unfold pending
  split
  · exact PosSemidef.one
  · rw [pure_gram]
    exact posSemidef_conjTranspose_mul_self _

theorem one_way [Nonempty I] [Fintype A] (h : E) (F : E → I → K → ℂ)
    (localFrames : ∀ j, j ≠ h → Frame (F j))
    (G : (E → I) → A → K → ℂ) (finalFrame : ∀ r, Frame (G r))
    (hit : ∀ r i, ∃ U, Aligned (signal e (Function.update (fun j => F j (r j)) h (G r i))) U) :
    Perfect e R (identity E K) := by
  let u (r : E → I) (j : E) := F j (r j)
  have go (s : Finset E) (out : h ∉ s) (r : E → I) : Perfect e R (pending h s (u r)) := by
    induction s using Finset.induction_on generalizing r with
    | empty =>
      apply measure (positive h ∅ (u r)) (a := h) (by simp [pending]) (finalFrame r)
      intro i
      obtain ⟨U,d⟩ := hit r i
      have eq : Function.update (pending h ∅ (u r)) h (pureBlock (G r i)) =
          RingObservation.rank (Function.update (u r) h (G r i)) := by
        funext j
        by_cases a : j = h
        · subst j; simp [RingObservation.rank]
        · simp [RingObservation.rank,pending,a]
      rw [eq]
      exact finish _ U d
    | @insert a s ha ih =>
      have ah : a ≠ h := by rintro rfl; exact out (Finset.mem_insert_self _ _)
      apply measure (positive _ _ _) (a := a) (by simp [pending]) (localFrames a ah)
      intro i
      have eq : Function.update (pending h (insert a s) (u r)) a (pureBlock (F a i)) =
          pending h s (u (Function.update r a i)) := by
        funext j
        by_cases b : j = a
        · subst j; simp [u,pending,ah,ha]
        · simp [b,u,pending]
      rw [eq]
      exact ih (fun z => out (Finset.mem_insert_of_mem z)) _
  let r : E → I := fun _ => Classical.arbitrary I
  have eq : pending h (Finset.univ.erase h) (u r) = identity E K := by
    funext i
    by_cases d : i = h <;> simp [pending,d,identity]
  exact eq ▸ go _ (Finset.notMem_erase _ _) r

end RingFrames
