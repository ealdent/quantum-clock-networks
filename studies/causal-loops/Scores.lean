import Init
/-!
The finite comparison in the upper bound of Theorem 9.
Angles are indexed by readers. The joint rotated readout has outcomes w,
with unnormalized correct contributions f i w for each rotated clock test.
The inputs are the per-reader inequality (individual success dominates
simultaneous success, with the individual score rotation invariant) and
a conditional upper bound on the sum for a single clock state.
The scalar argument requires neither independent outcomes nor equal scores.
No compactness, integrals or state representation are formalized here.
-/
namespace ScoreBound
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]
variable {A B : Type}

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem plusSum (l : List A) (f g : A → R) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; grind

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem transpose (l : List A) (w : List B) (f : A → B → R) :
    (l.map (fun a => (w.map (f a)).sum)).sum =
    (w.map (fun b => (l.map (fun a => f a b)).sum)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.map_cons, List.sum_cons]; grind
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (plusSum w (f a) (fun b => (l.map (fun i => f i b)).sum)).symm

theorem sumBound (l : List A) (f g : A → R) (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp; grind
  | cons a l ih =>
    have hh := h a (by simp)
    have ht := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    simp only [List.map_cons,List.sum_cons]; grind

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem scaleSum (l : List A) (p : A → R) (s : R) :
    (l.map (fun i => p i * s)).sum = (l.map p).sum * s := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil]; grind
  | cons a l ih => simp only [List.map_cons,List.sum_cons]; grind

theorem rotatedBound (l : List A) (w : List B) (f : A → B → R)
    (p : B → R) (joint cap : R)
    (normalized : (w.map p).sum = 1)
    (individual : ∀ i ∈ l, joint ≤ (w.map (f i)).sum)
    (conditional : ∀ b ∈ w, (l.map (fun i => f i b)).sum ≤ p b * cap) :
    (l.map (fun _ => joint)).sum ≤ cap := by
  have h := sumBound l (fun _ => joint) (fun i => (w.map (f i)).sum) individual
  rw [transpose l w f] at h
  have hh := sumBound w (fun b => (l.map (fun i => f i b)).sum) (fun b => p b * cap) conditional
  rw [scaleSum w p cap, normalized] at hh
  grind

end ScoreBound
