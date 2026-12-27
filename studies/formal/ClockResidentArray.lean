import Formal.ClockResidentFixed

/-! All the local signs can be ordinary bits of the same specimen.
The list in this calculation enumerates a set of commuting rotations.
No site is selected on the basis of a reading elsewhere. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Panel
open Finset Axes
variable {n : ℕ}

def basisFor (l : List (Fin n)) (f : V n) := l.foldr rotate f

theorem order {l k : List (Fin n)} (p : l.Perm k) (f : V n) :
    basisFor l f = basisFor k f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg _ ih
  | swap i j l =>
    by_cases h : i = j
    · rw [h]
    · exact commute (Ne.symm h) (basisFor l f)
  | trans _ _ x y => exact x.trans y

theorem size (l : List (Fin n)) (f : V n) : Law.mass (basisFor l f) = Law.mass f := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (Axes.norm i (basisFor l f)).trans ih

theorem untouched (l : List (Fin n)) (i : Fin n) (hi : i ∉ l) (f : V n) :
    basisFor l ((fixed i).O f) = (fixed i).O (basisFor l f) := by
  induction l with
  | nil => rfl
  | cons j t ih =>
    simp at hi
    exact (congrArg (rotate j) (ih hi.2)).trans (commute_o (Ne.symm hi.1) _)

theorem diagonal (l : List (Fin n)) (nl : l.Nodup) (i : Fin n) (hi : i ∈ l) (f : V n) :
    basisFor l ((fixed i).O f) = Z i (basisFor l f) := by
  induction l with
  | nil => simp at hi
  | cons j t ih =>
    obtain ⟨hj,nt⟩ := List.nodup_cons.mp nl
    rcases List.mem_cons.mp hi with rfl|ht
    · exact (congrArg (rotate _) (untouched t _ hj f)).trans (swap_axes _ _)
    · have ne : j ≠ i := by intro e; exact hj (e.symm ▸ ht)
      exact (congrArg (rotate j) (ih nt ht)).trans (commute_z ne _)

theorem halves (l : List (Fin n)) (f g : V n) :
    basisFor l (fun z => (f z + g z)/2) = fun z => (basisFor l f z + basisFor l g z)/2 := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    funext z
    change rotate i (basisFor t _) z = (rotate i (basisFor t f) z + rotate i (basisFor t g) z)/2
    rw [ih]
    simp only [rotate,Port.O,Z]
    ring

def read (f : V n) := basisFor (univ : Finset (Fin n)).toList f

theorem marginal (i : Fin n) (f : V n) :
    (∑ z, if z.1 i then 0 else Complex.normSq (read f z)) =
      Law.mass ((fixed i).plus f) := by
  let l := (univ : Finset (Fin n)).toList
  rw [← size l,Law.mass]
  refine sum_congr rfl fun z _ => ?_
  unfold Port.plus
  rw [halves,diagonal l (nodup_toList _) i (by simp [l])]
  change _ = Complex.normSq ((read f z + StillGround.sign (z.1 i) * read f z)/2)
  cases z.1 i <;> simp [StillGround.sign]

def signedCount (a : Mask n) : ℝ := ∑ i, if a i then -1 else 1

def score (f : V n) := ∑ i : Fin n, (Law.inner f ((fixed i).O f)).re

theorem simultaneous (f : V n) :
    (∑ z : Point n, signedCount z.1 * Complex.normSq (read f z)) = score f := by
  simp only [signedCount,sum_mul]
  rw [sum_comm,score]
  refine sum_congr rfl fun i _ => ?_
  have k := marginal i f
  rw [Port.born,← size (univ : Finset (Fin n)).toList f] at k
  change (∑ z, if z.1 i then 0 else Complex.normSq (read f z)) =
    ((∑ z, Complex.normSq (read f z)) + _)/2 at k
  have e (z : Point n) : (if z.1 i then (-1:ℝ) else 1) * Complex.normSq (read f z) =
      2 * (if z.1 i then 0 else Complex.normSq (read f z)) - Complex.normSq (read f z) := by
    cases z.1 i <;> simp
    ring
  simp only [e,sum_sub_distrib,← mul_sum]
  linarith

end ClockNetwork.Resident.Ring.Panel
