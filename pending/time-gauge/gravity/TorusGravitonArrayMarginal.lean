import TorusGravitonArrayExpansion

/-! # Every coordinate has the original operator-valued marginal -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.ArrayMeter
open AntiWick.Infinite (End)
open Sample (Hilbert ev ev_eq Positive raw)
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : ι → End} {m : ℕ} {x : Hilbert} {η : ℝ}

omit [Fintype ι] [DecidableEq ι] in

private theorem word_vanish (s : List ι) (i : ι) (hi : i ∈ s) (F : ι → End)
    (hz : F i = 0) : word s F = 0 := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    rw [word_cons]
    rcases List.mem_cons.mp hi with h|h
    · rw [← h,hz,zero_mul]
    · rw [ih h,mul_zero]

omit [Fintype ι] in
private theorem word_single (s : List ι) (hs : s.Nodup) (i : ι) (hi : i ∈ s) (A : End) :
    word s (fun j => if j = i then A else 1) = A := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    obtain ⟨hj,hnd⟩ := List.nodup_cons.mp hs
    rw [word_cons]
    by_cases e : j = i
    · subst j
      have hw : word s (fun j => if j = i then A else 1) = word s (fun _ => 1) :=
        word_congr fun k hk => if_neg (show k ≠ i from fun he => hj (he ▸ hk))
      rw [if_pos rfl,hw,word_one,mul_one]
    rw [if_neg e,one_mul]
    exact ih hnd ((List.mem_cons.mp hi).resolve_left (Ne.symm e))

theorem marginal (K : ι → End) (m : ℕ) (i : ι) (k : Fin (m+1)) :
    ∑ p : Outcome ι m with p i = k, measurement K m p = Sample.measurement (K i) m k := by
  let F (j : ι) (l : Fin (m+1)) :=
    if j = i then if l = k then Sample.measurement (K i) m k else 0
    else Sample.measurement (K j) m l
  have hi : i ∈ (univ : Finset ι).toList := by simp
  rw [Finset.sum_filter]
  calc
    _ = ∑ p : Outcome ι m, word univ.toList (fun j => F j (p j)) := by
      refine sum_congr rfl fun p _ => ?_
      by_cases h : p i = k
      · rw [if_pos h,measurement]
        refine word_congr fun j _ => ?_
        by_cases hj : j = i
        · subst j
          simp [F,h]
        simp [F,hj]
      rw [if_neg h]
      exact (word_vanish _ i hi _ (by simp [F,h])).symm
    _ = _ := by
      rw [expand]
      refine (word_congr ?_).trans
        (word_single _ (nodup_toList _) i hi (Sample.measurement (K i) m k))
      intro j _
      by_cases hj : j = i
      · subst j
        simp [F]
      simp only [F,if_neg hj,Sample.measurement,Sample.total]

theorem prob_marginal (K : ι → End) (m : ℕ) (x : Hilbert) (i : ι) (k : Fin (m+1)) :
    ∑ p : Outcome ι m with p i = k, prob K m x p = Sample.prob (K i) m x k := by
  unfold prob
  rw [← map_sum,marginal]
  rfl

#print axioms marginal
#print axioms prob_marginal

end ADM.Quantum.Osgood.Pair.ArrayMeter
