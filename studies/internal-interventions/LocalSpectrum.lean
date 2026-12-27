import Init

/-!
Locality certificate for functions of a subset. A list encodes a set by
membership. Its order and repetitions carry no information for local terms.
The codomain can be one coordinate of a vector or operator expression.
-/

namespace LocalSpectrum

open Lean.Grind

variable {V R : Type} [CommRing R]

def LocalOn (support : List V) (f : List V → R) : Prop :=
  ∀ xs ys, (∀ i ∈ support, i ∈ xs ↔ i ∈ ys) → f xs = f ys

/-- Finite sums of terms supported on at most k sites. -/
inductive Degree (k : Nat) : (List V → R) → Prop where
  | atom {f : List V → R} (support : List V) (size : support.length ≤ k)
      (dep : LocalOn support f) : Degree k f
  | add {f g : List V → R} (left : Degree k f) (right : Degree k g) :
      Degree k (fun s => f s + g s)

variable {f g : List V → R} {k : Nat}

theorem respects_sets (h : Degree k f) {xs ys : List V}
    (same : ∀ i, i ∈ xs ↔ i ∈ ys) : f xs = f ys := by
  induction h with
  | atom _ _ dep => exact dep _ _ (fun i _ => same i)
  | add _ _ a b => simp only [a, b]

variable [DecidableEq V]

def removeSite (i : V) (s : List V) := s.filter (fun j => decide (j ≠ i))

def diff (i : V) (f : List V → R) (s : List V) : R := f (i :: removeSite i s) - f (removeSite i s)

theorem diff_degree (h : Degree (k+1) f) (i : V) : Degree k (diff i f) := by
  classical
  induction h with
  | @atom g support size dep =>
    by_cases m : i ∈ support
    · apply Degree.atom (support.erase i)
      · rw [List.length_erase_of_mem m]; omega
      · intro xs ys same
        have eq : ∀ j ∈ support, j ≠ i → (j ∈ xs ↔ j ∈ ys) := by
          intro j hj ne
          exact same j ((List.mem_erase_of_ne ne).mpr hj)
        unfold diff
        have top : g (i :: removeSite i xs) = g (i :: removeSite i ys) := by
          apply dep
          intro j hj
          by_cases ji : j = i
          · simp [ji]
          · simp [removeSite, ji, eq j hj ji]
        rw [top]
        have bottom : g (removeSite i xs) = g (removeSite i ys) := by
          apply dep
          intro j hj
          by_cases ji : j = i
          · simp [ji, removeSite]
          · simp [removeSite, ji, eq j hj ji]
        rw [bottom]
    · have zero : ∀ s, diff i g s = 0 := by
        intro s
        have eq : g (i :: removeSite i s) = g (removeSite i s) := by
          apply dep
          intro j hj
          have ne : j ≠ i := fun he => m (he ▸ hj)
          simp [ne]
        unfold diff
        rw [eq]
        grind
      exact Degree.atom [] (Nat.zero_le _) (fun x y _ => (zero x).trans (zero y).symm)
  | @add g h _ _ ih jh =>
    have eq : diff i (fun s => g s + h s) = (fun s => diff i g s + diff i h s) := by
      funext s
      unfold diff
      grind
    rw [eq]
    exact Degree.add ih jh

omit [DecidableEq V] in
theorem degree_zero (h : Degree 0 f) (xs : List V) : f xs = f [] := by
  induction h with
  | atom support size dep =>
    have z : support = [] := List.length_eq_zero_iff.mp (by omega)
    subst support
    exact dep _ _ (by simp)
  | add _ _ a b => simp only [a, b]

/- Tests need only use sets represented without duplicates. The conclusion
holds for every list and therefore every finite subset. -/
omit [DecidableEq V] in
theorem vanishing (h : Degree k f)
    (test : ∀ s, s.Nodup → s.length ≤ k → f s = 0) : ∀ xs, f xs = 0 := by
  classical
  induction k generalizing f with
  | zero =>
    intro xs
    exact (degree_zero h xs).trans (test [] (by simp) (by simp))
  | succ k ih =>
    have diff_zero : ∀ i xs, diff i f xs = 0 := by
      intro i
      apply ih (diff_degree h i)
      intro s nd len
      have sub : (removeSite i s).Sublist s := List.filter_sublist
      have n := sub.nodup nd
      have nn : (i :: removeSite i s).Nodup :=
        List.nodup_cons.mpr ⟨by simp [removeSite], n⟩
      have l : (removeSite i s).length ≤ k := Nat.le_trans sub.length_le len
      unfold diff
      rw [test _ nn (by simp; omega), test _ n (by omega)]
      grind
    intro xs
    induction xs with
    | nil => exact test [] (by simp) (by simp)
    | cons i xs prev =>
      by_cases m : i ∈ xs
      · have eq : f (i :: xs) = f xs := by
          apply respects_sets h
          intro j
          by_cases ji : j = i
          · simp [ji, m]
          · simp [ji]
        exact eq.trans prev
      · have rm : removeSite i xs = xs := by
          apply List.filter_eq_self.mpr
          intro j hj
          exact decide_eq_true (fun eq => m (eq ▸ hj))
        have e := diff_zero i xs
        unfold diff at e
        rw [rm, prev] at e
        grind

variable {A : Type}

def total (as : List A) (term : A → List V → R) (xs : List V) : R :=
  as.foldr (fun a z => term a xs + z) 0

omit [DecidableEq V] in
theorem sum_degree (as : List A) (term : A → List V → R)
    (locality : ∀ a ∈ as, Degree k (term a)) : Degree k (total as term) := by
  induction as with
  | nil => exact Degree.atom [] (Nat.zero_le _) (fun _ _ _ => rfl)
  | cons a as ih =>
    exact Degree.add (locality a (List.mem_cons_self ..))
      (ih (fun b hb => locality b (List.mem_cons_of_mem _ hb)))

omit [DecidableEq V] in
theorem sum_vanishing (as : List A) (term : A → List V → R) (support : A → List V)
    (size : ∀ a ∈ as, (support a).length ≤ k)
    (dep : ∀ a ∈ as, LocalOn (support a) (term a))
    (test : ∀ s, s.Nodup → s.length ≤ k → total as term s = 0) :
    ∀ xs, total as term xs = 0 :=
  vanishing (sum_degree as term
    (fun a ha => Degree.atom _ (size a ha) (dep a ha))) test

omit [DecidableEq V] in
theorem neg_degree (h : Degree k f) : Degree k (fun s => -f s) := by
  induction h with
  | atom support size dep =>
    exact Degree.atom support size (fun xs ys same => congrArg Neg.neg (dep xs ys same))
  | @add u v _ _ a b =>
    have eq : (fun s => -(u s + v s)) = (fun s => -u s + -v s) := by
      funext s
      grind
    rw [eq]
    exact Degree.add a b

omit [DecidableEq V] in
theorem agrees (a : Degree k f) (b : Degree k g)
    (test : ∀ s, s.Nodup → s.length ≤ k → f s = g s) (xs : List V) : f xs = g xs := by
  have eq : f xs + -g xs = 0 := by
    apply vanishing (Degree.add a (neg_degree b)) _ xs
    intro s nd len
    have t := test s nd len
    grind
  grind

def affine (sites : List V) (base : R) (increment : V → R) (s : List V) : R :=
  base + total sites (fun i xs => if i ∈ xs then increment i else 0) s

theorem additivity (h : Degree k f) (hk : 1 ≤ k) (sites : List V)
    (base : R) (increment : V → R)
    (test : ∀ s, s.Nodup → s.length ≤ k → f s = affine sites base increment s) :
    ∀ xs, f xs = affine sites base increment xs := by
  have lin : Degree k (affine sites base increment) := by
    apply Degree.add (Degree.atom [] (Nat.zero_le _) (fun _ _ _ => rfl))
    apply sum_degree
    intro i _
    apply Degree.atom [i] hk
    intro s t same
    simp only [same i (List.mem_cons_self ..)]
  exact agrees h lin test

omit [DecidableEq V] in
theorem vector_vanishing {X : Type} (F : List V → X → R)
    (locality : ∀ x, Degree k (fun s => F s x))
    (test : ∀ s, s.Nodup → s.length ≤ k → F s = (fun _ => 0)) :
    ∀ xs, F xs = (fun _ => 0) := by
  intro xs
  funext x
  exact vanishing (locality x)
    (fun s nd len => congrFun (test s nd len) x) xs

end LocalSpectrum
