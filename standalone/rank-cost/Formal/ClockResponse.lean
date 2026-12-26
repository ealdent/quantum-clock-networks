import Formal.ClockOrder
import Formal.ClockHorizon

/-!
Compare two arbitrary policy choices on the same receipt pattern.
No assumption is made about the order in which the different policies
are specified. A response can only travel along a chain of receipts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

def Same {C : Type} (x : Word G B) (y : Word G C) : Prop :=
  (∀ i, x i ≠ none ↔ y i ≠ none) ∧ ∀ i j, sees x i j ↔ sees y i j

/-- All controller tables agree strictly inside radius n of i. -/
def Agree (f g : Policy G B) : V → ℕ → Prop
  | _, 0 => True
  | i, n+1 => f i = g i ∧ ∀ j, G.Adj i j → Agree f g j n

variable {f g : Policy G B} {x y : Word G B} {i : V}

omit [DecidableEq V] in
theorem reproduce (a : Honest f x) (b : Honest g y) (s : Same x y)
    (own : f i = g i) (earlier : ∀ j, sees x i j → x j = y j) : x i = y i := by
  by_cases on : x i ≠ none
  · obtain ⟨⟨m,c⟩,p⟩ := Option.ne_none_iff_exists'.mp on
    obtain ⟨⟨q,d⟩,r⟩ := Option.ne_none_iff_exists'.mp ((s.1 i).mp on)
    have e : m = q := by
      apply Subtype.ext
      funext j
      have u : slot x i j = slot y i j := by
        by_cases l : sees x i j
        · rw [a.contents _ _ l,b.contents _ _ ((s.2 i j).mp l)]
          simp only [sent,earlier j l]
        exact (not_not.mp l).trans (not_not.mp (mt (s.2 i j).mpr l)).symm
      rw [slot,slot,p,r] at u
      exact u
    rw [p,r,a.output _ _ _ p,b.output _ _ _ r,e,own]
  exact (not_not.mp on).trans (not_not.mp (mt (s.1 i).mpr on)).symm

omit [DecidableEq V] in
theorem ranked_chain {r : V → ℕ} (rank : ∀ i j, sees x i j → r j < r i)
    {t : List V} (h : chain (i :: t) x) :
    (i :: t).Nodup ∧ ∀ j ∈ t, r j < r i := by
  induction t generalizing i with
  | nil => simp
  | cons k t ih =>
    rw [chain] at h
    obtain ⟨n,z⟩ := ih h.2.2
    have klt := rank i k (h.2.1 k rfl)
    have m : ∀ j ∈ k :: t, r j < r i := by
      intro j a
      rcases List.mem_cons.mp a with e|q
      · rw [e]; exact klt
      exact (z j q).trans klt
    exact ⟨List.nodup_cons.mpr ⟨fun hi => lt_irrefl _ (m i hi),n⟩,m⟩

omit [DecidableEq V] in
theorem response_depth (a : Honest f x) (b : Honest g y) (s : Same x y) (order : Ranked x)
    {n : ℕ} (near : Agree f g i n) (effect : x i ≠ y i) : depth i n x := by
  induction n generalizing i with
  | zero =>
    have on : x i ≠ none := by
      intro h
      have e := (s.1 i).not.mp (not_not.mpr h)
      exact effect (h.trans (not_not.mp e).symm)
    exact ⟨[],rfl,by simp,by simp [chain,on]⟩
  | succ n ih =>
    rw [Agree] at near
    have miss : ¬∀ j, sees x i j → x j = y j := fun prior =>
      effect (reproduce a b s near.1 prior)
    push_neg at miss
    obtain ⟨j,h,d⟩ := miss
    obtain ⟨t,len,_,k⟩ := ih (near.2 j (sees_adj h)) d
    have c : chain (i :: j :: t) x := by
      rw [chain]
      exact ⟨sees_active h,fun l e => (Option.some.inj e) ▸ h,k⟩
    obtain ⟨r,m⟩ := order
    exact ⟨j :: t,by simp [len],(ranked_chain m c).1,c⟩

variable [Fintype V] [Fintype B]

def decode (f : Policy G B) (z : Diagram G univ) := ((forget f univ).symm z).val

omit [Fintype B] in
theorem decode_clean (f : Policy G B) (z : Diagram G univ) :
    Grow f univ (blank G B) (decode f z) := ((forget f univ).symm z).property

omit [Fintype B] in
theorem decode_shape (f : Policy G B) (z : Diagram G univ) : Same (decode f z) z.val := by
  have e := (forget f univ).apply_symm_apply z
  let t := (forget f univ).symm z
  constructor
  · intro i; exact (forget_on t i).symm.trans (by rw [show forget f univ t = z from e])
  intro i j; exact (forget_sees t i j).symm.trans (by rw [show forget f univ t = z from e])

omit [Fintype B] in
def law (z : Diagram G (univ : Finset V)) : ℝ := wave (fixed G) univ z.val ^ 2

theorem decode_weight (f : Policy G B) (z : Diagram G univ) :
    wave f univ (decode f z) ^ 2 = law z := by
  have h := policy_independent ((forget f univ).symm z)
  rw [Equiv.apply_symm_apply] at h
  exact congrArg (· ^ 2) h

theorem law_sum (f : Policy G B) (P : Word G B → Prop) :
    chance f P = ∑ z : Diagram G univ, if P (decode f z) then law z else 0 := by
  rw [chance_sum]
  symm
  have inj : Function.Injective (decode (G := G) f) :=
    Subtype.val_injective.comp (forget f univ).symm.injective
  apply Fintype.sum_of_injective (decode f) inj
  · intro x n
    have d : ¬Grow f univ (blank G B) x := by
      intro p
      exact n ⟨forget f univ ⟨x,p⟩,by simp [decode]⟩
    simp [wave_off d]
  intro z
  rw [decode_weight]

omit [Fintype B] in
theorem normalized (G : SimpleGraph V) : ∑ z : Diagram G univ, law z = 1 := by
  simpa only [if_true,chance_all] using (law_sum (fixed G) (fun _ => True)).symm

omit [Fintype B] in
theorem common_pattern (f g : Policy G B) (z : Diagram G univ) :
    Same (decode f z) (decode g z) := by
  obtain ⟨a,b⟩ := decode_shape f z
  obtain ⟨k,l⟩ := decode_shape g z
  exact ⟨fun i => (a i).trans (k i).symm,fun i j => (b i j).trans (l i j).symm⟩

theorem outcome_bound {d n : ℕ} (deg : ∀ j, (hood G j).card ≤ d) (near : Agree f g i n)
    (P : Option (View G B i × B) → Prop) :
    |chance f (fun x => P (x i)) - chance g (fun x => P (x i))| ≤ tailBound d n := by
  apply le_trans _ (horizon f deg i n)
  rw [law_sum,law_sum g,law_sum f,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun z _ => ?_
  have nn : 0 ≤ law z := sq_nonneg _
  by_cases hit : depth i n (decode f z)
  · rw [if_pos hit]
    split_ifs <;> simp [abs_of_nonneg nn,nn]
  have e : decode f z i = decode g z i := by
    by_contra k
    exact hit (response_depth (decode_clean _ _).honest (decode_clean _ _).honest
      (common_pattern f g z) (decode_clean _ _).ranked near k)
  rw [if_neg hit,e]
  simp

end ClockNetwork
