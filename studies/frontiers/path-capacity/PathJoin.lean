import Frontiers.path_capacity.extensions.BuresSegment

/-! Append one segment, bounding the distance across the join. The
parameter counts labels, while the second coordinate counts length.
The two may disagree even for exact interpolation, e.g. repeated labels. -/
namespace PathMoments
open Matrix SignalInfo SignalRead Real
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]
open PathCode
variable {n : ℕ}

structure Track (R : Ensemble (n+1) E) where
  f : ℝ → CMat E
  c : Continuous f
  ps : ∀ x, (f x).PosSemidef
  tr : ∀ x, (f x).trace = 1
  nodes : ∀ i, f (i.val:ℝ) = R.state i
  s : ℝ → ℝ
  zero : s 0 = 0
  last : s n = PathCode.cost R
  control : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ n → turn (f x) (f y) ≤ s y - s x

def dropEnd (R : Ensemble (n+1+1) E) : Ensemble (n+1) E where
  state i := R.state i.castSucc
  ps _ := R.ps _
  tr _ := R.tr _

def jump (R : Ensemble (n+1+1) E) :=
  turn ((dropEnd R).state (Fin.last n)) (R.state (Fin.last (n+1)))

theorem add_step (R : Ensemble (n+1+1) E) :
    PathCode.cost R = PathCode.cost (dropEnd R) + jump R := by
  rw [PathCode.cost,Fin.sum_univ_castSucc]
  rfl

theorem start_track (R : Ensemble (0+1) E) : Nonempty (Track R) := by
  refine ⟨⟨fun _ => R.state 0,continuous_const,fun _ => R.ps _,fun _ => R.tr _,
    fun i => ?_,fun _ => 0,rfl,?_,?_⟩⟩
  · rw [show i = 0 by omega]
  · simp [PathCode.cost]
  · intro x y _ _ _
    rw [turn_self (R.ps _) (R.tr _),sub_self]

variable [Nonempty E]

theorem append_track (R : Ensemble (n+1+1) E) (T : Track (dropEnd R)) :
    Nonempty (Track R) := by
  let u := Fin.last (n+1)
  have last : T.f n = (dropEnd R).state (Fin.last n) := T.nodes (Fin.last n)
  have k : turn (T.f n) (R.state u) = jump R := by rw [last]; rfl
  have h : 0 ≤ jump R := arccos_nonneg _
  obtain ⟨g,c,p,q,z,w,b⟩ := segment (T.ps n) (R.ps u) (T.tr n) (R.tr u)
  rw [k] at w b
  let a : ℝ → ℝ := fun x => jump R * (x - n)
  have a0 : a n = 0 := by simp [a]
  have a1 : a ((n:ℝ)+1) = jump R := by simp [a]
  have mono : Monotone a := fun _ _ e => mul_le_mul_of_nonneg_left (sub_le_sub_right e _) h
  let f := fun x => if x ≤ (n:ℝ) then T.f x else g (a x)
  let s := fun x => if x ≤ (n:ℝ) then T.s x else T.s n + a x
  have l (x : ℝ) (v : x ≤ n) : f x = T.f x ∧ s x = T.s x := by simp [f,s,v]
  have r (x : ℝ) (v : n ≤ x) : f x = g (a x) ∧ s x = T.s n + a x := by
    rcases v.eq_or_lt with m|m
    · rw [← m];simp [f,s,a0,z]
    simp [f,s,m.not_ge]
  have ps (x : ℝ) : (f x).PosSemidef := by
    unfold f
    split
    · exact T.ps _
    exact p _
  have tr (x : ℝ) : (f x).trace = 1 := by
    unfold f
    split
    · exact T.tr _
    exact q _
  refine ⟨⟨f,?_,ps,tr,?_,s,?_,?_,?_⟩⟩
  · have ca : Continuous a := by unfold a;fun_prop
    exact T.c.if_le (c.comp ca) continuous_id continuous_const
      (by intro x hx; change x = (n:ℝ) at hx; rw [hx,a0,z])
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last,Nat.cast_add,Nat.cast_one,(r _ (by linarith)).1,a1,w]
    · change f (j.val:ℝ) = (dropEnd R).state j
      rw [(l _ (by exact_mod_cast (Nat.le_of_lt_succ j.isLt))).1,T.nodes]
  · rw [(l 0 (by positivity)).2,T.zero]
  · rw [Nat.cast_add,Nat.cast_one,(r _ (by linarith)).2,a1,T.last,add_step R]
  · intro x y lo xy hi
    rw [Nat.cast_add,Nat.cast_one] at hi
    rcases le_total y n with le|ge
    · rw [(l x (xy.trans le)).1,(l x (xy.trans le)).2,(l y le).1,(l y le).2]
      exact T.control x y lo xy le
    rw [(r y ge).1,(r y ge).2]
    have stop := (mono hi).trans_eq a1
    rcases le_total (n:ℝ) x with v|v
    · rw [(r x v).1,(r x v).2,b _ _ (a0.ge.trans (mono v)) (mono xy) stop]
      linarith
    rw [(l x v).1,(l x v).2]
    have m := b _ _ a0.ge (mono ge) stop
    rw [a0,z,sub_zero] at m
    linarith [turn_triangle (T.ps x) (T.ps n) (p (a y)) (T.tr x) (T.tr n) (q (a y)),
      T.control x n lo v le_rfl]

theorem follow (R : Ensemble (n+1) E) : Nonempty (Track R) := by
  induction n with
  | zero => exact start_track R
  | succ n ih => exact append_track R (ih (dropEnd R)).some

end
end PathMoments
