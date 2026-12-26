import Formal.RingSixSpan

/-!
Rank-one slices on the triangle. An isolated nonzero cell forces
one of two restricted directions. Two isolated cells in independent
directions use both ends. A third one is impossible.
-/
noncomputable section
namespace RingSix

def leftEnd (B : Triple ℂ) : Triple ℂ := fun j => trn (B j)

structure Pin (X : M ℂ) (B C : Triple ℂ) (i : J) : Prop where
  hit : tri X (B i) (C i) ≠ 0
  miss : ∀ j k, j ≠ i ∨ k ≠ i → tri X (B j) (C k) = 0

structure Focus (T : Triple ℂ) (i : J) (x : V ℂ) : Prop where
  hit : act (T i) x ≠ 0
  miss : ∀ j, j ≠ i → act (T j) x = 0

def Solo (T : Triple ℂ) (i : J) := ∃ x, Focus T i x

variable {B C T A : Triple ℂ} {u v x y : V ℂ} {X : M ℂ} {i j : J}

theorem zero_dot (v : V ℂ) : dot 0 v = 0 := by simp [dot]
theorem dot_zero' (v : V ℂ) : dot v 0 = 0 := by simp [dot]
theorem act_zero (A : M ℂ) : act A 0 = 0 := funext fun _ => dot_zero' _
theorem Focus.ne (h : Focus T i x) : x ≠ 0 := fun e => h.hit (by rw [e,act_zero])
theorem trn_ne {B : M ℂ} (h : B ≠ 0) : trn B ≠ 0 :=
  fun e => h (funext fun i => funext fun j => congrFun (congrFun e j) i)

theorem Focus.ind (p : Focus T i x) (q : act (T j) y ≠ 0) (ne : j ≠ i) :
    wedge x y ≠ 0 := by
  intro z
  obtain ⟨l,h⟩ := vs_nonzero q
  exact p.ne (wedge_zero z (congrFun (p.miss j ne) l) h)

theorem Solo.unique (p : Solo T i) (q : Solo T j) (nz : ∀ k, T k ≠ 0) : i = j := by
  by_contra ne
  obtain ⟨k,h,g⟩ : ∃ k : J, k ≠ i ∧ k ≠ j := by
    rcases casesJ i with rfl|rfl|rfl <;> rcases casesJ j with rfl|rfl|rfl <;> decide
  obtain ⟨x,a⟩ := p
  obtain ⟨y,b⟩ := q
  obtain ⟨r,s,d⟩ := ms_nonzero (nz k)
  have z : T k r ≠ 0 := fun e => d (congrFun e s)
  exact a.ind b.hit (Ne.symm ne) (dot_zero (congrFun (a.miss k h) r) (congrFun (b.miss k g) r) z)

theorem Pin.split (h : Pin X B C i) (b : LinearIndependent ℂ B) (c : LinearIndependent ℂ C) :
    ∃ u v, X = outer u v ∧
      (Focus (leftEnd B) i v ∨ Focus C i u) ∧
      act (leftEnd B i) v ≠ 0 ∧ act (C i) u ≠ 0 := by
  have n : X ≠ 0 := by
    intro e
    exact h.hit (by rw [e]; simp [tri_pair,pair_eq])
  obtain ⟨u,v,rfl⟩ := rank_one (lit_det b c _ h.miss) n
  have d := h.hit
  rw [tri_rank] at d
  have p : act (leftEnd B i) v ≠ 0 := fun e => d (by rw [show act (trn (B i)) v = 0 from e,zero_dot])
  have q : act (C i) u ≠ 0 := fun e => d (by rw [e,dot_zero'])
  refine ⟨u,v,rfl,?_,p,q⟩
  by_cases g : ∀ j, j ≠ i → act (leftEnd B j) v = 0
  · exact .inl ⟨p,g⟩
  push Not at g
  obtain ⟨j,hj,nj⟩ := g
  refine .inr ⟨q,fun k hk => ?_⟩
  have f (l m) (w : l ≠ i ∨ m ≠ i) : dot (act (leftEnd B l) v) (act (C m) u) = 0 :=
    (tri_rank _ _ _ _).symm.trans (h.miss _ _ w)
  apply wedge_zero (v := act (C i) u) (z := act (leftEnd B i) v)
  · exact dot_zero (f j k (.inl hj)) (f j i (.inl hj)) nj
  · exact f i k (.inr hk)
  · exact d

theorem Pin.either (h : Pin X B C i) (b : LinearIndependent ℂ B) (c : LinearIndependent ℂ C) :
    Solo (leftEnd B) i ∨ Solo C i := by
  obtain ⟨u,v,_,k,_⟩ := h.split b c
  exact k.imp (fun s => ⟨v,s⟩) (fun s => ⟨u,s⟩)

/-- An exact three-term diagonal tensor cannot be obtained by contracting
    three two-valued links around a triangle. -/
theorem no_three (b : LinearIndependent ℂ B) (c : LinearIndependent ℂ C)
    (f : ∀ i, Pin (A i) B C i) : False := by
  have n : ∀ j, leftEnd B j ≠ 0 := fun j => trn_ne (b.ne_zero j)
  have e := fun i => (f i).either b c
  rcases e 0 with p|p <;> rcases e 1 with q|q
  · exact (by decide : (0:J) ≠ 1) (p.unique q n)
  · rcases e 2 with r|r
    · exact (by decide : (0:J) ≠ 2) (p.unique r n)
    · exact (by decide : (1:J) ≠ 2) (q.unique r c.ne_zero)
  · rcases e 2 with r|r
    · exact (by decide : (1:J) ≠ 2) (q.unique r n)
    · exact (by decide : (0:J) ≠ 2) (p.unique r c.ne_zero)
  · exact (by decide : (0:J) ≠ 1) (p.unique q c.ne_zero)

theorem triple_ind {T : Triple ℂ}
    (h : ∀ (a b c : ℂ), (∀ i j, a*T 0 i j+b*T 1 i j+c*T 2 i j=0) →
      a=0 ∧ b=0 ∧ c=0) : LinearIndependent ℂ T := by
  apply Fintype.linearIndependent_iff.mpr
  intro g k i
  obtain ⟨u,v,w⟩ := h (g 0) (g 1) (g 2) (fun i j => by
    simpa only [Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      using congrFun (congrFun k i) j)
  rcases casesJ i with rfl|rfl|rfl <;> assumption

theorem triple_test {k : Type*} [Field k] {a b c : k} {T : Triple k}
    (h : ∀ i j, a*T 0 i j+b*T 1 i j+c*T 2 i j=0) (X : M k) :
    a*pair (T 0) X + b*pair (T 1) X + c*pair (T 2) X = 0 := by
  simp only [pair_eq]
  linear_combination X 0 0*h 0 0 + X 1 0*h 0 1 + X 0 1*h 1 0 + X 1 1*h 1 1

theorem pins_ind (f : ∀ i, Pin (A i) B C i) : LinearIndependent ℂ B := by
  apply triple_ind
  intro a b c h
  have q (i : J) := triple_test h (mm (C i) (A i))
  simp only [← tri_pair,← cycle (A _)] at q
  have d := q 0
  have e := q 1
  have g := q 2
  rw [(f 0).miss 1 0 (by decide),(f 0).miss 2 0 (by decide),mul_zero,mul_zero,
    add_zero,add_zero] at d
  rw [(f 1).miss 0 1 (by decide),(f 1).miss 2 1 (by decide),mul_zero,mul_zero,
    zero_add,add_zero] at e
  rw [(f 2).miss 0 2 (by decide),(f 2).miss 1 2 (by decide),mul_zero,mul_zero,
    zero_add,zero_add] at g
  exact ⟨(mul_eq_zero.mp d).resolve_right (f 0).hit,
    (mul_eq_zero.mp e).resolve_right (f 1).hit,(mul_eq_zero.mp g).resolve_right (f 2).hit⟩

theorem pins_rot (f : ∀ i, Pin (A i) B C i) : ∀ i, Pin (B i) C A i := by
  intro i
  refine ⟨by rw [← cycle]; exact (f i).hit,fun j k h => ?_⟩
  rw [← cycle]
  refine (f k).miss i j ?_
  by_cases x : i = k
  · subst k; exact .inr (h.resolve_right (not_not.mpr rfl))
  exact .inl x

theorem diagonal (f : ∀ i, Pin (A i) B C i) : False :=
  no_three (pins_ind f) (pins_ind (pins_rot f)) f

end RingSix
