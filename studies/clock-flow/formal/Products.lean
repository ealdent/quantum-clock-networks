import ClockFlow.Balance

/-! All simultaneous replacements have the same tree of contacts.
There are no other solutions, including solutions hidden from the root. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset
variable {P V G : Type*} [DecidableEq V] [Fintype P] {L : Law V}
    {E : P → Bond V} {o v : V} {D : P → Finset V} {l : List P}

def expand (D : P → Finset V) (u : ℂ) (p : P → ℂ) : V → ℂ :=
  u • (1 : V → ℂ) + ∑ i, p i • lamp (D i)

theorem Word.value (w : Word D v l) (u : ℂ) (p : P → ℂ) :
    expand D u p v = u + (l.map p).sum := by
  classical
  have e : l.toFinset = univ.filter fun i => v ∈ D i := by ext; simp [w.covers]
  rw [← List.sum_toFinset p w.nd,e,sum_filter]
  simp [expand,sum_apply,lamp]

omit [Fintype P] in
theorem Family.root (c : Family L E o D) : Word D o [] :=
  ⟨fun i => by simp [c.off i],by simp⟩

variable [Fintype V]

theorem Family.expand_eq (h : Simple L) (c : Family L E o D) (u : ℂ) (p : P → ℂ) :
    L (expand D u p) = ∑ i, p i • ((E i).g • dip (E i)) := by
  rw [expand,map_add,map_smul,h.zero,smul_zero,zero_add,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,(c.cut i).eqn]

theorem Family.recover (h : Simple L) (c : Family L E o D) {x : V → ℂ} {p : P → ℂ}
    (q : L x = ∑ i, p i • ((E i).g • dip (E i))) :
    x = expand D (x o) p := by
  apply h.pinned (i := o)
  · rw [c.expand_eq h,q]
  simp [c.root.value]

variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {U : P → G ≃ₗᵢ[ℂ] G} {X : V → G}

def history (U : P → G ≃ₗᵢ[ℂ] G) (l : List P) (u : G) := run (fun i => ⇑(U i)) l u

omit [Fintype P] in
theorem history_append (U : P → G ≃ₗᵢ[ℂ] G) (l : List P) (i : P) (u : G) :
    history U (l ++ [i]) u = U i (history U l u) := by rw [history,run_append]; rfl

omit [Fintype P] in
theorem history_norm (U : P → G ≃ₗᵢ[ℂ] G) (l : List P) (u : G) :
    ‖history U l u‖ = ‖u‖ := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih => rw [history_append,(U i).norm_map,ih]

theorem Program.display (prog : Program L E U X) (h : Simple L) (c : Family L E o D)
    (w : Word D v l) (f : G →ₗ[ℂ] ℂ) :
    f (X v) = f (X o) + (l.map (fun i => f (X (E i).b-X (E i).a))).sum :=
  (congrFun (c.recover h (prog.exact h c f)) v).trans (w.value _ _)

theorem Program.propagate (prog : Program L E U X) (h : Simple L) (c : Family L E o D)
    (w : Word D v l) : X v = history U l (X o) := by
  induction l using List.reverseRecOn generalizing v with
  | nil =>
    apply ext_inner_left ℂ
    intro y
    exact (prog.display h c w (innerₛₗ ℂ y)).trans (add_zero _)
  | append_singleton l i ih =>
    have p := w.pop c
    have t : X v = X (E i).b := by
      apply ext_inner_left ℂ
      intro y
      exact (prog.display h c w (innerₛₗ ℂ y)).trans
        (prog.display h c (p.finish c) (innerₛₗ ℂ y)).symm
    rw [t,prog.edge h c,ih p,history_append]

def Follows (D : P → Finset V) (U : P → G ≃ₗᵢ[ℂ] G) (X : V → G) (u : G) :=
  ∀ v l, Word D v l → X v = history U l u

omit [Fintype V] in
theorem Follows.edge {u : G} (p : Follows D U X u) (c : Family L E o D) (i : P) :
    X (E i).b = U i (X (E i).a) := by
  obtain ⟨l,w⟩ := c.word (E i).a
  rw [p _ _ (w.finish c),p _ _ w,history_append]

omit [Fintype V] [Fintype P] in
theorem Follows.telescope {u : G} (p : Follows D U X u) (c : Family L E o D)
    (w : Word D v l) (f : G →ₗ[ℂ] ℂ) :
    f (X v) = f u + (l.map (fun i => f (X (E i).b-X (E i).a))).sum := by
  induction l using List.reverseRecOn generalizing v with
  | nil => rw [p _ _ w]; simp [history,run]
  | append_singleton l i ih =>
    have t := w.pop c
    have e := (p _ _ w).trans (p _ _ (t.finish c)).symm
    have a := ih t
    rw [e,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,map_sub,
      ← add_assoc,← a]
    abel

theorem Follows.program {u : G} (p : Follows D U X u) (h : Simple L) (c : Family L E o D) :
    Program L E U X := by
  intro f
  have e : (fun v => f (X v)) = expand D (f u) (fun i => f (X (E i).b-X (E i).a)) := by
    funext v
    obtain ⟨l,w⟩ := c.word v
    rw [w.value,p.telescope c w]
  rw [e,c.expand_eq h]
  apply sum_congr rfl
  intro i _
  symm
  rw [p.edge c i,LinearIsometryEquiv.symm_apply_apply,← neg_sub,map_neg,inject_pair]

theorem program_iff (h : Simple L) (c : Family L E o D) :
    Program L E U X ↔ Follows D U X (X o) :=
  ⟨fun p _ _ w => p.propagate h c w,fun p => p.program h c⟩

theorem arbitrary_input (h : Simple L) (c : Family L E o D) (U : P → G ≃ₗᵢ[ℂ] G) (u : G) :
    ∃! X : V → G, X o = u ∧ Program L E U X := by
  choose l w using fun v => c.word v
  let X := fun v => history U (l v) u
  have p : Follows D U X u := fun v t a => by rw [← (w v).unique a]
  refine ⟨X,⟨p _ _ c.root,p.program h c⟩,?_⟩
  rintro Y ⟨q,t⟩
  funext v
  rw [t.propagate h c (w v),q]

theorem input_independent (prog : Program L E U X) (h : Simple L) (c : Family L E o D) (v : V) :
    ‖X v‖ = ‖X o‖ := by
  obtain ⟨l,w⟩ := c.word v
  rw [prog.propagate h c w,history_norm]

end ClockFlow.Bonds
