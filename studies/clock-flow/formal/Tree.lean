import ClockFlow.Foster

/-! Single-link spectral challenges alone force a tree if every physical
link is included. All phases, position weights and tensor probes follow. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset
variable {P V : Type*} [Fintype P] [DecidableEq V] [Fintype V]
    {L : Law V} {E : P → Bond V} {d : P → V → ℂ} {i j : P} {o : V} {D : P → Finset V}

theorem Network.quiet (g : Network L E) (h : Simple L) (o : V)
    (c : ∀ i, Drop L (E i) (d i)) (ne : i ≠ j) : d i (E j).a = d i (E j).b := by
  classical
  obtain ⟨x,hx⟩ := (g.all_drops h o (link_count g h o c)).2 (0, Pi.single i 1)
  have grad (k) : delta (E k) x = (Pi.single i 1 : P → ℂ) k :=
    congrFun (congrArg Prod.snd hx) k
  have eq : L x = (E i).g • dip (E i) := by
    rw [g x,sum_eq_single i]
    · rw [grad,Pi.single_eq_same,one_smul]
    · intro k _ hi
      rw [grad,Pi.single_eq_of_ne hi,zero_smul]
    simp
  have p := h.only (x-d i) (by rw [map_sub,eq,(c i).eqn,sub_self]) (E j).a (E j).b
  have q := grad j
  rw [delta,Pi.single_eq_of_ne ne.symm] at q
  rw [Pi.sub_apply,Pi.sub_apply,sub_eq_zero.mp q] at p
  exact sub_right_inj.mp p

theorem Network.cut (g : Network L E) (h : Simple L) (o : V)
    (c : ∀ i, Drop L (E i) (d i)) (i : P) : Cut L (E i) (d i) := by
  refine ⟨c i,fun v => ?_⟩
  let z := fun u => d i u*(d i u - 1)
  have eq : ∀ j, z (E j).a = z (E j).b := by
    intro j
    by_cases ij : i=j
    · subst j; simp [z,(c i).start,(c i).finish]
    unfold z
    rw [g.quiet h o c ij]
  have a := g.rigid h eq v (E i).a
  simp only [z,(c i).start,zero_mul] at a
  exact (mul_eq_zero.mp a).imp_right sub_eq_zero.mp

theorem Network.compatible (g : Network L E) (h : Simple L) (o : V)
    (c : ∀ i, Drop L (E i) (d i)) (ne : i ≠ j) : Compatible (E i) (E j) (d i) (d j) := by
  refine ⟨g.quiet h o c ne,g.quiet h o c ne.symm,fun v => ?_⟩
  let z := fun u => (d i u-d i (E j).a)*(d j u-d j (E i).a)
  have eq : ∀ k, z (E k).a = z (E k).b := by
    intro k
    by_cases a : i=k
    · subst k; simp [z,g.quiet h o c ne.symm]
    by_cases b : j=k
    · subst k; simp [z,g.quiet h o c ne]
    unfold z
    rw [g.quiet h o c a,g.quiet h o c b]
  have p := g.rigid h eq v (E i).a
  simp only [z,sub_self,mul_zero] at p
  exact (mul_eq_zero.mp p).imp sub_eq_zero.mp sub_eq_zero.mp

def endpoints (o : V) (E : P → Bond V) : Option P → V
  | none => o
  | some i => (E i).b

omit [Fintype V] [Fintype P] in
theorem Family.size (c : Family L E o D) :
    Function.Injective (endpoints o E) := by
  intro i j e
  cases i <;> cases j
  · rfl
  · rename_i j
    change o = (E j).b at e
    exact False.elim (c.off j (e.symm ▸ c.head j))
  · rename_i i
    change (E i).b = o at e
    exact False.elim (c.off i (e ▸ c.head i))
  exact congrArg some (c.inj e)

theorem Family.cost (c : Family L E o D) : Fintype.card P + 1 ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective _ c.size

theorem full_tree (h : Simple L) (all : Complete L E)
    (p : ∀ i, Probe L (E i) Complex.I ∧ Probe L (E i) (-Complex.I)) (o : V) :
    Fintype.card V = Fintype.card P + 1 ∧
      ∃ (F : P → Bond V) (D : P → Finset V), (∀ i, F i = E i ∨ F i = reverse (E i)) ∧
        Family L F o D ∧ Function.Bijective (endpoints o F) := by
  choose d c using fun i => drop_of_probes h (p i).1 (p i).2
  have g := all.network c
  have n := link_count g h o c
  obtain ⟨F,D,s,t⟩ := family_of_cuts h o d (g.cut h o c)
    (fun _ _ ne => g.compatible h o c ne)
  exact ⟨n,F,D,s,t,(Fintype.bijective_iff_injective_and_card _).mpr ⟨t.size,by simp [n]⟩⟩

end ClockFlow.Bonds
