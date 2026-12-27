import Init

/-!
Fixed points of a network of OR gates, with truth values written as Prop.
A walk has positive length. In particular a self-loop counts as a cycle.
Support need only be covered by a finite list, no enumeration order is assumed.
-/

namespace Disjunction

universe u
variable {V : Type u} {R : V → V → Prop} {f : V → Prop} {a b : V}

inductive Walk (R : V → V → Prop) : V → V → Prop
  | edge {a b} : R a b → Walk R a b
  | append {a b c} : Walk R a b → R b c → Walk R a c

def Acyclic (R : V → V → Prop) : Prop := ∀ v, ¬ Walk R v v

def Solution (R : V → V → Prop) (f : V → Prop) : Prop :=
  ∀ v, f v ↔ ∃ u, R u v ∧ f u

def UniqueZero (R : V → V → Prop) : Prop :=
  Solution R (fun _ => False) ∧ ∀ f, Solution R f → f = (fun _ => False)

/-- Activate everything reachable from any selected cyclic vertex. -/
def Generated (R : V → V → Prop) (P : V → Prop) (v : V) : Prop :=
  ∃ u, P u ∧ Walk R u u ∧ Walk R u v

theorem zero_solution (R : V → V → Prop) : Solution R (fun _ => False) := by
  intro v
  simp

theorem propagates (sol : Solution R f) (p : Walk R a b) (fa : f a) : f b := by
  induction p with
  | edge ab => exact (sol _).mpr ⟨_, ab, fa⟩
  | append _ bc ih => exact (sol _).mpr ⟨_, bc, ih⟩

theorem generated_solution (R : V → V → Prop) (P : V → Prop) :
    Solution R (Generated R P) := by
  intro v
  constructor
  · rintro ⟨u, pu, cycle, uv⟩
    cases uv with
    | edge e => exact ⟨_, e, u, pu, cycle, cycle⟩
    | append p e => exact ⟨_, e, u, pu, cycle, p⟩
  · rintro ⟨w, wv, u, pu, cycle, uw⟩
    exact ⟨u, pu, cycle, Walk.append uw wv⟩

theorem cycle_witness (c : Walk R a a) :
    ∃ g, Solution R g ∧ g a ∧ g ≠ (fun _ => False) := by
  have on : Generated R (fun u => u = a) a := ⟨a, rfl, c, c⟩
  refine ⟨_, generated_solution R (fun u => u = a), on, ?_⟩
  intro eq
  rw [eq] at on
  exact on

/-- Uniqueness rules out every directed cycle even on an infinite graph. -/
theorem unique_implies_acyclic (unique : UniqueZero R) : Acyclic R := by
  intro v c
  obtain ⟨g, sol, _, ne⟩ := cycle_witness c
  exact ne (unique.2 g sol)

/-- Each backward step either finds a cycle or strictly shrinks the finite
    set of possible active ancestors. -/
theorem active_ancestor {xs : List V} (sol : Solution R f) (fa : f a)
    (cover : ∀ u, f u → Walk R u a → u ∈ xs) : Generated R f a := by
  classical
  suffices ∀ n (ys : List V) v, ys.length ≤ n → f v →
      (∀ u, f u → Walk R u v → u ∈ ys) → Generated R f v from
    this xs.length xs a (Nat.le_refl _) fa cover
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys v le fv cov
    obtain ⟨u, uv, fu⟩ := (sol v).mp fv
    by_cases cyclic : Walk R u u
    · exact ⟨u, fu, cyclic, Walk.edge uv⟩
    have mem := cov u fu (Walk.edge uv)
    have shorter : (ys.erase u).length < n := by
      rw [List.length_erase_of_mem mem]
      have := List.length_pos_of_mem mem
      omega
    have cov' : ∀ w, f w → Walk R w u → w ∈ ys.erase u := by
      intro w fw wu
      have ne : w ≠ u := by intro eq; subst w; exact cyclic wu
      exact (List.mem_erase_of_ne ne).mpr (cov w fw (Walk.append wu uv))
    obtain ⟨w, fw, loop, wu⟩ := ih _ shorter _ u (Nat.le_refl _) fu cov'
    exact ⟨w, fw, loop, Walk.append wu uv⟩

theorem solution_iff_generated {xs : List V} (cover : ∀ u, f u → u ∈ xs) :
    Solution R f ↔ ∃ P, f = Generated R P := by
  constructor
  · intro sol
    refine ⟨f, ?_⟩
    funext v
    apply propext
    constructor
    · exact fun fv => active_ancestor (xs := xs) sol fv (fun u fu _ => cover u fu)
    · rintro ⟨u, fu, _, uv⟩
      exact propagates sol uv fu
  · rintro ⟨P, rfl⟩
    exact generated_solution R P

theorem acyclic_zero {xs : List V} (cover : ∀ u, f u → u ∈ xs)
    (acy : Acyclic R) (sol : Solution R f) : f = (fun _ => False) := by
  funext v
  apply propext
  refine ⟨?_, False.elim⟩
  intro fv
  obtain ⟨u, _, cycle, _⟩ := active_ancestor (xs := xs) sol fv (fun u fu _ => cover u fu)
  exact acy u cycle

theorem unique_zero_iff_acyclic {xs : List V} (cover : ∀ u, u ∈ xs) :
    UniqueZero R ↔ Acyclic R := by
  exact ⟨unique_implies_acyclic, fun acy =>
    ⟨zero_solution R, fun _ sol => acyclic_zero (xs := xs) (fun u _ => cover u) acy sol⟩⟩


/-- Restrict all propagation to the subgraph induced by P. Outside P the
    disjunction is empty, fixing every exterior site to false. -/
def Induced (R : V → V → Prop) (P : V → Prop) (u v : V) : Prop := P u ∧ P v ∧ R u v

theorem induced_unique_iff {xs : List V} {P : V → Prop} (cover : ∀ u, P u → u ∈ xs) :
    UniqueZero (Induced R P) ↔ Acyclic (Induced R P) := by
  refine ⟨unique_implies_acyclic, fun acy => ⟨zero_solution _, ?_⟩⟩
  intro g sol
  apply acyclic_zero (xs := xs) _ acy sol
  intro v gv
  obtain ⟨_, h, _⟩ := (sol v).mp gv
  exact cover v h.2.1

theorem empty_induced {P : V → Prop} (sol : Solution (Induced R P) f)
    (outside : ¬ P a) : ¬ f a := by
  intro fa
  obtain ⟨_, h, _⟩ := (sol a).mp fa
  exact outside h.2.1

/-- An enumeration has no duplicated fixed points. -/
def Enumerates (R : V → V → Prop) (fs : List (V → Prop)) : Prop :=
  fs.Nodup ∧ ∀ g, g ∈ fs ↔ Solution R g

theorem enumeration_nonempty {fs : List (V → Prop)} (e : Enumerates R fs) :
    fs ≠ [] := by
  have mem := (e.2 _).mpr (zero_solution R)
  intro eq
  simp [eq] at mem

theorem singleton_iff {fs : List (V → Prop)} (e : Enumerates R fs) :
    fs.length = 1 ↔ UniqueZero R := by
  cases fs with
  | nil => exact False.elim (enumeration_nonempty e rfl)
  | cons a tail =>
    have mem := (e.2 _).mpr (zero_solution R)
    constructor
    · intro one
      have nil : tail = [] := by simpa using one
      subst tail
      simp only [List.mem_singleton] at mem
      refine ⟨zero_solution R, ?_⟩
      intro g sol
      have gm := (e.2 g).mpr sol
      simp only [List.mem_singleton] at gm
      exact gm.trans mem.symm
    · intro unique
      cases tail with
      | nil => rfl
      | cons b rest =>
        have au := unique.2 a ((e.2 a).mp (by simp))
        have bu := unique.2 b ((e.2 b).mp (by simp))
        have eq := au.trans bu.symm
        exact False.elim ((List.nodup_cons.mp e.1).1 (by simp [eq]))


/-! Deterministic noise realizations. A forced-on vertex outputs true.
A relay takes the OR of incoming values. Other vertices are forced off.
If the two flags overlap, forced-on takes priority. -/

variable {on relay g : V → Prop}

def NoisySolution (R : V → V → Prop) (on relay f : V → Prop) : Prop :=
  ∀ v, f v ↔ on v ∨ (relay v ∧ ∃ u, R u v ∧ f u)

inductive Lit (R : V → V → Prop) (on relay : V → Prop) : V → Prop
  | source {a} : on a → Lit R on relay a
  | step {a b} : Lit R on relay a → R a b → relay b → Lit R on relay b

theorem lit_solution (R : V → V → Prop) (on relay : V → Prop) :
    NoisySolution R on relay (Lit R on relay) := by
  intro v
  constructor
  · intro hv
    cases hv with
    | source src => exact .inl src
    | step lit uv active => exact .inr ⟨active, _, uv, lit⟩
  · rintro (src | ⟨active, _, uv, lit⟩)
    · exact Lit.source src
    · exact Lit.step lit uv active

theorem noisy_exists (R : V → V → Prop) (on relay : V → Prop) :
    ∃ f, NoisySolution R on relay f := ⟨_, lit_solution R on relay⟩

theorem lit_least (s : NoisySolution R on relay f) (lit : Lit R on relay a) : f a := by
  induction lit with
  | source src => exact (s _).mpr (.inl src)
  | step _ edge active ih => exact (s _).mpr (.inr ⟨active, _, edge, ih⟩)

def Residual (R : V → V → Prop) (relay g : V → Prop) : V → V → Prop :=
  Induced R (fun v => relay v ∧ ¬ g v)

theorem difference_relay (sf : NoisySolution R on relay f)
    (sg : NoisySolution R on relay g) (fa : f a) (na : ¬ g a) : relay a := by
  rcases (sf a).mp fa with src | alt
  · exact False.elim (na ((sg a).mpr (.inl src)))
  · exact alt.1

/-- The excess above any fixed solution is a pure OR fixed point on
    the unlit relays of that solution. -/
theorem difference_solution (sf : NoisySolution R on relay f)
    (sg : NoisySolution R on relay g) :
    Solution (Residual R relay g) (fun v => f v ∧ ¬ g v) := by
  intro v
  constructor
  · rintro ⟨fv, nv⟩
    rcases (sf v).mp fv with src | ⟨rv, u, uv, fu⟩
    · exact False.elim (nv ((sg v).mpr (.inl src)))
    · have nu : ¬ g u := fun gu => nv ((sg v).mpr (.inr ⟨rv, u, uv, gu⟩))
      have ru := difference_relay sf sg fu nu
      exact ⟨u, ⟨⟨ru, nu⟩, ⟨rv, nv⟩, uv⟩, fu, nu⟩
  · rintro ⟨u, ⟨_, ⟨rv, nv⟩, uv⟩, fu, _⟩
    exact ⟨(sf v).mpr (.inr ⟨rv, u, uv, fu⟩), nv⟩

theorem add_residual_solution (sg : NoisySolution R on relay g)
    (sf : Solution (Residual R relay g) f) :
    NoisySolution R on relay (fun v => g v ∨ f v) := by
  intro v
  constructor
  · rintro (gv | fv)
    · rcases (sg v).mp gv with src | ⟨rv, u, uv, gu⟩
      · exact .inl src
      · exact .inr ⟨rv, u, uv, .inl gu⟩
    · obtain ⟨u, ⟨_, ⟨rv, _⟩, uv⟩, fu⟩ := (sf v).mp fv
      exact .inr ⟨rv, u, uv, .inr fu⟩
  · rintro (src | ⟨rv, u, uv, gu | fu⟩)
    · exact .inl ((sg v).mpr (.inl src))
    · exact .inl ((sg v).mpr (.inr ⟨rv, u, uv, gu⟩))
    · by_cases gv : g v
      · exact .inl gv
      · obtain ⟨_, ⟨_, hu, _⟩, _⟩ := (sf u).mp fu
        exact .inr ((sf v).mpr ⟨u, ⟨hu, ⟨rv, gv⟩, uv⟩, fu⟩)

/-- All fixed points are the least one augmented by a fixed point of the
    residual OR graph. No finiteness or acyclicity is needed for this fact. -/
theorem noisy_decomposition :
    NoisySolution R on relay f ↔
      ∃ h, Solution (Residual R relay (Lit R on relay)) h ∧
        f = (fun v => Lit R on relay v ∨ h v) := by
  constructor
  · intro sf
    refine ⟨_, difference_solution sf (lit_solution R on relay), ?_⟩
    funext v
    apply propext
    constructor
    · intro fv
      by_cases lit : Lit R on relay v
      · exact .inl lit
      · exact .inr ⟨fv, lit⟩
    · rintro (lit | ⟨fv, _⟩)
      · exact lit_least sf lit
      · exact fv
  · rintro ⟨_, sol, rfl⟩
    exact add_residual_solution (lit_solution R on relay) sol

def NoisyUnique (R : V → V → Prop) (on relay : V → Prop) : Prop :=
  ∀ f, NoisySolution R on relay f → f = Lit R on relay

theorem noisy_unique_iff {xs : List V} (cover : ∀ u, u ∈ xs) :
    NoisyUnique R on relay ↔ Acyclic (Residual R relay (Lit R on relay)) := by
  constructor
  · intro h v cycle
    obtain ⟨f, sf, fv, _⟩ := cycle_witness cycle
    have eq := h _ (add_residual_solution (lit_solution R on relay) sf)
    have hv : (fun u => Lit R on relay u ∨ f u) v := .inr fv
    rw [eq] at hv
    obtain ⟨_, ⟨_, ⟨_, nv⟩, _⟩, _⟩ := (sf v).mp fv
    exact nv hv
  · intro acy f sf
    obtain ⟨g, sg, eq⟩ := noisy_decomposition.mp sf
    have zero := ((unique_zero_iff_acyclic cover).mpr acy).2 g sg
    simp [eq, zero]

theorem induced_acyclic {P : V → Prop} (acy : Acyclic R) : Acyclic (Induced R P) := by
  have lift : ∀ {u v}, Walk (Induced R P) u v → Walk R u v := by
    intro u v path
    induction path with
    | edge uv => exact Walk.edge uv.2.2
    | append _ uv ih => exact Walk.append ih uv.2.2
  exact fun u c => acy u (lift c)

theorem noisy_unique_of_acyclic {xs : List V} (cover : ∀ u, u ∈ xs)
    (acy : Acyclic R) (on relay : V → Prop) : NoisyUnique R on relay :=
  (noisy_unique_iff cover).mpr (induced_acyclic acy)


/-! Exact counts for any duplicate-free enumeration of all assignments
    satisfying the realized equations. -/

def NoisyEnumeration (R : V → V → Prop) (on relay : V → Prop)
    (fs : List (V → Prop)) : Prop :=
  fs.Nodup ∧ ∀ f, f ∈ fs ↔ NoisySolution R on relay f

variable {fs : List (V → Prop)}

theorem noisy_count_positive (e : NoisyEnumeration R on relay fs) :
    1 ≤ fs.length := by
  exact List.length_pos_of_mem ((e.2 _).mpr (lit_solution R on relay))

theorem noisy_singleton_iff (e : NoisyEnumeration R on relay fs) :
    fs.length = 1 ↔ NoisyUnique R on relay := by
  cases fs with
  | nil =>
    have := noisy_count_positive e
    simp at this
  | cons a tail =>
    have mem := (e.2 _).mpr (lit_solution R on relay)
    constructor
    · intro one
      have nil : tail = [] := by simpa using one
      subst tail
      simp only [List.mem_singleton] at mem
      intro g sol
      have gm := (e.2 g).mpr sol
      simp only [List.mem_singleton] at gm
      exact gm.trans mem.symm
    · intro unique
      cases tail with
      | nil => rfl
      | cons b rest =>
        have au := unique a ((e.2 a).mp (by simp))
        have bu := unique b ((e.2 b).mp (by simp))
        have eq := au.trans bu.symm
        exact False.elim ((List.nodup_cons.mp e.1).1 (by simp [eq]))

theorem noisy_excess_iff {xs : List V} (cover : ∀ u, u ∈ xs)
    (e : NoisyEnumeration R on relay fs) :
    1 ≤ fs.length - 1 ↔ ¬ Acyclic (Residual R relay (Lit R on relay)) := by
  rw [← noisy_unique_iff cover, ← noisy_singleton_iff e]
  have := noisy_count_positive e
  omega

theorem unreset_excess (e : NoisyEnumeration R (fun _ => False) (fun _ => True) fs)
    (cyclic : ¬ Acyclic R) : 1 ≤ fs.length - 1 := by
  have p := noisy_count_positive e
  have enum : Enumerates R fs := by
    refine ⟨e.1, ?_⟩
    intro t
    rw [e.2 t]
    simp [NoisySolution, Solution]
  have ne : fs.length ≠ 1 := fun one =>
    cyclic (unique_implies_acyclic ((singleton_iff enum).mp one))
  omega

end Disjunction
