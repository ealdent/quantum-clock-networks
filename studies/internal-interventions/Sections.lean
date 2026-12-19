import Init

/-!
Parallel sections of a graph with invertible edge transports.
The graph is encoded by its labelled edges, so parallel edges are allowed.
All arguments are exact and use no inner product or prescribed time order.
In the Hamiltonian application the equality on each edge comes from the
vanishing of a nonnegative squared norm, a separate analytic step.
-/

namespace Sections

variable {V X : Type}

/-- A labelled edge from i to j transports the fiber by u. -/
abbrev Graph (V X : Type) := V → V → (X → X) → Prop

/-- Every transport has its inverse on the opposite edge. -/
def Reversible (G : Graph V X) : Prop :=
  ∀ i j u, G i j u → ∃ v, G j i v ∧ (∀ x, v (u x) = x) ∧ (∀ x, u (v x) = x)

/-- The map p is the transport of some finite walk between the two vertices. -/
inductive Walk (G : Graph V X) : V → V → (X → X) → Prop where
  | nil (i : V) : Walk G i i id
  | snoc {i j k : V} {p u : X → X} :
      Walk G i j p → G j k u → Walk G i k (u ∘ p)

def Rooted (G : Graph V X) (r : V) : Prop :=
  ∀ j, ∃ p, Walk G r j p

def Section (G : Graph V X) (s : V → X) : Prop :=
  ∀ i j u, G i j u → s j = u (s i)

def FixedByLoops (G : Graph V X) (r : V) (x : X) : Prop :=
  ∀ p, Walk G r r p → p x = x

variable {G : Graph V X} {i j k r : V} {p q : X → X} {s t : V → X} {x : X}

theorem edge_walk (e : G i j p) : Walk G i j p :=
  Walk.snoc (Walk.nil i) e

theorem compose_walk (a : Walk G i j p) (b : Walk G j k q) :
    Walk G i k (q ∘ p) := by
  induction b with
  | nil => exact a
  | @snoc _ _ t u _ e ih => exact Walk.snoc (p := t ∘ p) (u := u) ih e

theorem reverse_walk (rev : Reversible G) (a : Walk G i j p) :
    ∃ q, Walk G j i q ∧ (∀ y, q (p y) = y) ∧ (∀ y, p (q y) = y) := by
  induction a with
  | nil => exact ⟨id, Walk.nil i, fun _ => rfl, fun _ => rfl⟩
  | @snoc b c u v _ e ih =>
    obtain ⟨u', hu, lu, ru⟩ := ih
    obtain ⟨v', hv, lv, rv⟩ := rev _ _ _ e
    refine ⟨u' ∘ v', compose_walk (edge_walk hv) hu, ?_, ?_⟩
    · intro y
      change u' (v' (v (u y))) = y
      rw [lv, lu]
    · intro y
      change v (u (u' (v' y))) = y
      rw [ru, rv]

theorem along_walk (hs : Section G s) (a : Walk G i j p) : s j = p (s i) := by
  induction a with
  | nil => rfl
  | snoc _ e ih => rw [hs _ _ _ e, ih]; rfl

theorem section_fixes_loops (hs : Section G s) : FixedByLoops G r (s r) := by
  intro p a
  exact (along_walk hs a).symm

theorem agree_paths (rev : Reversible G) (fix : FixedByLoops G r x)
    (a : Walk G r j p) (b : Walk G r j q) : p x = q x := by
  obtain ⟨q', hq, _, cancel⟩ := reverse_walk rev b
  have h : q' (p x) = x := fix _ (compose_walk a hq)
  exact (cancel (p x)).symm.trans (congrArg q h)

theorem extend_iff (rev : Reversible G) (conn : Rooted G r) :
    (∃ s, Section G s ∧ s r = x) ↔ FixedByLoops G r x := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact section_fixes_loops hs
  · intro fix
    let path (v : V) := Classical.choose (conn v)
    have h (v : V) : Walk G r v (path v) := Classical.choose_spec (conn v)
    refine ⟨fun v => path v x, ?_, fix _ (h r)⟩
    intro a b u e
    exact agree_paths rev fix (h b) (Walk.snoc (h a) e)

theorem all_inputs_iff (rev : Reversible G) (conn : Rooted G r) :
    (∀ y, ∃ s, Section G s ∧ s r = y) ↔ (∀ p, Walk G r r p → p = id) := by
  constructor
  · intro h p a
    funext y
    exact (extend_iff rev conn).mp (h y) _ a
  · intro h y
    apply (extend_iff rev conn).mpr
    intro p a
    rw [h p a]
    rfl

theorem unique_from_root (conn : Rooted G r) (hs : Section G s) (ht : Section G t)
    (h : s r = t r) : s = t := by
  funext v
  obtain ⟨p, a⟩ := conn v
  rw [along_walk hs a, along_walk ht a, h]

theorem unique_from_any_fiber (rev : Reversible G) (conn : Rooted G r)
    (hs : Section G s) (ht : Section G t) (h : s i = t i) : s = t := by
  obtain ⟨p, a⟩ := conn i
  obtain ⟨q, b, _, _⟩ := reverse_walk rev a
  apply unique_from_root conn hs ht
  rw [along_walk hs b, along_walk ht b, h]

/-- The same start and endpoint force equal results, even without reversibility. -/
theorem merge_agreement (a : Walk G i j p) (b : Walk G i j q)
    (hs : Section G s) : p (s i) = q (s i) :=
  (along_walk hs a).symm.trans (along_walk hs b)

/-- Two paths differing in gate order cannot merge on a separating input.
    The maps at both ends can include arbitrary common preparation and
    an injective tail, so the obstruction survives further reversible work. -/
theorem incompatible_merge {f g pre post : X → X}
    (a : Walk G i j (post ∘ g ∘ f ∘ pre))
    (b : Walk G i j (post ∘ f ∘ g ∘ pre))
    (inj : Function.Injective post)
    (sep : g (f (pre x)) ≠ f (g (pre x))) :
    ¬ ∃ s, Section G s ∧ s i = x := by
  rintro ⟨s, hs, rfl⟩
  exact sep (inj (merge_agreement a b hs))

/-- A pair of reversible, basis-permuting qutrit probes. -/
def leftSwap (a : Fin 3) : Fin 3 := if a = 0 then 1 else if a = 1 then 0 else 2
def rightSwap (a : Fin 3) : Fin 3 := if a = 2 then 1 else if a = 1 then 2 else 0

theorem probes_reversible :
    ∀ z, leftSwap (leftSwap z) = z ∧ rightSwap (rightSwap z) = z := by decide

theorem probes_separate :
    ∀ z, rightSwap (leftSwap z) ≠ leftSwap (rightSwap z) := by decide

theorem qutrit_no_merge {J : Graph V (Fin 3)}
    (a : Walk J i j (rightSwap ∘ leftSwap)) (b : Walk J i j (leftSwap ∘ rightSwap)) :
    ¬ ∃ s, Section J s := by
  rintro ⟨s, hs⟩
  exact probes_separate (s i) (merge_agreement a b hs)

/-- The components can themselves be vectors on an arbitrary spectator.
    Equality is of amplitudes in a fixed frame, not of rays. -/
def pauliX (v : X × X) : X × X := (v.2, v.1)
def pauliZ [Neg X] (v : X × X) : X × X := (v.1, -v.2)

theorem pauli_merge_zero [Neg X] [Zero X]
    (torsion : ∀ z : X, -z = z → z = 0)
    {J : Graph V (X × X)} {w : V → X × X}
    (a : Walk J i j (pauliX ∘ pauliZ)) (b : Walk J i j (pauliZ ∘ pauliX))
    (hs : Section J w) : w i = (0, 0) := by
  have eq : (-(w i).2, (w i).1) = ((w i).2, -(w i).1) := merge_agreement a b hs
  apply Prod.ext
  · exact torsion _ (congrArg Prod.snd eq).symm
  · exact torsion _ (congrArg Prod.fst eq)

theorem pauli_all_zero [Neg X] [Zero X]
    (torsion : ∀ z : X, -z = z → z = 0)
    {J : Graph V (X × X)} {w : V → X × X}
    (common : ∀ a b f, J a b f → f (0,0) = (0,0))
    (conn : Rooted J i)
    (a : Walk J i j (pauliX ∘ pauliZ)) (b : Walk J i j (pauliZ ∘ pauliX))
    (hs : Section J w) : w = fun _ => (0,0) := by
  have hz : Section J (fun _ => (0,0)) := fun c d f e => (common c d f e).symm
  exact unique_from_root conn hs hz (pauli_merge_zero torsion a b hs)

open Lean.Grind

variable {R : Type} [CommRing R]

/-- Increments count edges with multiplicity. E is the sum of squared defects
    in the proposed assignment s, in an arbitrary ordered ring. -/
inductive CostWalk (G : Graph V X) (s : V → X) (d : X → X → R) :
    V → V → (X → X) → R → R → Prop where
  | nil (i : V) : CostWalk G s d i i id 0 0
  | snoc {i j k : V} {p u : X → X} {n E : R} :
      CostWalk G s d i j p n E → G j k u →
      CostWalk G s d i k (u ∘ p) (n+1) (E + d (u (s j)) (s k) ^ 2)

theorem cost_exists (a : Walk G i j p) (f : V → X) (d : X → X → R) :
    ∃ n E, CostWalk G f d i j p n E := by
  induction a with
  | nil => exact ⟨_, _, CostWalk.nil i⟩
  | snoc _ e ih =>
    obtain ⟨n,E,h⟩ := ih
    exact ⟨_, _, CostWalk.snoc h e⟩

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {d : X → X → R} {n m E F : R}

/-- A pseudometric suffices. Only forward nonexpansion is needed. -/
structure Geometry (G : Graph V X) (d : X → X → R) : Prop where
  zero : ∀ a, d a a = 0
  nonneg : ∀ a b, 0 ≤ d a b
  symm : ∀ a b, d a b = d b a
  tri : ∀ a b c, d a c ≤ d a b + d b c
  weak : ∀ i j u, G i j u → ∀ a b, d (u a) (u b) ≤ d a b

theorem path_dual (geom : Geometry G d) (a : CostWalk G s d i j p n E)
    {α β : R} (sign : 0 ≤ 2 * α * β) :
    2 * α * β * d (p (s i)) (s j) ≤ n * α ^ 2 + E * β ^ 2 := by
  induction a with
  | nil =>
    change 2 * α * β * d (s i) (s i) ≤ 0 * α ^ 2 + 0 * β ^ 2
    rw [geom.zero]
    grind
  | @snoc j k p u n E _ e ih =>
    change 2 * α * β * d (u (p (s i))) (s k) ≤ _
    have w := geom.weak j k u e (p (s i)) (s j)
    have t := geom.tri (u (p (s i))) (u (s j)) (s k)
    have h : d (u (p (s i))) (s k) ≤ d (p (s i)) (s j) + d (u (s j)) (s k) := by grind
    have scaled := OrderedRing.mul_le_mul_of_nonneg_left h sign
    have sq := OrderedRing.sq_nonneg (a := α - β * d (u (s j)) (s k))
    grind

theorem merge_dual (geom : Geometry G d) (a : CostWalk G s d i j p n E)
    (b : CostWalk G s d i j q m F) {α β : R} (sign : 0 ≤ 2 * α * β) :
    2 * α * β * d (p (s i)) (q (s i)) ≤ (n+m) * α ^ 2 + (E+F) * β ^ 2 := by
  have ha := path_dual geom a sign
  have hb := path_dual geom b sign
  have t := geom.tri (p (s i)) (s j) (q (s i))
  rw [geom.symm (s j)] at t
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left t sign
  grind

/-- The difference between two transported inputs can only be supported
    by squared transport error. The sum counts a shared edge at each use. -/
theorem merge_energy (geom : Geometry G d) (a : CostWalk G s d i j p n E)
    (b : CostWalk G s d i j q m F) (len : 0 < n+m) :
    d (p (s i)) (q (s i)) ^ 2 ≤ (n+m) * (E+F) := by
  have nn := geom.nonneg (p (s i)) (q (s i))
  have pos := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg 2) nn) (Preorder.le_of_lt len)
  have h := merge_dual geom a b pos
  by_cases h' : (n+m) * (E+F) < d (p (s i)) (q (s i)) ^ 2
  · have bad := OrderedRing.mul_lt_mul_of_pos_left h' len
    grind
  · grind

end Sections
