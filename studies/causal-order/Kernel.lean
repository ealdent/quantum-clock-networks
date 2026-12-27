import Init
/-!
Solution of the local zero-energy equations, AFTER the graph reduction.
Index by reference r, residual loop pattern c, newest-first route word p.
Live route words are closed under erasing the newest letter. Coincidence
equations hold along a connected graph, including forbidden loop anchors.
No type of vectors is needed. For quantum amplitudes use vector-valued D,
z the zero vector, transport the action of the gate, pin the local subspace.
Only the behavior at represented words is asserted.
-/
namespace Kernel
universe u
variable {R C E D : Type u}

inductive Walk (adj : R → R → Prop) : R → R → Prop where
  | refl (x : R) : Walk adj x x
  | grow {x y t} : Walk adj x y → adj y t → Walk adj x t

structure Network (R C E D : Type u) where
  adj : R → R → Prop
  connected : ∀ x y, Walk adj x y
  vac : C
  live : R → C → List E → Prop
  retract : ∀ r c e p, live r c (e :: p) → live r c p
  forbidden : R → C → Prop
  badAnchor : ∀ c, c ≠ vac → ∃ r, forbidden r c
  valid : ∀ r, ¬ forbidden r vac
  pin : R → D → Prop
  z : D
  gate : E → D → D
  zero : ∀ e, gate e z = z

abbrev Amp (R C E D : Type u) := R → C → List E → D
variable (H : Network R C E D)

structure Solution (a : Amp R C E D) : Prop where
  hop : ∀ r t c, H.adj r t → a r c [] = a t c []
  banned : ∀ r c, H.forbidden r c → a r c [] = H.z
  blank : ∀ r, H.pin r (a r H.vac [])
  edge : ∀ r c e p, H.live r c (e :: p) → a r c (e :: p) = H.gate e (a r c p)

def ordered (w : D) : List E → D
  | [] => w
  | e :: p => H.gate e (ordered w p)

variable {H} {a : Amp R C E D}

theorem same_anchor (s : Solution H a) (r t : R) (c : C) :
    a r c [] = a t c [] := by
  have path := H.connected r t
  induction path with
  | refl => rfl
  | grow _ move ih => exact ih.trans (s.hop _ _ c move)

theorem all_pins (s : Solution H a) (r : R) :
    ∀ t, H.pin t (a r H.vac []) := by
  intro t
  exact (same_anchor s t r H.vac) ▸ s.blank t

theorem stray_zero (s : Solution H a) (r : R) (c : C) (p : List E)
    (bad : c ≠ H.vac) (ok : H.live r c p) : a r c p = H.z := by
  induction p with
  | nil =>
    obtain ⟨t,ban⟩ := H.badAnchor c bad
    exact (same_anchor s r t c).trans (s.banned t c ban)
  | cons e p ih =>
    exact (s.edge r c e p ok).trans
      ((congrArg (H.gate e) (ih (H.retract _ _ _ _ ok))).trans (H.zero e))

theorem from_pin (s : Solution H a) (r t : R) (p : List E)
    (ok : H.live r H.vac p) : a r H.vac p = ordered H (a t H.vac []) p := by
  induction p with
  | nil => exact same_anchor s r t H.vac
  | cons e p ih =>
    exact (s.edge _ _ _ _ ok).trans (congrArg (H.gate e) (ih (H.retract _ _ _ _ ok)))

theorem unique_given_anchor [DecidableEq C] {b : Amp R C E D}
    (s : Solution H a) (g : Solution H b) (t : R)
    (eq : a t H.vac [] = b t H.vac []) (r : R) (c : C) (p : List E)
    (ok : H.live r c p) : a r c p = b r c p := by
  by_cases h : c = H.vac
  · subst c
    exact (from_pin s r t p ok).trans
      ((congrArg (fun w => ordered H w p) eq).trans (from_pin g r t p ok).symm)
  · exact (stray_zero s r c p h ok).trans (stray_zero g r c p h ok).symm

def extend [DecidableEq C] (H : Network R C E D) (w : D) : Amp R C E D :=
  fun _ c p => if c = H.vac then ordered H w p else H.z

theorem extension_exists [DecidableEq C] (w : D) (pins : ∀ r, H.pin r w) :
    Solution H (extend H w) := by
  constructor
  · intro _ _ _ _; rfl
  · intro r c ban
    have h : c ≠ H.vac := fun e => H.valid r (e ▸ ban)
    exact if_neg h
  · intro r
    unfold extend
    rw [if_pos rfl]
    exact pins r
  · intro r c e p _
    unfold extend
    by_cases h : c = H.vac
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; exact (H.zero e).symm

theorem ordered_norm {M : Type u} (measure : D → M)
    (iso : ∀ e x, measure (H.gate e x) = measure x) (w : D) (p : List E) :
    measure (ordered H w p) = measure w := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (iso e _).trans ih

/-- On a legal branch one conditioning event has setting-independent weight
whenever the carrier transformations preserve the given measure. -/
theorem branch_weight (s : Solution H a) (r t : R) (p : List E) (ok : H.live r H.vac p)
    {M : Type u} (measure : D → M) (iso : ∀ e x, measure (H.gate e x) = measure x) :
    measure (a r H.vac p) = measure (a t H.vac []) :=
  (congrArg measure (from_pin s r t p ok)).trans (ordered_norm measure iso _ p)

#print axioms same_anchor
#print axioms all_pins
#print axioms stray_zero
#print axioms from_pin
#print axioms unique_given_anchor
#print axioms extension_exists
#print axioms ordered_norm
#print axioms branch_weight
end Kernel
