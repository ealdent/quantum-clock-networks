import Std

/-!
Independent reversible settings from possibly noncommuting permutations.
All equalities below are pointwise on worlds.  The variables can represent
classical configurations or basis labels, and the record types may differ.
The input list puts the LATEST site first, matching the peeling convention.
No time parameter, probability model, or invariance of a quantum subspace is
assumed or proved here.  The order and primitive permutations are hypotheses.
-/

namespace ReversibleSettings

variable {V Ω : Type} [DecidableEq V]

def toggle (i : V) (x : V → Bool) (j : V) : Bool :=
  if j = i then !(x j) else x j

theorem toggle_twice (i : V) (x : V → Bool) :
    toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem toggle_comm (i j : V) (x : V → Bool) :
    toggle i (toggle j x) = toggle j (toggle i x) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp only [toggle, if_pos, hi, hj] <;> grind

#print axioms toggle_twice
#print axioms toggle_comm

structure Controls (V Ω : Type) [DecidableEq V] where
  bit : Ω → V → Bool
  flip : V → Ω → Ω
  invol : ∀ i w, flip i (flip i w) = w
  action : ∀ i w, bit (flip i w) = toggle i (bit w)

namespace Controls
variable (c : Controls V Ω)

def step (x : V → Bool) (i : V) (w : Ω) : Ω :=
  if x i then c.flip i w else w

theorem step_twice (x : V → Bool) (i : V) (w : Ω) :
    c.step x i (c.step x i w) = w := by
  cases hx : x i <;> simp [step, hx, c.invol]

def forward (x : V → Bool) : List V → Ω → Ω
  | [], w => w
  | i :: L, w => c.step x i (forward x L w)

def backward (x : V → Bool) : List V → Ω → Ω
  | [], w => w
  | i :: L, w => backward x L (c.step x i w)

theorem fwd_back (x : V → Bool) (L : List V) (w : Ω) :
    c.forward x L (c.backward x L w) = w := by
  induction L generalizing w with
  | nil => rfl
  | cons i L ih => rw [forward, backward, ih, step_twice]

theorem back_fwd (x : V → Bool) (L : List V) (w : Ω) :
    c.backward x L (c.forward x L w) = w := by
  induction L generalizing w with
  | nil => rfl
  | cons i L ih => rw [forward, backward, step_twice, ih]

theorem off_list (x : V → Bool) (L : List V) (w : Ω)
    (j : V) (hj : j ∉ L) : c.bit (c.forward x L w) j = c.bit w j := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have hj' : j ≠ i ∧ j ∉ L := by simpa using hj
    cases hx : x i <;> simp [forward, step, hx, c.action, toggle, hj'.1, ih hj'.2]

theorem on_list (x : V → Bool) (L : List V) (w : Ω) (nd : L.Nodup)
    (j : V) (hj : j ∈ L) : c.bit (c.forward x L w) j = (c.bit w j ^^ x j) := by
  induction L with
  | nil => simp at hj
  | cons i L ih =>
    have nd' := List.nodup_cons.mp nd
    by_cases e : j = i
    · subst j
      cases hx : x i <;>
        simp [forward, step, hx, c.action, toggle, c.off_list x L w i nd'.1]
    · have h : j ∈ L := by simpa [e] using hj
      cases hx : x i <;> simp [forward, step, hx, c.action, toggle, e, ih nd'.2 h]

/-- Every word of primitive moves preserves any common invariant. -/
theorem common_invariant {T : Type} (a : Ω → T)
    (h : ∀ i w, a (c.flip i w) = a w) (x : V → Bool) (L : List V) (w : Ω) :
    a (c.forward x L w) = a w := by
  induction L with
  | nil => rfl
  | cons i L ih => cases hx : x i <;> simp [forward, step, hx, h, ih]

variable {R : V → Type} (r : (i : V) → Ω → R i)

def Protects : List V → Prop
  | [] => True
  | i :: L => (∀ j ∈ L, ∀ w, r j (c.flip i w) = r j w) ∧ Protects L

/-- At any cut, records on the early side are determined by the early
settings and the starting world. -/
theorem prefix_record (late early : List V) (ok : c.Protects r (late ++ early))
    (j : V) (hj : j ∈ early) (x y : V → Bool) (eq : ∀ i ∈ early, x i = y i)
    (w : Ω) : r j (c.forward x (late ++ early) w) =
      r j (c.forward y (late ++ early) w) := by
  have h : c.forward x early w = c.forward y early w := by
    clear ok hj
    induction early with
    | nil => rfl
    | cons i L ih =>
      rw [forward, forward, ih (fun k hk => eq k (by simp [hk]))]
      simp [step, eq i (by simp)]
  clear eq
  induction late with
  | nil => simpa using congrArg (r j) h
  | cons i L ih =>
    rw [List.cons_append, Protects] at ok
    have fixes := ok.1 j (by simp [hj])
    cases hx : x i <;> cases hy : y i <;>
      simp [forward, step, hx, hy, fixes, ih ok.2]

#print axioms step_twice
#print axioms fwd_back
#print axioms back_fwd
#print axioms off_list
#print axioms on_list
#print axioms common_invariant
#print axioms prefix_record

end Controls

structure Frame (V Ω : Type) [DecidableEq V] extends Controls V Ω where
  order : List V
  nd : order.Nodup
  full : ∀ i, i ∈ order

namespace Frame
variable (g : Frame V Ω)

def ZeroWorld := {w : Ω // ∀ i, g.bit w i = false}

def origin (w : Ω) : g.ZeroWorld :=
  ⟨g.backward (g.bit w) g.order w, by
    intro i
    have h := g.on_list (g.bit w) g.order (g.backward (g.bit w) g.order w)
      g.nd i (g.full i)
    rw [Controls.fwd_back] at h
    revert h
    generalize g.bit w = x
    generalize g.bit (g.backward x g.order w) i = b
    cases b <;> cases x i <;> decide⟩

def world (x : V → Bool) (u : g.ZeroWorld) : Ω :=
  g.forward x g.order u.val

theorem bit_world (x : V → Bool) (u : g.ZeroWorld) : g.bit (g.world x u) = x := by
  funext i
  unfold world
  rw [g.on_list x g.order u.val g.nd i (g.full i), u.property i]
  simp

theorem world_origin (w : Ω) : g.world (g.bit w) (g.origin w) = w :=
  g.fwd_back _ _ _

theorem origin_world (x : V → Bool) (u : g.ZeroWorld) :
    g.origin (g.world x u) = u := by
  apply Subtype.ext
  change g.backward (g.bit (g.world x u)) g.order (g.world x u) = u.val
  rw [bit_world, world, Controls.back_fwd]

def changeTo (x : V → Bool) (w : Ω) : Ω := g.world x (g.origin w)

theorem overwrite (x y : V → Bool) (w : Ω) :
    g.changeTo x (g.changeTo y w) = g.changeTo x w := by
  simp only [changeTo, origin_world]

def dressed (i : V) (w : Ω) : Ω := g.changeTo (toggle i (g.bit w)) w

theorem bit_dressed (i : V) (w : Ω) :
    g.bit (g.dressed i w) = toggle i (g.bit w) := g.bit_world _ _

theorem origin_dressed (i : V) (w : Ω) :
    g.origin (g.dressed i w) = g.origin w := g.origin_world _ _

theorem dressed_twice (i : V) (w : Ω) :
    g.dressed i (g.dressed i w) = w := by
  rw [dressed, bit_dressed, changeTo, origin_dressed, toggle_twice, world_origin]

theorem dressed_comm (i j : V) (w : Ω) :
    g.dressed i (g.dressed j w) = g.dressed j (g.dressed i w) := by
  rw [dressed, bit_dressed, changeTo, origin_dressed, toggle_comm]
  rw [dressed, bit_dressed, changeTo, origin_dressed]

theorem dressed_invariant {T : Type} (a : Ω → T)
    (h : ∀ i w, a (g.flip i w) = a w) (i : V) (w : Ω) :
    a (g.dressed i w) = a w := by
  have ha (x : V → Bool) : a (g.world x (g.origin w)) = a (g.origin w).val :=
    g.common_invariant a h x g.order (g.origin w).val
  exact (ha _).trans ((ha (g.bit w)).symm.trans (congrArg a (g.world_origin w)))

variable {R : V → Type} (r : (i : V) → Ω → R i)

theorem early_readout (ok : g.Protects r g.order)
    (late early : List V) (cut : g.order = late ++ early)
    (j : V) (hj : j ∈ early) (x y : V → Bool) (eq : ∀ i ∈ early, x i = y i)
    (u : g.ZeroWorld) : r j (g.world x u) = r j (g.world y u) := by
  unfold world
  rw [cut] at ok ⊢
  exact g.prefix_record r late early ok j hj x y eq u.val

theorem dressed_preserves (ok : g.Protects r g.order)
    (late early : List V) (cut : g.order = late ++ early)
    (i j : V) (hi : i ∈ late) (hj : j ∈ early) (w : Ω) :
    r j (g.dressed i w) = r j w := by
  have nd := g.nd
  rw [cut] at nd
  have eq (k : V) (hk : k ∈ early) : toggle i (g.bit w) k = g.bit w k := by
    have ne : k ≠ i := by
      rintro rfl
      exact (List.nodup_append.mp nd).2.2 _ hi _ hk rfl
    simp [toggle, ne]
  exact (g.early_readout r ok late early cut j hj _ _ eq (g.origin w)).trans
    (congrArg (r j) (g.world_origin w))

/- A reversible local feedback policy at site i adds mask i to its bit.
The mask is allowed to depend on any information invariant under changing i
and later settings, including earlier records. Apply the masks latest first.
This is a factorization of one permutation, not a physical clock model. -/
variable (mask : V → Ω → Bool)

def Compatible : List V → Prop
  | [] => True
  | i :: L => (∀ j ∈ i :: L, ∀ w, mask j (g.dressed i w) = mask j w) ∧ Compatible L

def gate (i : V) (w : Ω) : Ω := if mask i w then g.dressed i w else w

def encode : List V → Ω → Ω
  | [], w => w
  | i :: L, w => encode L (g.gate mask i w)

def decode : List V → Ω → Ω
  | [], w => w
  | i :: L, w => g.gate mask i (decode L w)

theorem gate_twice (i : V) (h : ∀ w, mask i (g.dressed i w) = mask i w)
    (w : Ω) : g.gate mask i (g.gate mask i w) = w := by
  cases e : mask i w <;> simp [gate, h, e, dressed_twice]

theorem encode_decode (L : List V) (h : g.Compatible mask L) (w : Ω) :
    g.encode mask L (g.decode mask L w) = w := by
  induction L generalizing w with
  | nil => rfl
  | cons i L ih =>
    rw [Compatible] at h
    rw [decode, encode, g.gate_twice mask i (h.1 i (by simp)), ih h.2]

theorem decode_encode (L : List V) (h : g.Compatible mask L) (w : Ω) :
    g.decode mask L (g.encode mask L w) = w := by
  induction L generalizing w with
  | nil => rfl
  | cons i L ih =>
    rw [Compatible] at h
    rw [encode, decode, ih h.2, g.gate_twice mask i (h.1 i (by simp))]

theorem encode_off (L : List V) (j : V) (hj : j ∉ L) (w : Ω) :
    g.bit (g.encode mask L w) j = g.bit w j := by
  induction L generalizing w with
  | nil => rfl
  | cons i L ih =>
    have hj' : j ≠ i ∧ j ∉ L := by simpa using hj
    rw [encode, ih hj'.2]
    cases e : mask i w <;> simp [gate, e, bit_dressed, toggle, hj'.1]

theorem encode_on (L : List V) (h : g.Compatible mask L) (nd : L.Nodup)
    (j : V) (hj : j ∈ L) (w : Ω) :
    g.bit (g.encode mask L w) j = (g.bit w j ^^ mask j w) := by
  induction L generalizing w with
  | nil => simp at hj
  | cons i L ih =>
    rw [Compatible] at h
    have nd' := List.nodup_cons.mp nd
    rw [encode]
    by_cases e : j = i
    · subst j
      rw [encode_off _ _ _ _ nd'.1]
      cases eq : mask i w <;> simp [gate, eq, bit_dressed, toggle]
    · have hj' : j ∈ L := by simpa [e] using hj
      rw [ih h.2 nd'.2 hj']
      cases eq : mask i w <;> simp [gate, eq, bit_dressed, toggle, e, h.1 j hj]

def maskedBit (w : Ω) (i : V) : Bool := g.bit w i ^^ mask i w

theorem bit_encode (h : g.Compatible mask g.order) (w : Ω) :
    g.bit (g.encode mask g.order w) = g.maskedBit mask w :=
  funext fun i => g.encode_on mask g.order h g.nd i (g.full i) w

def maskedFlip (i : V) (w : Ω) : Ω :=
  g.decode mask g.order (g.dressed i (g.encode mask g.order w))

theorem masked_action (h : g.Compatible mask g.order) (i : V) (w : Ω) :
    g.maskedBit mask (g.maskedFlip mask i w) = toggle i (g.maskedBit mask w) := by
  rw [← bit_encode _ _ h, maskedFlip, encode_decode _ _ _ h, bit_dressed, bit_encode _ _ h]

theorem masked_twice (h : g.Compatible mask g.order) (i : V) (w : Ω) :
    g.maskedFlip mask i (g.maskedFlip mask i w) = w := by
  unfold maskedFlip
  rw [encode_decode _ _ _ h, dressed_twice, decode_encode _ _ _ h]

theorem masked_comm (h : g.Compatible mask g.order) (i j : V) (w : Ω) :
    g.maskedFlip mask i (g.maskedFlip mask j w) =
    g.maskedFlip mask j (g.maskedFlip mask i w) := by
  unfold maskedFlip
  rw [encode_decode _ _ _ h, encode_decode _ _ _ h, dressed_comm]

#print axioms bit_world
#print axioms world_origin
#print axioms origin_world
#print axioms overwrite
#print axioms bit_dressed
#print axioms origin_dressed
#print axioms dressed_twice
#print axioms dressed_comm
#print axioms dressed_invariant
#print axioms early_readout
#print axioms dressed_preserves
#print axioms gate_twice
#print axioms encode_decode
#print axioms decode_encode
#print axioms encode_off
#print axioms encode_on
#print axioms bit_encode
#print axioms masked_action
#print axioms masked_twice
#print axioms masked_comm

end Frame

end ReversibleSettings
