import Std

/-! A product basis code viewed as local and exterior symbols.
The toggle theorem includes an extension on inaccessible local symbols.
No postulate about quantum channel realizability occurs in this file. -/
namespace Locality
variable {W L D M X V R : Type}

/-- If two codewords agree locally they must agree locally after the move. -/
def Factors (inside : W → L) (move : W → W) : Prop :=
  ∀ u v, inside u = inside v → inside (move u) = inside (move v)

def Invol {A : Type} (f : A → A) := ∀ a, f (f a) = a

theorem extension (inside : W → L) (move : W → W)
    (rev : Invol move) (ok : Factors inside move) :
    ∃ f : L → L, Invol f ∧ ∀ w, f (inside w) = inside (move w) := by
  classical
  let f : L → L := fun l =>
    if h : ∃ w, inside w = l then inside (move (Classical.choose h)) else l
  have acts (w : W) : f (inside w) = inside (move w) := by
    have h : ∃ u, inside u = inside w := ⟨w,rfl⟩
    simp only [f, dif_pos h]
    exact ok _ _ (Classical.choose_spec h)
  refine ⟨f, ?_, acts⟩
  intro l
  by_cases h : ∃ w, inside w = l
  · obtain ⟨w,rfl⟩ := h
    rw [acts,acts,rev]
  · have eq : f l = l := by simp [f,h]
    rw [eq,eq]

theorem local_iff (inside : W → L) (outside : W → D)
    (move : W → W) (rev : Invol move) :
    (∃ f : L → L, Invol f ∧ ∀ w, (f (inside w), outside w) =
       (inside (move w),outside (move w))) ↔
    (∀ w, outside w = outside (move w)) ∧ Factors inside move := by
  constructor
  · rintro ⟨f,_,act⟩
    refine ⟨fun w => congrArg Prod.snd (act w), ?_⟩
    intro u v h
    have e (w : W) : f (inside w) = inside (move w) := congrArg Prod.fst (act w)
    rw [← e u, ← e v, h]
  · rintro ⟨keep,ok⟩
    obtain ⟨f,inv,act⟩ := extension inside move rev ok
    exact ⟨f,inv, fun w => by rw [act,keep]⟩

/-- Change input coordinates one at a time, keeping p unchanged. -/
theorem determined_by_parent (all : List V) (p : V) (readout : (V → X) → M)
    (stable : ∀ i, i ≠ p → ∀ x y : V → X, (∀ j, j ≠ i → x j = y j) →
       readout x = readout y)
    (x y : V → X) (agree : x p = y p)
    (diff : ∀ i, x i ≠ y i → i ∈ all) : readout x = readout y := by
  classical
  induction all generalizing x with
  | nil =>
    have eq : x = y := by
      funext i
      apply Classical.byContradiction
      intro ne
      exact List.not_mem_nil (diff i ne)
    rw [eq]
  | cons i l ih =>
    let z : V → X := fun j => if j = i then y j else x j
    have yz : z p = y p := by simp [z,agree]
    have xz : readout x = readout z := by
      by_cases e : i = p
      · subst i
        have eq : x = z := by
          funext j
          by_cases h : j = p
          · subst j; simpa [z] using agree
          · simp [z,h]
        rw [eq]
      · exact stable i e x z (fun j h => by simp [z,h])
    refine xz.trans (ih z yz ?_)
    intro j ne
    by_cases h : j = i
    · simp [z,h] at ne
    · have neq : x j ≠ y j := by simpa [z,h] using ne
      simpa [h] using diff j neq

/-- The parent reads its private label on its own symbol. The child reads
    its own label and re-encodes it with the new memory. -/
theorem update_child (encode : M → X → R) (read : R → X)
    (decode : ∀ m x, read (encode m x) = x) (route : X → M)
    (newParent : X) (old : M) (child : X) :
    encode (route newParent) (read (encode old child)) =
    encode (route newParent) child := by rw [decode]

/-- A memory bit recording AND cannot be updated after flipping the first
    input without access to the other input, even if the local third label
    is held fixed. -/
theorem and_counterexample :
    ¬ ∃ f : Bool × Bool → Bool × Bool,
      ∀ a b : Bool, f (a, a && b) = (!a, (!a) && b) := by
  rintro ⟨_,h⟩
  have e := (h false false).symm.trans (h false true)
  contradiction

#print axioms extension
#print axioms local_iff
#print axioms determined_by_parent
#print axioms update_child
#print axioms and_counterexample
end Locality

namespace Locality
open Lean.Grind Std
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- The two endpoint potentials cancel a Laplacian at a prescribed amplitude. -/
theorem edge_kernel (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    a - b + (b/a - 1)*a = 0 ∧ b - a + (a/b - 1)*b = 0 := by grind

/-- Ground-state transform, cleared of the positive denominators a*b. -/
theorem edge_square {Y : Type} [CommRing Y] (a b x y : Y) :
    b*b*x*x - 2*a*b*x*y + a*a*y*y = (b*x - a*y)^2 := by grind

/-- For an additive nonnegative expectation, vanishing of the whole
implies vanishing of each disconnected component's expectation. -/
theorem split_energy (a b : F) (ha : 0 ≤ a) (hb : 0 ≤ b) (z : a+b = 0) :
    a = 0 ∧ b = 0 := by grind

/-- A cut in the graph of local changes gives a conserved sector on the
support. A vector in the kernel has zero quadratic form on its cut part,
provided the compressed cross terms vanish. -/
theorem cut_form {A : Type} (v w : A) (form : A → A → F)
    (diag : 0 ≤ form v v) (diag' : 0 ≤ form w w)
    (cross : form v w = 0) (symm : form w v = 0)
    (ground : form v v + form v w + form w v + form w w = 0) :
    form v v = 0 ∧ form w w = 0 := by
  exact split_energy _ _ diag diag' (by grind)

#print axioms edge_kernel
#print axioms edge_square
#print axioms split_energy
#print axioms cut_form
end Locality
