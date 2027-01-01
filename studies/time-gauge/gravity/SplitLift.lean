import SplitOperator

/-!
# Keeping point-split pairs as separate atomic labels

One application of the normal operator creates two kinds of factors.
A single local integral keeps its old label. A contracted pair is tagged
by its two original labels, without assuming it defines a local density
at positive separation. Compression recovers the unsplit expression
as syntax, while the separated evaluation keeps both orientations.
-/

noncomputable section
namespace Wheeler.Poly
open TorusSpace
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

variable {L M : Type}

abbrev Wide (L : Type) := L ⊕ (L × L)

def relabel (u : L → M) : Poly L → Poly M
  | lit c => lit c
  | atom a => atom (u a)
  | add f g => add (relabel u f) (relabel u g)
  | mul f g => mul (relabel u f) (relabel u g)

@[simp] theorem relabel_lit (u : L → M) (c : ℝ) : relabel u (lit c) = lit c := rfl
@[simp] theorem relabel_atom (u : L → M) (a : L) : relabel u (atom a) = atom (u a) := rfl
@[simp] theorem relabel_add (u : L → M) (f g : Poly L) :
    relabel u (add f g) = add (relabel u f) (relabel u g) := rfl
@[simp] theorem relabel_mul (u : L → M) (f g : Poly L) :
    relabel u (mul f g) = mul (relabel u f) (relabel u g) := rfl

theorem ev_relabel (x : M → ℝ) (u : L → M) (F : Poly L) :
    ev x (relabel u F) = ev (x ∘ u) F := by
  induction F <;> simp_all

def compress (G : L → L → L) : Wide L → L := Sum.elim id (fun p => G p.1 p.2)

@[simp] theorem compress_inl (G : L → L → L) (a : L) : compress G (.inl a) = a := rfl
@[simp] theorem compress_inr (G : L → L → L) (a b : L) : compress G (.inr (a,b)) = G a b := rfl

theorem relabel_inl (G : L → L → L) (F : Poly L) :
    relabel (compress G) (relabel Sum.inl F) = F := by
  induction F <;> simp_all

/-- Contract one fixed atom with each factor, keeping other factors local. -/
def liftRow (a : L) : Poly L → Poly (Wide L)
  | lit _ => lit 0
  | atom b => atom (.inr (a,b))
  | add f g => add (liftRow a f) (liftRow a g)
  | mul f g => add (mul (liftRow a f) (relabel Sum.inl g))
      (mul (relabel Sum.inl f) (liftRow a g))

def liftGamma : Poly L → Poly L → Poly (Wide L)
  | lit _, _ => lit 0
  | atom a, g => liftRow a g
  | add f g, h => add (liftGamma f h) (liftGamma g h)
  | mul f g, h => add (mul (liftGamma f h) (relabel Sum.inl g))
      (mul (relabel Sum.inl f) (liftGamma g h))

def liftKin : Poly L → Poly (Wide L)
  | lit _ | atom _ => lit 0
  | add f g => add (liftKin f) (liftKin g)
  | mul f g => add (add (mul (liftKin f) (relabel Sum.inl g))
      (mul (relabel Sum.inl f) (liftKin g))) (mul (lit 2) (liftGamma f g))

def liftH (V : L) (F : Poly L) : Poly (Wide L) :=
  add (mul (lit (-1)) (liftKin F)) (mul (atom (.inl V)) (relabel Sum.inl F))

theorem relabel_liftRow (G : L → L → L) (a : L) (F : Poly L) :
    relabel (compress G) (liftRow a F) = delta (G a) F := by
  induction F <;> simp [liftRow, delta, relabel_inl, *]

theorem relabel_liftGamma (G : L → L → L) (F P : Poly L) :
    relabel (compress G) (liftGamma F P) = gamma G F P := by
  induction F <;> simp [liftGamma, gamma, relabel_inl, relabel_liftRow, *]

theorem relabel_liftKin (G : L → L → L) (F : Poly L) :
    relabel (compress G) (liftKin F) = kin G F := by
  induction F <;> simp [liftKin, kin, relabel_inl, relabel_liftGamma, *]

theorem relabel_liftH (G : L → L → L) (V : L) (F : Poly L) :
    relabel (compress G) (liftH V F) = H G V F := by
  simp [liftH, H, relabel_inl, relabel_liftKin]

variable {J : Type} [Fintype J] [DecidableEq J]
    (B : Region J) (z : B.Config) (k : B.Kernel)

theorem split_gamma (V a b : B.Form) :
    (splitPair 0 (B.mom z a) (k.A z (B.mom z b)) +
     splitPair 0 (B.mom z b) (k.A z (B.mom z a))) / 2 =
      B.calculus.value z ((B.normal k V).N a b) := by
  rw [splitPair_zero, splitPair_zero, k.sym z (B.mom z b), ((B.normal k V).sym z).on_atom]
  change (_ + _) / 2 = pairing (B.mom z a) (k.A z (B.mom z b))
  ring

private def translateLinear (e : Point) : Module.End ℝ (Fields J) where
  toFun p i := translate e (p i)
  map_add' p r := by
    funext i
    apply eval_ext
    intro y
    simp only [Pi.add_apply, eval_translate, map_add]
  map_smul' c p := by
    funext i
    apply eval_ext
    intro y
    simp only [Pi.smul_apply, eval_translate, map_smul, RingHom.id_apply]

/-- The mean of the two orientations is bilinear even before
the separation tends to zero. -/
private def splitForm (e : Point) (A : Module.End ℝ (Fields J)) :
    Fields J →ₗ[ℝ] Fields J →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p r =>
    (pairing p (translateLinear e (A r)) + pairing r (translateLinear e (A p))) / 2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

omit [DecidableEq J] in
private theorem splitForm_apply (e : Point) (A : Module.End ℝ (Fields J)) (p r : Fields J) :
    splitForm e A p r = (splitPair e p (A r) + splitPair e r (A p)) / 2 := rfl

variable (V : B.Form) (F P : Poly B.Form) (e : Point) (x : Wide B.Form → ℝ)
    (h₁ : ∀ a, x (.inl a) = B.calculus.value z a)
    (h₂ : ∀ a b, x (.inr (a,b)) =
      (splitPair e (B.mom z a) (k.A z (B.mom z b)) +
       splitPair e (B.mom z b) (k.A z (B.mom z a))) / 2)

include h₁ in
theorem ev_inl : ev x (relabel Sum.inl F) = B.calculus.val z F := by
  rw [ev_relabel]
  exact congrArg (fun f => ev f F) (funext h₁)

include h₁ h₂

private theorem ev_liftRow (a : B.Form) :
    ev x (liftRow a F) = splitForm e (k.A z) (B.mom z a) (B.calculus.grad z F) := by
  induction F with
  | lit => simp [liftRow, Calculus.grad]
  | atom b => exact h₂ a b
  | add _ _ hf hg => simp only [liftRow, ev_add, Calculus.grad, map_add, hf, hg]
  | mul f g hf hg =>
    simp only [liftRow, ev_add, ev_mul, ev_inl B z _ x h₁, Calculus.grad,
      map_add, map_smul, smul_eq_mul, hf, hg]
    ring

private theorem ev_liftGamma :
    ev x (liftGamma F P) =
      splitForm e (k.A z) (B.calculus.grad z F) (B.calculus.grad z P) := by
  induction F with
  | lit => simp [liftGamma, Calculus.grad]
  | atom a => exact ev_liftRow B z k P e x h₁ h₂ a
  | add _ _ hf hg =>
    simp only [liftGamma, ev_add, Calculus.grad, map_add, LinearMap.add_apply, hf, hg]
  | mul f g hf hg =>
    simp only [liftGamma, ev_add, ev_mul, ev_inl B z _ x h₁, Calculus.grad, map_add,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hf, hg]
    ring

theorem ev_liftKin : ev x (liftKin F) = B.splitKinetic z k F e := by
  induction F with
  | lit | atom => simp [liftKin]
  | add _ _ hf hg => rw [liftKin, ev_add, B.split_add, hf, hg]
  | mul f g hf hg =>
    rw [liftKin, ev_add, ev_add, ev_mul, ev_mul, ev_mul, ev_lit, hf, hg, ev_inl B z _ x h₁,
      ev_inl B z _ x h₁, ev_liftGamma B z k _ _ e x h₁ h₂, splitForm_apply, B.split_mul]
    ring

theorem ev_liftH : ev x (liftH V F) = B.splitH z k V F e := by
  rw [liftH, ev_add, ev_mul, ev_mul, ev_lit, neg_one_mul, ev_atom, h₁,
    ev_liftKin B z k F e x h₁ h₂, ev_inl B z F x h₁]
  rfl

#print axioms ev_relabel
#print axioms relabel_liftGamma
#print axioms relabel_liftKin
#print axioms relabel_liftH
#print axioms split_gamma
#print axioms ev_liftKin
#print axioms ev_liftH
end Wheeler.Poly
