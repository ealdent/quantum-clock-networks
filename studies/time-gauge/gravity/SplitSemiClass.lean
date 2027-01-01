import SplitStencilPoisson

/-! # Exact polynomial Poisson rules on the full lattice configuration space -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit Finset
open scoped BigOperators
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ} {κ : Type} {p q : Config n κ → ℝ}

/-- A finite real polynomial in the lattice coordinates. -/
def Smooth (p : Config n κ → ℝ) : Prop := ∃ P : Chart n κ, P.eval = p

theorem Smooth.eval (P : Chart n κ) : Smooth P.eval := ⟨P, rfl⟩

theorem Smooth.const (a : ℝ) : Smooth (n := n) (κ := κ) (fun _ => a) :=
  ⟨Block.atom a [], by funext x; simp [mono]⟩

theorem Smooth.letter (a : Addr n κ) : Smooth (fun x : Config n κ => x a) :=
  ⟨Block.atom 1 [a], by funext x; simp [mono]⟩

theorem Smooth.word (l : List (Addr n κ)) : Smooth (fun x : Config n κ => mono x l) :=
  ⟨Block.atom 1 l, by funext x; simp⟩

theorem Smooth.add (hp : Smooth p) (hq : Smooth q) : Smooth (p + q) := by
  obtain ⟨P, rfl⟩ := hp
  obtain ⟨Q, rfl⟩ := hq
  exact ⟨P.plus Q, by funext x; exact Block.eval_plus _ _ _⟩

theorem Smooth.mul (hp : Smooth p) (hq : Smooth q) : Smooth (p * q) := by
  obtain ⟨P, rfl⟩ := hp
  obtain ⟨Q, rfl⟩ := hq
  exact ⟨P.prod Q, by funext x; exact Block.eval_prod _ _ _⟩

theorem Smooth.neg (hp : Smooth p) : Smooth (-p) := by
  obtain ⟨P, rfl⟩ := hp
  exact ⟨P.scale (-1), by funext x; simp⟩

theorem Smooth.sub (hp : Smooth p) (hq : Smooth q) : Smooth (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem Smooth.smul (a : ℝ) (hp : Smooth p) : Smooth (a • p) := by
  obtain ⟨P, rfl⟩ := hp
  exact ⟨P.scale a, by funext x; simp⟩

theorem Smooth.sum {ι : Type} {s : Finset ι} {f : ι → Config n κ → ℝ}
    (hf : ∀ i ∈ s, Smooth (f i)) : Smooth (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Smooth.const 0
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem Smooth.grid (n : ℕ) (e : Form κ) : Smooth (e.grid n) :=
  ⟨Split.grid n e, eval_grid n e⟩

variable [DecidableEq κ]

/-- The ordinary coordinate derivative used by the lattice bracket exists. -/
theorem Smooth.hasDerivAt (hp : Smooth p) (a : Addr n κ) (x : Config n κ) :
    HasDerivAt (fun t : ℝ => p (fun b => x b + t * hit a b)) (coord p a x) 0 := by
  obtain ⟨P, rfl⟩ := hp
  rw [coord_block]
  exact HasDerivAt.fun_sum (A := fun i t => P.c i * mono (fun b => x b + t * hit a b) (P.w i))
    (fun i _ => (mono_derivative x (hit a) (P.w i)).const_mul (P.c i))

theorem coord_letter (a b : Addr n κ) (x : Config n κ) :
    coord (fun y => y b) a x = hit a b := by
  apply HasDerivAt.deriv
  simpa [hit] using ((hasDerivAt_id' (0 : ℝ)).mul_const (hit a b)).const_add (x b)

theorem coord_add (hp : Smooth p) (hq : Smooth q) (a : Addr n κ) (x : Config n κ) :
    coord (p + q) a x = coord p a x + coord q a x :=
  ((hp.hasDerivAt a x).add (hq.hasDerivAt a x)).deriv

theorem coord_mul (hp : Smooth p) (hq : Smooth q) (a : Addr n κ) (x : Config n κ) :
    coord (p * q) a x = coord p a x * q x + p x * coord q a x := by
  apply HasDerivAt.deriv
  simpa [hit] using (hp.hasDerivAt a x).mul (hq.hasDerivAt a x)

variable [Fintype κ]

theorem Smooth.poisson (hp : Smooth p) (hq : Smooth q) : Smooth (SplitLimit.poisson p q) := by
  obtain ⟨P, rfl⟩ := hp
  obtain ⟨Q, rfl⟩ := hq
  exact ⟨bracket (symp n) P Q, eval_bracket P Q⟩

theorem Smooth.tree (n : ℕ) (t : SplitLimit.Tree κ) : Smooth (t.grid n) := by
  rw [SplitLimit.Tree.grid_expansion]
  exact Smooth.grid n t.expansion

theorem poisson_const_left (a : ℝ) (p : Config n κ → ℝ) :
    poisson (fun _ => a) p = 0 := by
  funext x
  simp [poisson, coord]

theorem poisson_letter (a b : Addr n κ) :
    poisson (fun x => x a) (fun x => x b) = fun _ => symp n a b := by
  funext x
  simp only [poisson, coord_letter, symp_eq]

theorem poisson_skew (p q : Config n κ → ℝ) :
    poisson p q = -poisson q p := by
  funext x
  simp only [poisson, Pi.neg_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
  ring

theorem poisson_add_left (hp : Smooth p) (hq : Smooth q) (r : Config n κ → ℝ) :
    poisson (p + q) r = poisson p r + poisson q r := by
  funext x
  simp only [Pi.add_apply, poisson, coord_add hp hq, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
  ring

theorem poisson_mul_left (hp : Smooth p) (hq : Smooth q) (r : Config n κ → ℝ) :
    poisson (p * q) r = p * poisson q r + poisson p r * q := by
  funext x
  simp only [Pi.add_apply, Pi.mul_apply, poisson, coord_mul hp hq, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
  ring

theorem poisson_const_right (a : ℝ) (p : Config n κ → ℝ) :
    poisson p (fun _ => a) = 0 := by
  rw [poisson_skew, poisson_const_left, neg_zero]

theorem poisson_add_right (hp : Smooth p) (hq : Smooth q) (r : Config n κ → ℝ) :
    poisson r (p + q) = poisson r p + poisson r q := by
  rw [poisson_skew, poisson_add_left hp hq, poisson_skew p r, poisson_skew q r]
  abel

theorem poisson_mul_right (hp : Smooth p) (hq : Smooth q) (r : Config n κ → ℝ) :
    poisson r (p * q) = p * poisson r q + poisson r p * q := by
  rw [poisson_skew, poisson_mul_left hp hq, poisson_skew p r, poisson_skew q r]
  simp [add_comm]

theorem poisson_smul_left (a : ℝ) (hp : Smooth p) (r : Config n κ → ℝ) :
    poisson (a • p) r = a • poisson p r := by
  have to_mul (f : Config n κ → ℝ) : a • f = (fun _ => a) * f := by
    funext x
    simp
  rw [to_mul, to_mul, poisson_mul_left (Smooth.const a) hp,
    poisson_const_left, zero_mul, add_zero]

theorem poisson_smul_right (a : ℝ) (hp : Smooth p) (r : Config n κ → ℝ) :
    poisson r (a • p) = a • poisson r p := by
  rw [poisson_skew, poisson_smul_left a hp, poisson_skew p r, smul_neg, neg_neg]

theorem poisson_sum_left {ι : Type} {s : Finset ι} {f : ι → Config n κ → ℝ}
    (hf : ∀ i ∈ s, Smooth (f i)) (r : Config n κ → ℝ) :
    poisson (∑ i ∈ s, f i) r = ∑ i ∈ s, poisson (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; exact poisson_const_left 0 r
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, Smooth (f i) := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, poisson_add_left (hf a (mem_insert_self _ _))
      (Smooth.sum hs), ih hs]

theorem poisson_sum_right {ι : Type} {s : Finset ι} {f : ι → Config n κ → ℝ}
    (hf : ∀ i ∈ s, Smooth (f i)) (r : Config n κ → ℝ) :
    poisson r (∑ i ∈ s, f i) = ∑ i ∈ s, poisson r (f i) := by
  rw [poisson_skew, poisson_sum_left hf, ← Finset.sum_neg_distrib]
  exact sum_congr rfl fun i _ => (poisson_skew _ _).symm

#print axioms Smooth
#print axioms Smooth.eval
#print axioms Smooth.const
#print axioms Smooth.letter
#print axioms Smooth.word
#print axioms Smooth.add
#print axioms Smooth.mul
#print axioms Smooth.neg
#print axioms Smooth.sub
#print axioms Smooth.smul
#print axioms Smooth.sum
#print axioms Smooth.grid
#print axioms Smooth.hasDerivAt
#print axioms coord_letter
#print axioms coord_add
#print axioms coord_mul
#print axioms Smooth.poisson
#print axioms Smooth.tree
#print axioms poisson_const_left
#print axioms poisson_letter
#print axioms poisson_skew
#print axioms poisson_add_left
#print axioms poisson_mul_left
#print axioms poisson_const_right
#print axioms poisson_add_right
#print axioms poisson_mul_right
#print axioms poisson_smul_left
#print axioms poisson_smul_right
#print axioms poisson_sum_left
#print axioms poisson_sum_right

end ADM.Split.Semi
