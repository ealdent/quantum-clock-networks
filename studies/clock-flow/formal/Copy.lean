import ClockFlow.Qubit

/-! A single coherent program, an input bit and two record bits.
An arbitrary reference can be carried by each coefficient. -/
noncomputable section
namespace ClockFlow.Copy
open Complex Finset
abbrev Cell := Bool × Bool × Bool × Bool
variable {G : Type*}

def write : Cell → Cell
  | (p,x,m,n) => (p,x,m ^^ (p && x),n)

def copy : Cell → Cell
  | (p,x,m,n) => (p,x,m,n ^^ m)

theorem undo_write : Function.Involutive write := by
  rintro ⟨p,x,m,n⟩
  cases p <;> cases x <;> cases m <;> rfl

theorem undo_copy : Function.Involutive copy := by
  rintro ⟨p,x,m,n⟩
  cases m <;> cases n <;> rfl

def blank [Zero G] (a : Bool → Bool → G) : Cell → G
  | (p,x,m,n) => if m = false ∧ n = false then a p x else 0

theorem first [Zero G] (a : Bool → Bool → G) (p x m n : Bool) :
    blank a (write (p,x,m,n)) = if m = (p && x) ∧ n = false then a p x else 0 := by
  cases p <;> cases x <;> cases m <;> cases n <;> rfl

theorem second [Zero G] (a : Bool → Bool → G) (p x m n : Bool) :
    blank a (write (copy (p,x,m,n))) = if m = (p && x) ∧ n = m then a p x else 0 := by
  cases p <;> cases x <;> cases m <;> cases n <;> rfl

theorem restored (a : Cell → G) (v : Cell) : a (write (copy (copy (write v)))) = a v := by
  rw [undo_copy _,undo_write _]

variable [AddCommGroup G] [Module ℂ G]

def perm (f : Cell → Cell) : (Cell → G) →ₗ[ℂ] (Cell → G) where
  toFun x := x ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem square {f : Cell → Cell} (h : Function.Involutive f) (x : Cell → G) :
    perm f (perm f x) = x := by
  funext v
  exact congrArg x (h v)

theorem symmetric {f : Cell → Cell} (h : Function.Involutive f) (x y : Cell → ℂ) :
    ∑ v, star (perm f x v) * y v = ∑ v, star (x v) * perm f y v := by
  let e : Equiv.Perm Cell := ⟨f,f,h,h⟩
  rw [← Equiv.sum_comp e (fun v => star (x v) * perm f y v)]
  apply sum_congr rfl
  intro v _
  change star (x (f v)) * y v = star (x (f v)) * y (f (f v))
  rw [h v]

/-- Four calibrated involutions. All four factors of i are necessary.
The five other positions, including the reference, may be read directly. -/
theorem four (A B : G →ₗ[ℂ] G) (ha : ∀ u, A (A u) = u) (hb : ∀ u, B (B u) = u)
    (u : G) :
    let v := I • A u
    let w := I • B v
    let t := I • B w
    w = -(B (A u)) ∧ t = -v ∧ I • A t = u := by
  intro v w t
  have hw : w = -(B (A u)) := by
    unfold w v
    rw [map_smul,smul_smul,I_mul_I,neg_one_smul]
  have ht : t = -v := by
    unfold t w
    rw [map_smul,hb,smul_smul,I_mul_I,neg_one_smul]
  refine ⟨hw,ht,?_⟩
  rw [ht]
  unfold v
  rw [map_neg,map_smul,ha,smul_neg,smul_smul,I_mul_I,neg_one_smul,neg_neg]

end ClockFlow.Copy
