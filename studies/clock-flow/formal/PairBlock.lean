import ClockFlow.SectorLift

/-! Block-diagonal matrices with one target site. A control is a
test on the other sites. All formulas are in the joint sign basis. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Finset Cells Rungs
variable {n : ℕ}

abbrev Word (n : ℕ) := Register n
abbrev Table (n : ℕ) := Local (Word n)

def set (s : Word n) (k : Fin n) (b : Bool) := Function.update s k b

@[simp] theorem see (s : Word n) (k : Fin n) (b : Bool) : set s k b k=b :=
  Function.update_self _ _ _

@[simp] theorem unchanged (s : Word n) (k : Fin n) : set s k (s k)=s :=
  Function.update_eq_self _ _

@[simp] theorem twice (s : Word n) (k : Fin n) (a b : Bool) :
    set (set s k a) k b = set s k b := Function.update_idem _ _ _

theorem away (s : Word n) {k j : Fin n} (b : Bool) (h : j≠k) :
    set s k b j = s j := by simp [set,h]

def Omits {R : Type*} (k : Fin n) (f : Word n → R) :=
  ∀ s b, f (set s k b) = f s

def block (k : Fin n) (F : Word n → Qubit) : Table n :=
  Matrix.of fun s t => if set s k (t k) = t then F s (s k) (t k) else 0

theorem block_val (k : Fin n) (F : Word n → Qubit) (s t : Word n) :
    block k F s t = if set s k (t k)=t then F s (s k) (t k) else 0 := rfl

theorem row (k : Fin n) (F : Word n → Qubit) (s : Word n) (v : Word n → ℂ) :
    (block k F *ᵥ v) s = ∑ b, F s (s k) b * v (set s k b) := by
  have entry (t : Word n) : block k F s t =
      ∑ b, if set s k b=t then F s (s k) b else 0 := by
    rw [sum_eq_single (t k)]
    · rfl
    · intro b _ h
      exact if_neg (fun e => h ((see s k b).symm.trans (congrFun e k)))
    · simp
  simp only [mulVec,dotProduct,entry,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem block_mul {k : Fin n} (F G : Word n → Qubit) (h : Omits k G) :
    block k F * block k G = block k (fun s => F s * G s) := by
  apply Matrix.ext
  intro s t
  change (block k F *ᵥ (fun u => block k G u t)) s = _
  rw [row]
  simp only [block_val,twice,h _ _,see,Matrix.mul_apply]
  split_ifs <;> simp

theorem block_one (k : Fin n) : block k (fun _ => 1) = 1 := by
  apply Matrix.ext
  intro s t
  rw [block_val,one_apply,one_apply]
  by_cases w : s=t
  · subst t; simp
  rw [if_neg w]
  split_ifs with a b <;> try rfl
  rw [← b,unchanged] at a
  exact (w a).elim

theorem block_star {k : Fin n} {F : Word n → Qubit} (h : Omits k F) :
    (block k F)ᴴ = block k (fun s => (F s)ᴴ) := by
  apply Matrix.ext
  intro s t
  have r : set t k (s k) = s ↔ set s k (t k) = t := by
    constructor <;> intro w <;> rw [← w] <;> simp
  simp only [conjTranspose_apply,block_val,r]
  split_ifs with p
  · have a : F t = F s := by rw [← p,h _ _]
    rw [a]
  simp

def gate (k : Fin n) (f : Word n → Bool) (U : Qubit) :=
  block k fun s => if f s then U else 1

theorem qualified {k : Fin n} {f : Word n → Bool} (h : Omits k f) (U : Qubit) :
    Omits k (fun s => if f s then U else 1) := fun s b => by simp only [h s b]

theorem gate_star {k : Fin n} {f : Word n → Bool} (h : Omits k f) (U : Qubit) :
    (gate k f U)ᴴ = gate k f Uᴴ := by
  rw [gate,block_star (qualified h U)]
  simp [gate,apply_ite Matrix.conjTranspose]

theorem gate_rev {k : Fin n} {f : Word n → Bool} {U : Qubit}
    (h : Omits k f) (u : Reversible U) : Reversible (gate k f U) := by
  constructor
  · rw [gate_star h,gate,gate,block_mul _ _ (qualified h U),← block_one k]
    congr 1
    funext s
    split_ifs <;> simp [u.1]
  rw [gate_star h,gate,gate,block_mul _ _ (qualified h Uᴴ),← block_one k]
  congr 1
  funext s
  split_ifs <;> simp [u.2]

end ClockFlow.TwoSite
