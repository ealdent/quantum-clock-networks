import HalfDualProbe
import Mathlib.Data.Finset.NoncommProd

/-! # Finite products and the exact ADM shift derivation -/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 215000
set_option maxHeartbeats 1050000

def word (I : Finset ℕ) (b : ℕ → L) : Wave :=
  I.noncommProd (fun i => mult (b i)) (fun i _ j _ _ => mult_comm (b i) (b j)) seed

variable {I : Finset ℕ} {i : ℕ} {G : L → Prop}

theorem word_insert (hi : i ∉ I) (b : ℕ → L) :
    word (insert i I) b = mult (b i) (word I b) := by
  unfold word
  rw [Finset.noncommProd_insert_of_notMem I _ _ _ hi]
  rfl

theorem word_empty (b : ℕ → L) : word ∅ b = seed := rfl

theorem word_congr {b c : ℕ → L} (h : ∀ i ∈ I, b i = c i) : word I b = word I c := by
  induction I using Finset.induction_on with
  | empty => rfl
  | @insert i I hi ih =>
    rw [word_insert hi,word_insert hi,h i (Finset.mem_insert_self _ _),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

theorem word_skip (hi : i ∉ I) (b : ℕ → L) (a : L) :
    word I (Function.update b i a) = word I b := by
  exact word_congr fun j hj => Function.update_of_ne (show j ≠ i from
    fun e => hi (e ▸ hj)) _ _

theorem word_set (hi : i ∈ I) (b : ℕ → L) (a : L) :
    word I (Function.update b i a) = mult a (word (I.erase i) b) := by
  conv => lhs; rw [← Finset.insert_erase hi]
  rw [word_insert (Finset.notMem_erase _ _),Function.update_self,word_skip (Finset.notMem_erase _ _)]

theorem word_mem (b : ℕ → L) (h : ∀ i, Movable G (b i)) : word I b ∈ domain G := by
  induction I using Finset.induction_on with
  | empty => exact seed_mem _
  | @insert i I hi ih =>
    rw [word_insert hi,← waveMul_atom]
    exact waveMul_mem (h i).atom_mem ih

theorem mult_congr {a b : L} (e : atom a = atom b) : mult a = mult b := by
  apply LinearMap.ext
  intro p
  rw [← waveMul_atom,e,waveMul_atom]

theorem mult_diff (a b : L) (p : Wave) : mult (a-b) p = mult a p - mult b p := by
  have e : atom (a-b) = atom a - atom b := by
    rw [eq_sub_iff_add_eq,← atom_add,show a-b+b = a by ring]
  rw [← waveMul_atom,← waveMul_atom,← waveMul_atom,e]
  apply Subtype.ext
  funext z
  change ( (atom a).val z - (atom b).val z ) * p.val z =
    (atom a).val z * p.val z - (atom b).val z * p.val z
  rw [sub_mul]

theorem mult_real (r : ℝ) (a : L) (p : Wave) :
    mult (r • a) p = (r:ℂ) • mult a p := by
  rw [← waveMul_atom,← waveMul_atom,atom_smul]
  apply Subtype.ext
  funext z
  change (r • (atom a).val z) * p.val z = (r:ℂ) * ((atom a).val z * p.val z)
  rw [Complex.real_smul,mul_assoc]

theorem deriv_word (u : R) (I : Finset ℕ) (b : ℕ → L) :
    deriv u (word I b) = ∑ i ∈ I, word I (Function.update b i (hit (b i) u)) := by
  induction I using Finset.induction_on with
  | empty => rw [word_empty,deriv,LinearMap.smul_apply,D_seed,smul_zero,Finset.sum_empty]
  | @insert i I hi ih =>
    rw [word_insert hi,deriv_mult,ih,Finset.sum_insert hi,word_insert hi,Function.update_self,
      word_skip hi,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [word_insert hi,Function.update_of_ne (show i ≠ j from fun e => hi (e.symm ▸ hj))]

#print axioms word_set
#print axioms word_mem
#print axioms mult_diff
#print axioms deriv_word
end ADM.Quantum.Half.Dual
