import SplitRepeatSymbol

/-! # Constant field translations by fixed commutators -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

/-- Dirac bracket on a common algebraic invariant domain. -/
def act (Z : A) : A →ₗ[ℂ] A where
  toFun X := (-Complex.I) • (Z * X - X * Z)
  map_add' X Y := by simp only [mul_add,add_mul,smul_sub,smul_add]; abel
  map_smul' a X := by
    simp only [RingHom.id_apply,mul_smul_comm,smul_mul_assoc,←smul_sub]
    rw [smul_comm]

theorem act_def (Z X : A) : act Z X = (-Complex.I) • (Z * X - X * Z) := rfl
theorem act_left (X : A) : act (1:A) X = 0 := by simp [act_def]
theorem act_right (Z : A) : act Z 1 = 0 := by simp [act_def]

theorem act_flip (X Y : A) : act X Y = -act Y X := by
  rw [act_def,act_def,←smul_neg,neg_sub]

theorem act_mul (Z X Y : A) :
    act Z (X*Y) = act Z X * Y + X * act Z Y := by
  simp only [act_def,smul_mul_assoc,mul_smul_comm,mul_sub,sub_mul,mul_assoc,smul_sub]
  abel

theorem act_swap {Z X : A} (h : act Z X = 0) (Y : A) :
    act Z (act X Y) = act X (act Z Y) := by
  rw [act_def X Y,map_smul,map_sub,act_mul,act_mul,h,zero_mul,mul_zero,zero_add,add_zero]
  rfl

theorem map_contract (L : A →ₗ[ℂ] A) (d : ι → ℂ) (f : List ι → A) (l : List ι) :
    L (SplitWick.contract d f l) = SplitWick.contract d (fun r => L (f r)) l := by
  simp only [SplitWick.contract,slots_index,map_sum,map_smul]

variable {Z : A} {v : ι → ℝ} {F : Family ι A}

def Varies (F : Family ι A) (Z : A) (v : ι → ℝ) : Prop :=
  ∀ a, act Z (F.φ a) = (v a:ℂ) • (1:A)

theorem Varies.word (h : Varies F Z v) (l : List ι) :
    act Z (F.W l) = SplitWick.contract (fun a => (v a:ℂ)) F.W l := by
  suffices ∀ k : ℕ, ∀ l : List ι, l.length ≤ k →
      act Z (F.W l) = SplitWick.contract (fun a => (v a:ℂ)) F.W l from this _ l le_rfl
  intro k
  induction k with
  | zero =>
    intro l hl
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    rw [e,Family.W_nil,act_right,contract_nil]
  | succ k ih =>
    rintro (_ | ⟨a,l⟩) hl
    · rw [Family.W_nil,act_right,contract_nil]
    have ht : l.length ≤ k := Nat.le_of_succ_le_succ hl
    have sub : SplitWick.contract (F.C a) (fun r => act Z (F.W r)) l =
        SplitWick.contract (F.C a) (SplitWick.contract (fun b => (v b : ℂ)) F.W) l :=
      contract_congr _ _ (fun _ r hr => ih r (le_trans (cut_info hr).2.1.le ht))
    rw [Family.W_cons,map_sub,act_mul,h,smul_mul_assoc,one_mul,ih l ht,
      map_contract,sub,contract_comm,contract_cons,add_sub_assoc]
    simp only [Family.W_cons,contract_sub,contract_mul_left]

def traced (v : ι → ℝ) (P : Block ι) := Block.collect P.terms fun i =>
  (per (P.w i) fun a r => Block.atom (v a) r).scale (P.c i)

theorem Varies.wick (h : Varies F Z v) (P : Block ι) :
    act Z (P.wick F) = (traced v P).wick F := by
  rw [traced,Block.wick_collect,Block.wick]
  simp only [map_sum,map_smul,h.word,Block.wick_scale,wick_per,Block.wick_atom,SplitWick.contract]

theorem Varies.iter (h : Varies F Z v) (m : ℕ) (P : Block ι) :
    (act Z)^[m] (P.wick F) = ((traced v)^[m] P).wick F := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,h.wick]

#print axioms act_def
#print axioms act_left
#print axioms act_right
#print axioms act_flip
#print axioms act_mul
#print axioms act_swap
#print axioms map_contract
#print axioms Varies.word
#print axioms Varies.wick
#print axioms Varies.iter

end ADM.Split.Repeat
