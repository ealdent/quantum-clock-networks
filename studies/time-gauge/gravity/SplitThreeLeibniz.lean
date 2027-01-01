import SplitThreeJet

/-! # Leibniz rule for every divided trace derivative of a commutator -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
variable {n : ℕ}

/-- A divided trace derivative of an operator on the invariant polynomial core. -/
def part (k : ℕ) (X : End) : End :=
  (k.factorial:ℂ)⁻¹ • ((Repeat.act shiftTrace)^[k] X)

theorem part_eq (j k : ℕ) (e : E) :
    part k (W.action e j) = jet (W.index j) k e := by
  rw [part,jet_act,inv_smul_smul₀]
  exact_mod_cast Nat.factorial_ne_zero k

theorem part_next (n : ℕ) (X : End) :
    Repeat.act shiftTrace (part n X) = ((n:ℂ)+1) • part (n+1) X := by
  have h : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [part,part,map_smul,Function.iterate_succ_apply',Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,smul_smul,mul_inv,←mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem part_zero {m n : ℕ} {X : End} (hm : part m X = 0) (hn : m ≤ n) :
    part n X = 0 := by
  induction n,hn using Nat.le_induction with
  | base => exact hm
  | succ n _ ih =>
    have e := part_next n X
    rw [ih,map_zero,eq_comm,smul_eq_zero] at e
    exact e.resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

theorem deriv_act (Z X Y : End) :
    Repeat.act Z (Repeat.act X Y) =
      Repeat.act (Repeat.act Z X) Y + Repeat.act X (Repeat.act Z Y) := by
  rw [act_def X Y,map_smul,map_sub,act_mul,act_mul,act_def (Repeat.act Z X) Y,
    act_def X (Repeat.act Z Y),←smul_add]
  congr 1
  abel

theorem act_scalar (X Y : End) (z : ℂ) :
    Repeat.act (z • X) Y = z • Repeat.act X Y := by
  rw [act_flip,map_smul,act_flip Y X,smul_neg,neg_neg]

private theorem distribute (n : ℕ) (F : ℕ → End) :
    ((n:ℂ)+1) • (∑ k ∈ range (n+2), F k) =
      (∑ k ∈ range (n+1), ((k:ℂ)+1) • F (k+1)) +
      (∑ k ∈ range (n+1), ((n-k:ℕ)+1:ℂ) • F k) := by
  have s : ((n:ℂ)+1) • (∑ k ∈ range (n+2), F k) =
      ∑ k ∈ range (n+2), ((k:ℂ) • F k + (↑(n+1-k:ℕ):ℂ) • F k) := by
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro k hk
    have h : k ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [←add_smul,Nat.cast_sub h,Nat.cast_add,Nat.cast_one,add_sub_cancel]
  rw [s,sum_add_distrib,sum_range_succ',sum_range_succ (fun k => (↑(n+1-k:ℕ):ℂ) • F k)]
  simp only [Nat.cast_zero,zero_smul,add_zero,Nat.cast_add,Nat.cast_one,tsub_self]
  congr 1
  apply sum_congr rfl
  intro k hk
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show n+1-k = n-k+1 by omega,Nat.cast_add,Nat.cast_one]

theorem part_act (n : ℕ) (X Y : End) :
    part n (Repeat.act X Y) =
      ∑ k ∈ range (n+1), Repeat.act (part k X) (part (n-k) Y) := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply smul_right_injective _ hn
    dsimp only
    rw [←part_next,ih,map_sum,distribute,←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [deriv_act,part_next,part_next,act_scalar,map_smul,Nat.add_sub_add_right,
      show n+1-k = n-k+1 by omega]

#print axioms part_eq
#print axioms part_next
#print axioms part_zero
#print axioms deriv_act
#print axioms act_scalar
#print axioms part_act

end ADM.Split.Three
