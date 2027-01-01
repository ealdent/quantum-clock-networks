import HalfDualDifferences

/-! # Eliminating finitely many bounded-order shift responses -/
noncomputable section
namespace ADM.Quantum.Half.Dual.Grid
open TorusSpace
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 860000

theorem power_minus {P Q : Op} (h : Commute P Q) {r m : ℕ} {F : Table}
    (e : (P^r) F = 0) (g : (Q^m) F = 0) : ((P-Q)^(r+m)) F = 0 := by
  induction r generalizing m F with
  | zero => rw [pow_zero,Module.End.one_apply] at e; rw [e,LinearMap.map_zero]
  | succ r ih =>
    induction m generalizing F with
    | zero => rw [pow_zero,Module.End.one_apply] at g; rw [g,LinearMap.map_zero]
    | succ m im =>
      rw [pow_succ,Module.End.mul_apply] at e g
      rw [show r+1+(m+1) = r+(m+1)+1 by omega,pow_succ,Module.End.mul_apply,
        LinearMap.sub_apply,LinearMap.map_sub,ih e
          (by rw [swap (h.symm.pow_left (m+1)),pow_succ,Module.End.mul_apply,g,
                  LinearMap.map_zero]),
        show r+(m+1) = r+1+m by omega,
        im (by rw [swap (h.pow_left (r+1)),pow_succ,Module.End.mul_apply,e,
                    LinearMap.map_zero]) g,sub_zero]

variable (t : R) (S : Finset ℕ) (i : ℕ)

theorem mask_as {F : Table} (h : front t F = 0) :
    eliminate t S F = mask t S F := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert j S hj ih =>
    rw [elim_insert _ _ _ hj,mask_insert _ _ _ hj,Module.End.mul_apply,ih,
      Module.End.mul_apply,side_eq,LinearMap.add_apply,swap (front_mask t S),h,
      LinearMap.map_zero,zero_add]

theorem mask_as_pow {F : Table} (h : front t F = 0) (r : ℕ) :
    (eliminate t S ^ r) F = (mask t S ^ r) F := by
  induction r with
  | zero => rw [pow_zero,pow_zero]
  | succ r ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,
      mask_as t S (by rw [swap ((front_mask t S).pow_right r),h,LinearMap.map_zero])]

theorem mask_slice {F G : Table} {n m : ℕ} (h : F n = G m) :
    (mask t S) F n = (mask t S) G m := by
  induction S using Finset.induction_on with
  | empty => exact h
  | @insert j S hj ih =>
    rw [mask_insert _ _ _ hj,Module.End.mul_apply,Module.End.mul_apply]
    funext x y
    change (mask t S) F n (t*x) y - (mask t S) F n x (bumpAt t j y) =
      (mask t S) G m (t*x) y - (mask t S) G m x (bumpAt t j y)
    rw [ih]

theorem masks_slice (r : ℕ) {F G : Table} {n m : ℕ} (h : F n = G m) :
    (mask t S ^ r) F n = (mask t S ^ r) G m := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    exact mask_slice t S ih

theorem side_nil {r : ℕ} {F : Table} (h : (side t i ^ r) F = 0)
    (hz : ∀ n, n < r → F n = 0) : F = 0 := by
  induction r generalizing F with
  | zero => exact h
  | succ r ih =>
    rw [pow_succ,Module.End.mul_apply] at h
    have hn : side t i F = 0 := by
      apply ih h
      intro n hl
      funext x y
      change F (n+1) x y - F n x (bumpAt t i y) = 0
      rw [hz (n+1) (by omega),hz n (by omega)]
      exact sub_zero 0
    funext n
    induction n with
    | zero => exact hz 0 (by omega)
    | succ n im =>
      funext x y
      have e : F (n+1) x y - F n x (bumpAt t i y) = 0 :=
        congrFun (congrFun (congrFun hn n) x) y
      rw [im] at e
      exact sub_eq_zero.mp e


theorem op_sum (A : Op) (I : Finset ℕ) (b : ℕ → Table) :
    A (∑ i ∈ I, b i) = ∑ i ∈ I, A (b i) := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,LinearMap.map_zero]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,LinearMap.map_add,ih]

private theorem selected {i : ℕ} (hi : i ∈ S) {r : ℕ} {F : Table}
    (h : (side t i ^ r) F = 0) : (eliminate t S ^ r) F = 0 := by
  have e : eliminate t S = eliminate t (S.erase i) * side t i := by
    rw [← (side_elim t i (S.erase i)).eq,
      ← elim_insert t i (S.erase i) (Finset.notMem_erase i S), Finset.insert_erase hi]
  rw [e,(side_elim t i (S.erase i)).symm.mul_pow,Module.End.mul_apply,h,LinearMap.map_zero]

/-- Eliminate all bounded-order terms in a Ward identity, preserving the
highest jet in the distinguished slot. -/
theorem elimination (I : Finset ℕ) {r m K : ℕ} (hK : r+m ≤ K)
    (b : ℕ → Table) (a : Table) (hbal : a + ∑ i ∈ I, b i = 0)
    (hsmall : ∀ i ∈ I, (side t i ^ r) (b i) = 0)
    (hgone : ∀ j ∈ I, j ∉ S → (mask t (insert j S) ^ m) (b j) = 0)
    (hlead : (front t ^ (K+1)) a = 0) :
    (mask t S ^ (r+m)) ((front t ^ K) a) = 0 := by
  let W : Table →ₗ[ℂ] Table := eliminate t S ^ r * front t ^ K * mask t S ^ m
  have kill : ∀ j ∈ I, W (b j) = 0 := by
    intro j hj
    change (eliminate t S ^ r) ((front t ^ K) ((mask t S ^ m) (b j))) = 0
    have e : (side t j ^ r) ((mask t S ^ m) (b j)) = 0 := by
      rw [swap (((side_mask t j S).pow_left r).pow_right m),hsmall j hj,LinearMap.map_zero]
    by_cases hs : j ∈ S
    · apply selected t S hs
      rw [swap (((front_side t j).symm.pow_left r).pow_right K),e,LinearMap.map_zero]
    · have he := hgone j hj hs
      rw [mask_insert _ _ _ hs,(gap_mask t j S).mul_pow,Module.End.mul_apply] at he
      have hd := power_minus (side_gap t j j) e he
      rw [side_eq,add_sub_cancel_right] at hd
      rw [power_more hK hd,LinearMap.map_zero]
  have e := congrArg W hbal
  rw [LinearMap.map_add,op_sum W,Finset.sum_eq_zero kill,add_zero,LinearMap.map_zero] at e
  change (eliminate t S ^ r) ((front t ^ K) ((mask t S ^ m) a)) = 0 at e
  rw [swap (((front_mask t S).pow_left K).pow_right m)] at e
  rw [pow_succ',Module.End.mul_apply] at hlead
  rw [mask_as_pow t S (by rw [swap ((front_mask t S).pow_right m),hlead,
      LinearMap.map_zero])] at e
  rw [pow_add,Module.End.mul_apply]
  exact e

#print axioms elimination
#print axioms power_minus
#print axioms mask_as_pow
#print axioms masks_slice
#print axioms side_nil
end ADM.Quantum.Half.Dual.Grid
