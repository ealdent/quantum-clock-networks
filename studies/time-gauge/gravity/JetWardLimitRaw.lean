import JetWardLimitOrdered

/-! # Ordered products, arbitrary finite arity, on the regulator domains -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Ordered
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 265000
set_option maxHeartbeats 1700000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable (A : Scheme E) {k n j : ℕ}

def product (f : Fin k → R) := raw A (List.ofFn f)

theorem product_nil (f : Fin 0 → R) : product A f = 1 := by
  rw [product,List.ofFn_zero,raw]

theorem product_cons (f : Fin (k+1) → R) :
    product A f = normal A (f 0) * product A (Fin.tail f) := by
  rw [product,List.ofFn_succ,raw]
  rfl

theorem product_degree (f : Fin k → R) : Degree A k (product A f) := by
  simpa only [product,List.length_ofFn] using Degree.word (A:=A) (List.ofFn f)

theorem product_add (f : Fin k → R) (i : Fin k) (u v : R) :
    product A (Function.update f i (u+v)) =
      product A (Function.update f i u) + product A (Function.update f i v) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => rw [product_cons,product_cons,product_cons]
              simp only [Fin.tail_update_zero,Function.update_self,normal_add,add_mul]
    | succ i =>
      rw [product_cons,product_cons,product_cons]
      simp only [Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero i).symm,
        ih,mul_add]

theorem product_scale (f : Fin k → R) (i : Fin k) (r : ℝ) (u : R) :
    product A (Function.update f i (r • u)) = r • product A (Function.update f i u) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      rw [product_cons,product_cons]
      simp only [Fin.tail_update_zero,Function.update_self,normal_scale,smul_mul_assoc]
    | succ i =>
      rw [product_cons,product_cons]
      simp only [Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero i).symm,
        ih,mul_smul_comm]

def plain (k : ℕ) : Net (Fin k) E := fun n => {
  toFun := fun f => state A (product A f) n
  map_update_add' := by
    let eq : DecidableEq (Fin k) := inferInstance
    intro inst f i u v
    have he : inst = eq := Subsingleton.elim _ _
    subst inst
    rw [product_add]
    rfl
  map_update_smul' := by
    let eq : DecidableEq (Fin k) := inferInstance
    intro inst f i r u
    have he : inst = eq := Subsingleton.elim _ _
    subst inst
    rw [product_scale]
    rfl
}

theorem plain_apply (f : Fin k → R) (n : ℕ) :
    plain A k n f = state A (product A f) n := rfl

theorem plain_word (f : Fin k → R) (n : ℕ) :
    plain A k n f = (A n).word (List.ofFn f) := raw_seed A _ _

variable {A} {u : R} {D : OpNet E}

theorem product_row (hr : Smeared A) (f : Fin k → R)
    (i : Fin k) (x y : E n) :
    Small (fun g => ⟪x,product A (Function.update f i g) n y⟫_ℝ) := by
  induction k generalizing x with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [product_cons,Fin.tail_update_zero,Function.update_self,
        Pi.mul_apply,Module.End.mul_apply,normal]
      exact hr n _ _
    | succ i =>
      rw [show (fun g => ⟪x,product A (Function.update f i.succ g) n y⟫_ℝ) =
          fun g => ⟪(A n).H (f 0) x,
            product A (Function.update (Fin.tail f) i g) n y⟫_ℝ by
        funext g
        rw [product_cons,Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero _).symm,
          (A n).symm]
        rfl]
      exact ih _ _ _

def changeOp (A : Scheme E) (u : R) (f : Fin k → R) : OpNet E :=
  ∑ i, product A (Function.update f i (Stage.rho u (f i)))

theorem change_cons (A : Scheme E) (u : R) (f : Fin (k+1) → R) :
    changeOp A u f = normal A (Stage.rho u (f 0)) * product A (Fin.tail f) +
      normal A (f 0) * changeOp A u (Fin.tail f) := by
  rw [changeOp,Fin.sum_univ_succ,product_cons,Fin.tail_update_zero,Function.update_self,
    changeOp,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [product_cons,Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero _).symm]
  rfl

theorem product_response (hm : Mixed A j u D) (hk : k ≤ 2*j) (f : Fin k → R) :
    Responds A D j k (product A f) (changeOp A u f) := by
  induction k with
  | zero =>
    refine ⟨product_degree _ _,?_⟩
    rw [product_nil,changeOp,Fin.sum_univ_zero,comm,one_mul,mul_one,sub_self,sub_zero]
    exact silent_zero _ _ _
  | succ k ih =>
    rw [change_cons,product_cons]
    simpa only [Nat.add_comm 1 k] using
      (hm.normal (f 0)).mul (ih (by omega) (Fin.tail f)) (by omega)

#print axioms product_row
#print axioms product_response
end ADM.Quantum.JetWard.Regulated.Ordered
