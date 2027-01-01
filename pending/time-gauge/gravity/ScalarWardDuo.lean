import ScalarWardPartner

/-!
# The two-slot base of the induction

It suffices to move one active letter in the 01 plane while fixing every
other label. In particular, no Lie algebra action or spatial regularity
of the output maps is needed.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

variable {j : ι} {S : Finset ι}

def column (T : Net ι E) (o : ι) (v : ι → R) : LineNet E := fun n =>
  { toFun := fun k => T n (Function.update v o k)
    map_add' := fun _ _ => MultilinearMap.map_update_add _ _ _ _ _
    map_smul' := fun _ _ => MultilinearMap.map_update_smul _ _ _ _ _ }

theorem column_apply (T : Net ι E) (o : ι) (v : ι → R) (n : ℕ) (k : R) :
    column T o v n k = T n (Function.update v o k) := rfl

def Rows (o : ι) (T : Net ι E) :=
  ∀ (v : ι → R) (X : Drift), X 2=0 → (∀ j, j ≠ o → act X (v j)=0) →
    Row (column T o v) X

def duo (T : Net ι E) (hi : i ≠ o) (v : ι → R) (b : R) : PairNet E := fun n =>
  LinearMap.mk₂ ℝ
    (fun g k => T n (Function.update (Function.update v i g) o (b^2*k)))
    (by
      intro g h k
      simp only [Function.update_comm hi,MultilinearMap.map_update_add])
    (by
      intro c g k
      simp only [Function.update_comm hi,MultilinearMap.map_update_smul])
    (by intros; simp only [mul_add,MultilinearMap.map_update_add])
    (by intros; simp only [mul_smul_comm,MultilinearMap.map_update_smul])

theorem duo_apply (T : Net ι E) (hi : i ≠ o) (v : ι → R) (b : R) (n : ℕ) (g k : R) :
    duo T hi v b n g k = T n (Function.update (Function.update v i g) o (b^2*k)) := rfl

theorem Rows.pair (h : Rows o T) (hi : i ≠ o) (v : ι → R)
    (hb : ∀ j, j ≠ o → j ≠ i → b*v j=0) (hf : b*v o=v o) :
    Vanish T v := by
  have he : Fades (fun n => duo T hi v (b^2) n (v i) (v o)) := by
    apply Commutator.plane_fade (by decide : (0:Axis) ≠ 1)
    intro g X hx hg l k
    have h₀ : (b^2 • X) 2=0 := by
      rw [Pi.smul_apply,hx 2 (by decide) (by decide),smul_zero]
    have hv : ∀ j, j ≠ o → act (b^2 • X) (Function.update v i g j)=0 := by
      intro j hj
      rw [act_smul]
      by_cases e : j = i
      · rw [e,Function.update_self,hg,mul_zero]
      rw [Function.update_of_ne e]
      exact Commutator.quiet (hb j hj e) X
    have h' := (h _ _ h₀ hv).component k l
    have eq : k*((b^2 • X) l)^2 = (b^2)^2*(k*(X l)^2) := by
      rw [Pi.smul_apply,smul_eq_mul]
      ring
    simpa only [duo_apply,column_apply,eq] using h'
  have e : b^2*v o=v o := by rw [sq,mul_assoc,hf,hf]
  simpa only [duo_apply,sq (b^2),mul_assoc,e,Function.update_eq_self] using he

#print axioms Rows.pair
end ADM.Quantum.ScalarWard.Depth
