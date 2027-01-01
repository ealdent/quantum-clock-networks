import JetWardLimitNeighborhood

/-! # Multilinear family of exactly k+1 normal generators -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 265000
set_option maxHeartbeats 1750000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable (A : Scheme E)

def index : (k : ℕ) → (Fin (k+1) → R) → OpNet E
  | 0, f => normal A (f 0)
  | k+1, f => comm (normal A (f 0)) (index k (Fin.tail f))

theorem index_eq (k : ℕ) (f : Fin (k+1) → R) :
    index A k f = chain A (List.ofFn (Fin.init f)) (f (Fin.last k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [index,ih,List.ofFn_succ,chain_cons]
    rfl

theorem index_at (xs : List R) (z : R) :
    index A xs.length (Fin.snoc (α:=fun _ => R) xs.get z) = chain A xs z := by
  rw [index_eq,Fin.snoc_last,Fin.init_snoc,List.ofFn_get]

theorem index_degree (k : ℕ) (f : Fin (k+1) → R) : Degree A (k+1) (index A k f) := by
  rw [index_eq]
  simpa only [List.length_ofFn] using chain_degree A (List.ofFn (Fin.init f)) (f (Fin.last k))

theorem normal_add (f g : R) : normal A (f+g) = normal A f + normal A g :=
  funext fun n => map_add (A n).H f g

theorem normal_scale (r : ℝ) (f : R) : normal A (r • f) = r • normal A f :=
  funext fun n => map_smul (A n).H r f

theorem index_add (k : ℕ) (f : Fin (k+1) → R) (i : Fin (k+1)) (u v : R) :
    index A k (Function.update f i (u+v)) =
      index A k (Function.update f i u) + index A k (Function.update f i v) := by
  induction k with
  | zero =>
    have h : i = 0 := by omega
    subst i
    simp only [index,Function.update_self,normal_add]
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [index,Fin.tail_update_zero,Function.update_self,normal_add,comm,mul_add,add_mul]
      abel
    | succ i =>
      simp only [index,Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero i).symm,
        ih,comm,add_mul,mul_add]
      abel

theorem index_scale (k : ℕ) (f : Fin (k+1) → R) (i : Fin (k+1)) (r : ℝ) (u : R) :
    index A k (Function.update f i (r • u)) = r • index A k (Function.update f i u) := by
  induction k with
  | zero =>
    have h : i = 0 := by omega
    subst i
    simp only [index,Function.update_self,normal_scale]
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [index,Fin.tail_update_zero,Function.update_self,normal_scale,comm,
        mul_smul_comm,smul_mul_assoc,smul_sub]
    | succ i =>
      simp only [index,Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero i).symm,
        ih,comm,mul_smul_comm,smul_mul_assoc,smul_sub]

def spine (k : ℕ) : Net (Fin (k+1)) E := fun n => {
  toFun := fun f => state A (index A k f) n
  map_update_add' := by
    let eq : DecidableEq (Fin (k+1)) := inferInstance
    intro inst f i u v
    have he : inst = eq := Subsingleton.elim _ _
    subst inst
    rw [index_add]
    rfl
  map_update_smul' := by
    let eq : DecidableEq (Fin (k+1)) := inferInstance
    intro inst f i r u
    have he : inst = eq := Subsingleton.elim _ _
    subst inst
    rw [index_scale]
    rfl
}

theorem spine_apply (k n : ℕ) (f : Fin (k+1) → R) :
    spine A k n f = state A (index A k f) n := rfl

variable {A} {k : ℕ}
theorem cap_spine (hc : WordCap A (k+1)) : Caps (spine A k) :=
  fun f => (index_degree A k f).cap hc

theorem DisjointDepth.localizes (hd : DisjointDepth A (2*k)) :
    Localizes (Fin.last k) (spine A k) := by
  intro u f
  have hmain : DisjointDepth A (2 * (List.ofFn (Fin.init f)).length) := by
    rwa [List.length_ofFn]
  have hl := hmain.neighborhood u (f (Fin.last k))
  have hx : Fin.init (spot (Fin.last k) u*f) = Fin.init f := by
    funext i
    simp [Fin.init,spot,Fin.castSucc_ne_last]
  have hy : Fin.init (mask (collars (Fin.last k)) u*f) =
      (fun g => Pulse.wide.pull u*g) ∘ Fin.init f := by
    funext i
    simp [Fin.init,mask,collars,Fin.castSucc_ne_last]
  have ha : (spot (Fin.last k) u*f) (Fin.last k) = Pulse.mark.pull u * f (Fin.last k) :=
    by simp [spot]
  have hb : (mask (collars (Fin.last k)) u*f) (Fin.last k) =
      Pulse.mark.pull u * f (Fin.last k) := by simp [mask,collars]
  simp only [spine_apply,index_eq,hx,hy,ha,hb,← List.map_ofFn]
  exact hl

#print axioms index_at
#print axioms cap_spine
#print axioms DisjointDepth.localizes
end ADM.Quantum.JetWard.Regulated
