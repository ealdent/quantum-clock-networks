import ScalarWardCost
import JetWardLimitOrdered

/-!
# Arbitrary scalar word length, using only the balanced disjoint test

The balanced test interchanges the first letter on each leg of a Gram
matrix entry. The vector fields in this argument need only one direction.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] [Fintype ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

def fixed (q : R) (f : ι → R) : Prop := ∀ i, q*f i=f i

def Tracks (q : R) (T : Net ι E) : Prop :=
  ∀ h f g, fixed q f → fixed q g →
    Tendsto (fun n => ⟪response (fun _ => 0) h (T n) f,T n g⟫_ℝ +
      ⟪T n f,response (fun _ => 0) h (T n) g⟫_ℝ) atTop (𝓝 0)

def Center (o : ι) (T : Net ι E) : Prop :=
  ∀ f g, Apart (f o) (g o) →
    Tendsto (fun n => ⟪T n f,T n g⟫_ℝ -
      ⟪T n (Function.update f o (g o)),T n (Function.update g o (f o))⟫_ℝ) atTop (𝓝 0)

theorem Tracks.diagonal (hs : Tracks q T) (h : R) {f : ι → R} (hf : fixed q f) :
    Tendsto (fun n => ⟪response (fun _ => 0) h (T n) f,T n f⟫_ℝ) atTop (𝓝 0) := by
  have he := (hs h f f hf hf).div_const 2
  rw [zero_div] at he
  apply he.congr'
  filter_upwards with n
  rw [real_inner_comm (T n f)]
  ring

def blank (o : ι) (a f : R) := Function.update (fun _ : ι => a) o (a*f)

def leaf (T : Net ι E) (o : ι) (a : R) : LineNet E := fun n => {
  toFun f := T n (blank o a f)
  map_add' := by intros; rw [blank,mul_add,MultilinearMap.map_update_add]; rfl
  map_smul' := by intros; rw [blank,mul_smul_comm,MultilinearMap.map_update_smul]; rfl
}

theorem fixed_deriv {p : R} (hp : a*p=p) : p*d a=0 := by
  have h := congrArg d hp
  rw [d_mul,fix_d hp,mul_comm (d a)] at h
  apply eval_ext
  intro w
  have he := congrArg (eval w) h
  rw [map_add] at he
  rw [map_zero]
  linarith

theorem leaf_row (hs : Tracks q T) (o : ι) (ha : q*a=a) (p : R) (hp : a*p=p) (u : R) :
    Tendsto (fun n => ⟪leaf T o a n (p*d u),leaf T o a n u⟫_ℝ) atTop (𝓝 0) := by
  have hf : fixed q (blank o a u) := by
    intro j
    by_cases e : j=o
    · rw [e,blank,Function.update_self,← mul_assoc,ha]
    rw [blank,Function.update_of_ne e,ha]
  have he (n : ℕ) :
      response (fun _ => 0) p (T n) (blank o a u) = leaf T o a n (p*d u) := by
    simp only [response,zero_smul,add_zero]
    rw [Finset.sum_eq_single o]
    · change _ = T n (blank o a (p*d u))
      rw [blank,Function.update_self,Function.update_idem,blank,d_mul,mul_add,
        ← mul_assoc p (d a),fixed_deriv hp,zero_mul,zero_add,mul_left_comm p a]
    · intro j _ hj
      apply MultilinearMap.map_coord_zero (T n) j
      rw [Function.update_self,blank,Function.update_of_ne hj,fixed_deriv hp]
    · simp
  have hh := hs.diagonal p hf
  simp_rw [he] at hh
  exact hh

theorem leaf_square (hs : Tracks q T) (o : ι) (ha : q*a=a) {k : R} (hk : a*k=k)
    (u : R) : Fades (fun n => leaf T o a n (k*(d u)^2)) := by
  let v := k*(d u)^2
  have he : k * d u * d u = v := by unfold v; ring
  have hf : k * d u * d v = k * d v * d u := by ring
  have hw (p : R) := leaf_row hs o ha (k*p) (by rw [← mul_assoc,hk])
  have hu := ((((hw (d u) (u+v)).sub (hw (d u) u)).sub (hw (d u) v))).sub (hw (d v) u)
  simp only [sub_zero] at hu
  apply Fades.of_sq
  apply hu.congr'
  filter_upwards with n
  rw [map_add,mul_add,map_add,map_add,inner_add_left,inner_add_right,inner_add_right,he,hf]
  change _ = ⟪leaf T o a n v, leaf T o a n v⟫_ℝ
  ring

theorem leaf_vanish (hs : Tracks q T) (o : ι) (ha : q*a=a) {k : R} (hk : a*k=k) :
    Fades (fun n => T n (Function.update (fun _ : ι => a) o k)) := by
  have h := (leaf_square hs o ha hk s).add (leaf_square hs o ha hk c)
  have he : k*c^2 + k*(-s)^2 = k := by
    simpa only [one_mul,one_pow,mul_one] using square_sum 1 k 0
  simp only [ds,dc,← map_add,he] at h
  change Fades (fun n => T n (Function.update (fun _ : ι => a) o (a*k))) at h
  rwa [hk] at h

#print axioms leaf_row
#print axioms leaf_vanish
end ADM.Quantum.ScalarWard.Depth
