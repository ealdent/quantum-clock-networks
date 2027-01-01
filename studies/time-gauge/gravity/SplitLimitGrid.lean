import SplitLimitBase

/-! Sampling and exact periodic reindexing. -/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

def rot (n : ℕ) (k : Offset) : Site n := fun i => (k i : ZMod (n+1))

def lift (n : ℕ) (s : Site n) : Offset := fun i => ((s i).val : ℤ)

def node (n : ℕ) (s : Site n) : Point := offset n (lift n s)

def sample (n : ℕ) (f : R) : Site n → ℝ := fun s => eval (node n s) f

def restrict {κ : Type} (n : ℕ) (x : κ × Bool → R) : Config n κ :=
  fun a => sample n (x a.2) a.1

def mean (n : ℕ) : (Site n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (count n)⁻¹ * ∑ s, f s
  map_add' f g := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

theorem mean_eq (n : ℕ) (f : Site n → ℝ) :
    mean n f = (count n)⁻¹ * ∑ s, f s := rfl

theorem rot_lift (n : ℕ) (s : Site n) : rot n (lift n s) = s := by
  funext i
  simp [rot, lift]

theorem rot_add (n : ℕ) (a b : Offset) : rot n (a+b) = rot n a + rot n b := by
  funext i
  simp [rot]

theorem rot_neg (n : ℕ) (k : Offset) : rot n (-k) = -rot n k := by
  funext i
  simp [rot]

theorem offset_add (n : ℕ) (a b : Offset) :
    offset n (a+b) = offset n a + offset n b := by
  funext i
  simp [offset, mul_add]

private theorem mesh_period {n : ℕ} {a b : ℤ}
    (h : (a : ZMod (n+1)) = b) :
    ∃ z : ℤ, mesh n * (a : ℝ) = mesh n * (b : ℝ) + (z : ℝ) * (2 * Real.pi) := by
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) (n+1)).mp
    (by rw [Int.cast_sub, h, sub_self])
  have e : (a : ℝ) - (b : ℝ) = ((n+1 : ℕ) : ℝ) * (z : ℝ) := by exact_mod_cast hz
  refine ⟨z, ?_⟩
  rw [← sub_eq_iff_eq_add', ← mul_sub, e]
  unfold mesh
  have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem eval_rot {n : ℕ} {a b : Offset} (h : rot n a = rot n b)
    (x : Point) (f : R) : eval (x + offset n a) f = eval (x + offset n b) f := by
  choose z hz using fun i => mesh_period (n := n) (a := a i) (b := b i) (congrFun h i)
  have e : x + offset n a = x + offset n b + z 0 • ((2 * Real.pi) • axis 0) +
      z 1 • ((2 * Real.pi) • axis 1) + z 2 • ((2 * Real.pi) • axis 2) := by
    funext i
    fin_cases i <;> simp [offset, axis, zsmul_eq_mul, hz, add_assoc] <;> exact mul_comm _ _
  rw [e]
  exact ((periodic f 2).zsmul (z 2) _).trans
    (((periodic f 1).zsmul (z 1) _).trans ((periodic f 0).zsmul (z 0) _))

theorem eval_shift (n : ℕ) (x : Point) (s : Site n) (k : Offset) (f : R) :
    eval (x + node n s + offset n k) f = eval (x + node n (s + rot n k)) f := by
  unfold node
  rw [add_assoc, ← offset_add]
  exact eval_rot (by rw [rot_add, rot_lift, rot_lift]) x f

theorem sample_translate (n : ℕ) (k : Offset) (f : R) (s : Site n) :
    sample n (translate (offset n k) f) s = sample n f (s + rot n k) := by
  simpa only [sample, eval_translate, zero_add] using eval_shift n 0 s k f

def arm (i : Axis) (r : Radius) (n : ℕ) : Offset :=
  fun j => if i = j then (r.steps n : ℤ) else 0

theorem offset_arm (i : Axis) (r : Radius) (n : ℕ) :
    offset n (arm i r n) = r.h n • axis i := by
  funext j
  by_cases h : i = j <;> simp [offset, arm, axis, h, Radius.h]

theorem remainder (n : ℕ) (x : Point) : ∃ k, ‖x - offset n k‖ ≤ mesh n := by
  choose k hk using fun i => (existsUnique_sub_zsmul_mem_Ico (mesh_pos n) (x i) 0).exists
  refine ⟨k, (pi_norm_le_iff_of_nonneg (mesh_pos n).le).mpr fun i => ?_⟩
  have h : x i - mesh n * (k i : ℝ) ∈ Ico (0 : ℝ) (mesh n) := by
    simpa only [zsmul_eq_mul, mul_comm, zero_add] using hk i
  change ‖x i - mesh n * (k i : ℝ)‖ ≤ mesh n
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2.le

#print axioms mean_eq
#print axioms rot_lift
#print axioms rot_add
#print axioms rot_neg
#print axioms offset_add
#print axioms eval_rot
#print axioms eval_shift
#print axioms sample_translate
#print axioms offset_arm
#print axioms remainder

end ADM.SplitLimit
