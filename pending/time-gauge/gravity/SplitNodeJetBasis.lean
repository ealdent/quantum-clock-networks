import SplitLimitGrid

/-! Smooth periodic functions selecting one nodal value or directional derivative. -/
noncomputable section
namespace ADM.Split.NodeJet
open SplitLimit TorusSpace Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

private theorem cos_ne_one {x y : Site n} {i : Axis} (h : x i ≠ y i) :
    Real.cos (node n x i - node n y i) ≠ 1 := by
  intro hc
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hc
  have ha : mesh n * ((n+1 : ℕ) : ℝ) = 2 * Real.pi := div_mul_cancel₀ _ (by positivity)
  have ht : (lift n x i : ℝ) - (lift n y i : ℝ) =
      ((n+1 : ℕ) : ℝ) * (k : ℝ) := by
    apply mul_left_cancel₀ (mesh_pos n).ne'
    rw [mul_sub, ← mul_assoc, ha, mul_comm (2 * Real.pi)]
    exact hk.symm
  have hi : lift n x i - lift n y i = ((n+1 : ℕ) : ℤ) * k := by exact_mod_cast ht
  have hd : ((lift n x i - lift n y i : ℤ) : ZMod (n+1)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨k, hi⟩
  rw [Int.cast_sub, sub_eq_zero] at hd
  have hrot : rot n (lift n x) i = rot n (lift n y) i := hd
  rw [rot_lift, rot_lift] at hrot
  exact h hrot

private theorem separate (x y : Site n) (h : x ≠ y) :
    ∃ f : R, sample n f x = 1 ∧ sample n f y = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  let f := translate (-node n y) (cs i) - 1
  have hx : eval (node n x) f ≠ 0 := by
    simp only [f, map_sub, map_one, eval_translate, cs_eval, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr (cos_ne_one hi)
  have hy : eval (node n y) f = 0 := by simp [f, eval_translate]
  refine ⟨(eval (node n x) f)⁻¹ • f, ?_, ?_⟩
  · rw [sample, map_smul, smul_eq_mul, inv_mul_cancel₀ hx]
  · rw [sample, map_smul, hy, smul_zero]

private theorem separate_many (x : Site n) (S : Finset (Site n)) (hx : x ∉ S) :
    ∃ f : R, sample n f x = 1 ∧ ∀ y ∈ S, sample n f y = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp [sample], by simp⟩
  | @insert y S _ ih =>
    simp only [mem_insert, not_or] at hx
    obtain ⟨f, hf, hS⟩ := ih hx.2
    obtain ⟨g, hg, hy⟩ := separate x y hx.1
    unfold sample at *
    refine ⟨f*g, by rw [map_mul, hf, hg, one_mul], ?_⟩
    intro z hz
    rw [map_mul]
    rcases mem_insert.mp hz with rfl | hz
    · rw [hy, mul_zero]
    · rw [hS z hz, zero_mul]

private theorem has_cardinal (x : Site n) :
    ∃ f : R, ∀ s : Site n, sample n f s = if s = x then 1 else 0 := by
  obtain ⟨f, hf, hS⟩ := separate_many x (univ.erase x) (notMem_erase _ _)
  refine ⟨f, fun s => ?_⟩
  split
  · subst s; exact hf
  · exact hS s (mem_erase.mpr ⟨by assumption, mem_univ _⟩)

/-- Cubic interpolation makes every sampled first derivative vanish. -/
def valueBasis (x : Site n) : R :=
  let p := (has_cardinal x).choose
  p*p*(1 + (1-p) + (1-p))

theorem valueBasis_value (x s : Site n) :
    sample n (valueBasis x) s = if s = x then 1 else 0 := by
  have h := (has_cardinal x).choose_spec s
  unfold sample at *
  simp only [valueBasis, map_mul, map_add, map_sub, map_one, h]
  split <;> norm_num

theorem valueBasis_derivative (x : Site n) (i : Axis) (s : Site n) :
    sample n (chart.d i (valueBasis x)) s = 0 := by
  have h := (has_cardinal x).choose_spec s
  unfold sample at *
  simp only [valueBasis, Derivation.leibniz, smul_eq_mul, map_sub, map_add,
    Derivation.map_one_eq_zero, map_mul, map_one, map_zero, h]
  split <;> ring

/-- A single spatial derivative with zero value at every grid point. -/
def basis (x : Site n) (i : Axis) : R :=
  valueBasis x * translate (-node n x) (sn i)

theorem basis_value (x : Site n) (i : Axis) (s : Site n) :
    sample n (basis x i) s = 0 := by
  have h := valueBasis_value x s
  unfold sample at *
  by_cases hs : s = x
  · subst s; simp [basis, eval_translate]
  · simp [basis, h, hs]

theorem basis_derivative (x : Site n) (i j : Axis) (s : Site n) :
    sample n (chart.d j (basis x i)) s = if s = x ∧ j = i then 1 else 0 := by
  have hv := valueBasis_value x s
  have hd := valueBasis_derivative x j s
  unfold sample at *
  simp only [basis, Derivation.leibniz, smul_eq_mul, d_translate, d_sn, map_add,
    map_mul, hv, hd, mul_zero, add_zero, eval_translate]
  by_cases hs : s = x
  · subst s; by_cases hj : j = i <;> simp [hj]
  · simp [hs]

#print axioms valueBasis
#print axioms valueBasis_value
#print axioms valueBasis_derivative
#print axioms basis
#print axioms basis_value
#print axioms basis_derivative

end ADM.Split.NodeJet
