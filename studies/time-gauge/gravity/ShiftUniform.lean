import ShiftSeries

/-! # Uniform bounds from separate infinitesimal commutators without continuity of the generators -/
noncomputable section
namespace ADM.Quantum.ShiftBound
open TorusSpace Wheeler HJ Filter Half Weight
open Shear (Frequencies gain)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

def pulse (i : ℕ) : B :=
  BoundedContinuousFunction.mkOfBound ⟨fun j => if j = i then 1 else 0,
    continuous_of_discreteTopology⟩ 1 (by
      intro m n
      simp only [ContinuousMap.coe_mk,Real.dist_eq]
      split_ifs <;> norm_num)

theorem pulse_val (i j : ℕ) : pulse i j = if j = i then 1 else 0 := rfl

theorem pulse_norm (i : ℕ) : ‖pulse i‖ ≤ 1 := by
  rw [BoundedContinuousFunction.norm_le (by norm_num)]
  intro j
  rw [pulse_val]
  split_ifs <;> simp

def strength (j n : ℕ) : ℝ := (n:ℝ)^(2*(j+1)+1)

theorem pulse_eval (K : Frequencies) (c : ℕ → ℝ) (j : ℕ) (x : Point) :
    eval x (directions K c (pulse j)) =
      -(strength j (K.seq j))⁻¹ * Real.cos ((K.seq j:ℝ)*(x 0 + c j)) := by
  change ∑' i, term K c (pulse j) i (x 0) = _
  rw [tsum_eq_single j]
  · simp [term,pulse_val,Shear.wave,strength]
  · intro i hi
    rw [term,pulse_val,if_neg hi,zero_mul]

def Uniform (T : ℕ → R →ₗ[ℝ] ℝ) : Prop := ∀ n, ∃ C : ℝ, ∀ h : R, ∀ M : ℝ, 0 ≤ M →
  (∀ x, |eval x h| ≤ M) → (∀ x, |eval x (chart.d 0 h)| ≤ M) → |T n h| ≤ C * M

variable {T : ℕ → R →ₗ[ℝ] ℝ}

theorem clm (ht : Uniform T) (K : Frequencies) (c : ℕ → ℝ) (j : ℕ) :
    ∃ L : B →L[ℝ] ℝ, ∀ b, L b = strength j (K.seq j) * T (K.seq j) (directions K c b) := by
  obtain ⟨C,hC⟩ := ht (K.seq j)
  let A := strength j (K.seq j) • ((T (K.seq j)).comp (directions K c))
  have h (b : B) : ‖A b‖ ≤ (|strength j (K.seq j)| * (C*2)) * ‖b‖ := by
    rw [Real.norm_eq_abs]
    change |strength j (K.seq j) * T (K.seq j) (directions K c b)| ≤ _
    rw [abs_mul,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ (2 * ‖b‖) (by positivity)
      (directions_bound K c b) (directions_d_bound K c b)) (abs_nonneg _)
  exact ⟨A.mkContinuous _ h,fun _ => rfl⟩

def Along (K : Frequencies) (T : ℕ → R →ₗ[ℝ] ℝ) : Prop := ∀ h : R,
  ∃ C : ℝ, ∀ j, |strength j (K.seq j) * T (K.seq j) h| ≤ C

private theorem ubp (L : ℕ → B →L[ℝ] ℝ)
    (h : ∀ b : B, ∃ C, ∀ j, ‖L j b‖ ≤ C) :
    ∃ C, ∀ j, ‖L j (pulse j)‖ ≤ C := by
  obtain ⟨C,hC⟩ := banach_steinhaus h
  exact ⟨C,fun j => ((L j).le_opNorm (pulse j)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (pulse_norm j)).trans (hC j))⟩

theorem bounded {K : Frequencies} (ht : Uniform T) (hh : Along K T)
    (c : ℕ → ℝ) (u : ℕ → R)
    (hu : ∀ j x, eval x (u (K.seq j)) = -Real.cos ((K.seq j:ℝ)*(x 0+c j))) :
    ∃ C : ℝ, ∀ j, |T (K.seq j) (u (K.seq j))| ≤ C := by
  choose L hL using clm ht K c
  have hp (b : B) : ∃ C, ∀ j, ‖L j b‖ ≤ C := by
    simp only [hL,Real.norm_eq_abs]
    exact hh _
  obtain ⟨C,hC⟩ := ubp L hp
  refine ⟨C,fun j => ?_⟩
  have e : strength j (K.seq j) • directions K c (pulse j) = u (K.seq j) := by
    apply eval_ext
    intro x
    rw [map_smul,smul_eq_mul,pulse_eval,hu]
    have he : strength j (K.seq j) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (K.pos j).ne')
    field_simp
  rw [← e,map_smul,smul_eq_mul,← hL,← Real.norm_eq_abs]
  exact hC j

#print axioms pulse_norm
#print axioms pulse_eval
#print axioms clm
#print axioms bounded
end ADM.Quantum.ShiftBound
