import TorusHomogeneousRead
import ADMSylvester

/-! # The positive cone bounds the five marked trace-normalized metric coordinates. -/
noncomputable section
namespace ADM.Quantum.Sharp.Free.Cone
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace TorusModuli
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open scoped Matrix

/-- Only rank-one tests are needed. The skew part cancels in all the conclusions. -/
def Positive (A : Tensor ℝ) : Prop :=
  ∀ v : Vec ℝ, 0 ≤ ∑ i, ∑ k, (v i * v k) * A i k

def direction (i : Fin 5) : Tensor ℝ := matrix (Pi.single i 1)

/-- Largest absolute eigenvalue of the chosen shear matrix. -/
def radius (i : Fin 5) : ℝ := if i = 1 then Real.sqrt 6 / 3 else Real.sqrt 2 / 2

theorem radius_pos (i : Fin 5) : 0 < radius i := by
  unfold radius
  split <;> positivity

variable {A : Tensor ℝ}

theorem Positive.entry (h : Positive A) (i : I) : 0 ≤ A i i := by
  simpa [Pi.single_apply] using h (Pi.single i 1)

theorem Positive.trace (h : Positive A) : 0 ≤ diag A :=
  Finset.sum_nonneg fun i _ => h.entry i

private theorem Positive.cross (h : Positive A) (i k : I) :
    |A i k + A k i| ≤ A i i + A k k := by
  have h₁ := h (Pi.single i 1 + Pi.single k 1)
  have h₂ := h (Pi.single i 1 - Pi.single k 1)
  simp only [Pi.add_apply,Pi.sub_apply,add_mul,mul_add,sub_mul,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib] at h₁ h₂
  simp [Pi.single_apply] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Positive.bound (h : Positive A) (i : Fin 5) :
    |pair (direction i) A| ≤ radius i * diag A := by
  have h₀ := h.entry 0
  have h₁ := h.entry 1
  have h₂ := h.entry 2
  have h01 := abs_le.mp (h.cross 0 1)
  have h02 := abs_le.mp (h.cross 0 2)
  have h12 := abs_le.mp (h.cross 1 2)
  have a := Real.sqrt_nonneg 2
  have b := Real.sqrt_nonneg 6
  have b' : 0 ≤ Real.sqrt 6 / 6 := by positivity
  have a' : 0 ≤ Real.sqrt 2 / 2 := by positivity
  fin_cases i <;> simp [pair,direction,matrix,Fin.sum_univ_three,
    radius,diag] <;> apply abs_le.mpr
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left h01.1 a',
      mul_le_mul_of_nonneg_left h01.2 a']
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left h02.1 a',
      mul_le_mul_of_nonneg_left h02.2 a']
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left h12.1 a',
      mul_le_mul_of_nonneg_left h12.2 a']

/-- Entrywise torus average in the fixed marking. -/
def averaged (q : Tensor R) : Tensor ℝ := fun i k => avg (q i k)

theorem positive_metric (z : ADM.Quantum.Q) : Positive (averaged (g z).q) := by
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have aux : 0 < avg (∑ i, ∑ k, (v i * v k) • (g z).q i k) := by
    apply avg_pos
    intro x
    have hn := (positive_definite z x).2 v hv
    simp only [Matrix.mulVec,dotProduct,star_trivial,atPoint,Matrix.of_apply,
      Finset.mul_sum] at hn
    simp only [map_sum,map_smul,smul_eq_mul]
    convert hn using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  simpa only [map_sum,map_smul,smul_eq_mul,averaged] using aux.le

open TorusAtlas TorusAtlas.Homogeneous

theorem avg_direction (q : Tensor R) (i : Fin 5) :
    avg (pair (basis i) q) = pair (direction i) (averaged q) := by
  simp only [pair,direction,basis,TorusModuli.uniform,averaged,smul_mul_assoc,one_mul,map_sum,map_smul,
    smul_eq_mul]

theorem avg_trace (q : Tensor R) :
    scaleSquared q = diag (averaged q) / 3 := by
  simp only [scaleSquared,pair_delta,diag,map_sum,averaged]

theorem scale_positive (z : ADM.Quantum.Q) : 0 < scaleSquared (g z).q := by
  rw [avg_trace]
  apply div_pos _ (by norm_num)
  have e : 0 < averaged (g z).q 0 0 := avg_pos _ (admissible z).2.1
  exact e.trans_le (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun i => averaged (g z).q i i) (fun k _ => (positive_metric z).entry k)
    (Finset.mem_univ 0))

theorem metric_bound (z : ADM.Quantum.Q) (i : Fin 5) :
    |reading i (g z).q| ≤ 3 * radius i := by
  have hp := positive_metric z
  rw [reading,avg_direction,avg_trace,abs_div,
    abs_of_nonneg (div_nonneg hp.trace (by norm_num))]
  have h := scale_positive z
  rw [avg_trace] at h
  rw [div_le_iff₀ h]
  exact (hp.bound i).trans_eq (by ring)

theorem atlas_bound {s c : ℝ} {u : Atlas s c} {d : TorusAtlas.State} (hd : Ball s u.t d)
    (i : Fin 5) : |d.2.1.1 i| ≤ 3 * radius i := by
  rw [← reading_exact hd i]
  exact metric_bound (u.z d) i

#print axioms Positive.bound
#print axioms metric_bound
#print axioms atlas_bound

end ADM.Quantum.Sharp.Free.Cone
