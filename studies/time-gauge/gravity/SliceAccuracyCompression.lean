import SliceAccuracyControl
import SliceAccuracyRestrict
import SliceAccuracyVarianceBase

/-! # Uniform control of finite families and restriction of tested coefficients -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι : Type} [Fintype ι] {R : Set (Row ι)} {k : ℕ}

/-- Finitely many controlled rows have one bound chosen before the device
and tolerance. The empty collection also admits a positive bound. -/
theorem uniform {α : Type*} (K : Finset α) (f : α → Row ι)
    (hf : ∀ i ∈ K, f i ∈ Controlled R k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Device ι) (t : ℝ), 0 < t → t ≤ 1 →
      Fits R D (cost k t) → ∀ i ∈ K, ‖action D.effect (f i)‖ ≤ C*t := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ _ _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨A,hA,ha⟩ := control_iff.mp (hf i (Finset.mem_insert_self i s))
    obtain ⟨B,hB,hb⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    refine ⟨A+B,add_pos hA hB,?_⟩
    intro D t ht hu hd j hj
    rw [add_mul]
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact (ha D t ht hu hd).trans (le_add_of_nonneg_right (mul_nonneg hB.le ht.le))
    · exact (hb D t ht hu hd j hjs).trans (le_add_of_nonneg_left (mul_nonneg hA.le ht.le))

private theorem reverse_norm (D : Device ι) (i j : ι) :
    ‖D.effect j * D.effect i‖ = ‖D.effect i * D.effect j‖ := by
  rw [← norm_star (D.effect i * D.effect j), star_mul, (D.self j).star_eq, (D.self i).star_eq]

/-- Adjoint symmetry gives the same estimate in the opposite order. -/
theorem flip {i j : ι} (h : pick i j ∈ Controlled R k) : pick j i ∈ Controlled R k := by
  obtain ⟨C,hC,hc⟩ := control_iff.mp h
  refine ⟨C,hC,?_⟩
  intro D t ht hu hd
  rw [action_pick, reverse_norm, ← action_pick]
  exact hc D t ht hu hd

/-- A controlled row restricts to any block whose outgoing products are
controlled. There is no loss in the exponent, regardless of fiber dimension. -/
theorem compression {T S : Finset ι} {u v w : ι → ℝ} {R : Set (Row ι)} {k : ℕ}
    (hTS : T ⊆ S) (ho : ∀ i ∈ T, ∀ j ∉ T, pick i j ∈ Controlled R k)
    (he : coeff S u v w ∈ Controlled R k) : coeff T u v w ∈ Controlled R k := by
  classical
  let K := T ×ˢ (Finset.univ \ T)
  have hp : ∀ p ∈ K, pick p.1 p.2 ∈ Controlled R k := by
    intro p hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    exact ho _ hi _ (Finset.mem_sdiff.mp hj).2
  obtain ⟨A,hA,ha⟩ := control_iff.mp he
  obtain ⟨B,hB,hb⟩ := uniform K (fun p => pick p.1 p.2) hp
  obtain ⟨C,hC,hc⟩ := restrict_bound S T u v w hTS
  refine ⟨C*(A+B),mul_pos hC (add_pos hA hB),?_⟩
  intro D t ht hu hd
  have h₁ : ‖err S D.effect u v w‖ ≤ A*t := by
    rw [← action_err D.total]
    exact ha D t ht hu hd
  have h₂ (i : ι) (hi : i ∈ T) (j : ι) (hj : j ∉ T) :
      ‖D.effect i * D.effect j‖ ≤ B*t := by
    rw [← action_pick]
    exact hb D t ht hu hd (i,j) (Finset.mem_product.mpr
      ⟨hi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  have h₃ (i : ι) (hi : i ∈ T) (j : ι) (hj : j ∉ T) :
      ‖D.effect j * D.effect i‖ ≤ B*t := by
    rw [reverse_norm]
    exact h₂ i hi j hj
  rw [action_err D.total, mul_assoc, add_mul]
  exact (hc D.effect (effect_norm D.self D.pos D.total) D.total (B*t)
    (mul_pos hB ht).le h₂ h₃).trans
      (mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) hC.le)

#print axioms uniform
#print axioms flip
#print axioms compression
end ADM.Slice.Accuracy
