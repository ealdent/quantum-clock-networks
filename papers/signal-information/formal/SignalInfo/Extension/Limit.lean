import SignalInfo.Extension.Convergence
import SignalInfo.Extension.PureLift

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {p : Fin n → ℝ}

theorem tailUpper (hp : ∀ i, 0 < p i) (r : Fin n → ℝ) (h : ∀ i, 0 ≤ r i) :
    let b := ∑ i, p i * r i
    (∑ i, p i * (r i * Real.log (r i))) - b * Real.log b ≤
      ∑ i, p i * r i * (-Real.log (p i)) := by
  intro b
  have e : b * Real.log b = ∑ i, p i * r i * Real.log b := Finset.sum_mul _ _ _
  rw [e,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases (h i).eq_or_lt with z|z
  · simp [← z]
  have u : p i * r i ≤ b := single_le_sum (f := fun j => p j * r j)
    (fun j _ => mul_nonneg (hp j).le (h j)) (mem_univ i)
  have w := Real.log_le_log (mul_pos (hp i) z) u
  rw [Real.log_mul (hp i).ne' z.ne'] at w
  rw [← mul_assoc,← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos (hp i) z).le

theorem gapZero (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → Density) :
    Tendsto (fun m => (flagged R m).chi hp - ∑ i, p i * cutD R hp m i) atTop (𝓝 0) := by
  have t : Tendsto (fun m => ∑ i, p i * (R i).tail m * (-Real.log (p i))) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (univ : Finset (Fin n)) fun i _ =>
      ((tendsto_const_nhds (x := p i)).mul (R i).tail_zero).mul
        (tendsto_const_nhds (x := -Real.log (p i)))
  apply squeeze_zero (fun m => sub_nonneg.mpr (cutBound hp sp R m)) _ t
  intro m
  rw [flagGap hp sp]
  exact tailUpper hp _ (fun i => (R i).tail_nonneg m)

variable [NeZero n]

theorem flaggedLimit (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → Density) :
    Tendsto (fun m => (flagged R m).chi hp) atTop (𝓝 (holevo R hp)) := by
  simpa only [sub_add_cancel,zero_add] using (gapZero hp sp R).add (tendstoHolevo hp sp R)

theorem informationEq (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → Density) :
    information R hp = ↑(holevo R hp) :=
  (EReal.tendsto_coe.mpr (flaggedLimit hp sp R)).limsup_eq

end SignalRead.Extension
