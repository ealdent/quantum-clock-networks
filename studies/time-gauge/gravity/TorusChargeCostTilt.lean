import TorusChargeCostBase

/-! # Dual tilts recover the exact charge defect -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


theorem HasFirst.square (ha : HasFirst α) : SquareSummable α := by
  let w : AllMode → ℝ := fun i => Sum.elim (fun g => ‖α (.inl g)‖^2) (fun _ => 0) i
  have hw : Summable w := by
    refine (hasSum_sum_of_ne_finset_zero (f:=w) (s := Finset.univ.image
      (fun g : Fin 5 => (.inl g : AllMode))) ?_).summable
    rintro (g|⟨i,d⟩) hi
    · exact (hi (by simp)).elim
    rfl
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hw.add ha)
  rintro (g|⟨i,d⟩)
  · simp [w]
  simpa [w,wave] using
    (mul_le_mul_of_nonneg_left (TensorForm.freq_ge_one (TensorForm.forward_ne i.1.property))
      (sq_nonneg ‖α (.inr (i,d))‖))

theorem HasFirst.component_sum (ha : HasFirst α) (j : I) :
    HasSum (fun i => ‖α i‖^2 * component j i) (flow α j) := by
  unfold flow
  apply Summable.hasSum
  refine Summable.of_norm_bounded ha fun i => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (component_le _ _) (sq_nonneg _)

theorem HasFirst.tilt_sum (ha : HasFirst α) (d : I → ℝ) :
    HasSum (fun i => ‖α i‖^2 * tilt d i) (first α + proj d (flow α)) := by
  unfold HasFirst at ha
  refine (ha.hasSum.add (hasSum_sum (s:=Finset.univ)
    (f:=fun j i => d j * (‖α i‖^2 * component j i)) (a:=fun j => d j * flow α j)
    (fun j _ => (HasFirst.component_sum ha j).mul_left (d j)))).congr_fun ?_
  intro i
  rw [tilt,mul_add,proj,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem HasFirst.paired_sum (ha : HasFirst α) (j : I) :
    HasSum (paired α j) (flow α j) := by
  have ht : Tendsto (Active.modes) atTop atTop :=
    tendsto_atTop.2 (fun R => Active.covers R)
  have hs := ha.component_sum j
  change Tendsto (fun R => ∑ i ∈ R, ‖α i‖^2 * component j i) atTop (𝓝 (flow α j)) at hs
  change Tendsto (fun S => ∑ i ∈ S, paired α j i) atTop (𝓝 (flow α j))
  refine (hs.comp ht).congr fun S => ?_
  simp [← drift_eq,Active.modes,drift]

theorem HasFirst.balanced_iff (ha : HasFirst α) : Balanced α ↔ flow α = 0 := by
  constructor
  · intro h
    exact funext fun j => (ha.paired_sum j).unique (h j)
  intro h j
  simpa only [h,Pi.zero_apply] using ha.paired_sum j

theorem HasFirst.no_surcharge (ha : HasFirst α) :
    minimum α = first α ↔ Balanced α := by
  simp [ha.balanced_iff, minimum, size_eq_zero]

theorem tilt_max {d : I → ℝ} (hd : size d ≤ 1) (α : Labels) :
    first α + proj d (flow α) ≤ minimum α :=
  add_le_add_left ((le_abs_self _).trans (proj_bound hd _)) _

/-- A compensating particle in mode i pays exactly zero for this tilt. -/
theorem tilt_zero (i : AllMode) : ∃ d : I → ℝ, size d ≤ 1 ∧ tilt d i = 0 := by
  let v := fun j => component j i
  refine ⟨-direction v, ?_, ?_⟩
  · simpa [size] using direction_le v
  have h : proj (-direction v) v = -proj (direction v) v := by simp [proj]
  change freq i + proj (-direction v) v = 0
  rw [h, direction_eq, size_component]
  ring

#print axioms HasFirst.tilt_sum
#print axioms HasFirst.no_surcharge
#print axioms tilt_zero

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
