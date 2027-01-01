import SliceBinaryCellGate

/-! # Single cells, unions of cells and a finite-energy witness -/
noncomputable section
namespace ADM.Slice.BinaryCell
open Set MeasureTheory Filter Pair Shift Hardy
open scoped Topology InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {tag : ℝ → ι}

theorem proj_gate (hm : Measurable tag) (i : ι) :
    Gate {r | tag r = i} (Cell.proj tag hm i) :=
  ⟨hm (measurableSet_singleton i),Cell.proj_ae tag hm i⟩

theorem event_gate (hm : Measurable tag) (S : Finset ι) :
    Gate {r | tag r ∈ S} (Cell.event hm S) :=
  ⟨hm S.measurableSet,Cell.event_ae hm S⟩

theorem proj_unsharp (hm : Measurable tag) (i : ι)
    (h₀ : Cell.proj tag hm i ≠ 0) (h₁ : Cell.proj tag hm i ≠ 1) :
    let Q := compress embed (Cell.proj tag hm i)
    Q - Q*Q ≠ 0 :=
  (proj_gate hm i).unsharp h₀ h₁

theorem event_unsharp_iff (hm : Measurable tag) (S : Finset ι) :
    let Q := compress embed (Cell.event hm S)
    Q - Q*Q ≠ 0 ↔
      0 < volume {r | tag r ∈ S} ∧ 0 < volume {r | tag r ∉ S} :=
  (event_gate hm S).unsharp_iff

/-- A unit vector in the strong domain detects the extra variance. -/
theorem Gate.witness {K : Set ℝ} {P : Op H} (g : Gate K P) (h₀ : P ≠ 0) (h₁ : P ≠ 1) :
    ∃ x : ↥(GroupLaw.domain Hardy.flow), ‖x.val‖ = 1 ∧
      ‖compress embed P x.val‖^2 < (⟪x.val,compress embed P x.val⟫_ℂ).re := by
  have hn : leak embed P ≠ 0 := by
    intro he
    have hh := compress_variance embed g.self
    rw [he,intrinsic,sq,sq,g.idem] at hh
    exact g.unsharp h₀ h₁ (by rw [← hh]; simp)
  have hw : ∃ x : ↥(GroupLaw.domain Hardy.flow), leak embed P x.val ≠ 0 := by
    by_contra! h
    apply hn
    apply ContinuousLinearMap.ext
    intro y
    exact closure_minimal (s := (GroupLaw.domain Hardy.flow : Set Space))
      (t := {x : Space | leak embed P x = 0}) (fun x hx => h ⟨x,hx⟩)
      (isClosed_eq (leak embed P).continuous continuous_const) (Hardy.group.domain_dense y)
  obtain ⟨x,hx⟩ := hw
  have hz : ‖x.val‖ ≠ 0 := fun e => hx (by rw [norm_eq_zero.mp e,map_zero])
  let c := (‖x.val‖:ℂ)⁻¹
  let y := c • x
  have hy : ‖y.val‖ = 1 := by
    unfold y c
    rw [Submodule.coe_smul_of_tower,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_norm,inv_mul_cancel₀ hz]
  have ha : leak embed P y.val ≠ 0 := by
    unfold y
    rw [Submodule.coe_smul_of_tower,map_smul]
    exact smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hz)) hx
  have hh : 0 < (⟪y.val,intrinsic embed P y.val⟫_ℂ).re := by
    rw [intrinsic_state embed g.self]
    exact sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hi : ⟪compress embed P y.val,compress embed P y.val⟫_ℂ =
      ⟪y.val,compress embed P (compress embed P y.val)⟫_ℂ :=
    (compress_selfAdjoint embed g.self).isSymmetric y.val _
  rw [intrinsic,sq,sq,g.idem,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    inner_sub_right,Complex.sub_re,← hi] at hh
  refine ⟨y,hy,?_⟩
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact sub_pos.mp hh

#print axioms proj_unsharp
#print axioms event_unsharp_iff
#print axioms Gate.witness
end ADM.Slice.BinaryCell
