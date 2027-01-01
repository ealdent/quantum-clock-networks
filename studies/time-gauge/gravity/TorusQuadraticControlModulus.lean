import TorusQuadraticControlBase

/-! # A common modulus for calibrated probes under the physical dynamics -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Control
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral)
open Pair.Sample (signal)
open Sequence (origin)
open Bernstein (blend instBlend node cost)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n m : ℕ}


private theorem small_on_compact {J : Type} [TopologicalSpace J] [CompactSpace J]
    {p v : J → ℝ} (hp : Continuous p) (hv : Continuous v)
    (hz : ∀ j, p j = 0 → v j = 0) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, |p j| < δ → v j ≤ ε := by
  let S := {j | ε ≤ v j}
  have hs : IsCompact S := (isClosed_le continuous_const hv).isCompact
  by_cases h : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := hs.exists_isMinOn h hp.abs.continuousOn
    have hne : p j ≠ 0 := fun h0 => he.not_ge ((show ε ≤ v j from hj).trans_eq (hz j h0))
    exact ⟨_,abs_pos.mpr hne,fun k hk => le_of_not_gt fun hlt => hk.not_ge (hmin hlt.le)⟩
  exact ⟨1,one_pos,fun j _ => le_of_not_gt fun hlt => h ⟨j,hlt.le⟩⟩

variable (w : Window u a) {ι : Type} [TopologicalSpace ι]
  {F : ι → Reading a → instruments}

/-- Strong continuity survives transport even when the calibration time
and the actual observation time are independent. -/
theorem family_continuous (hp : ∀ i t, Supported A (F i t).val)
    (hb : ∀ i t, ‖(F i t).val‖ ≤ 1)
    (hc : ∀ x : ↥neutral, Continuous (fun z : ι × Reading a => (F z.1 z.2).val x))
    {J : Type} [TopologicalSpace J] {i : J → ι} {t z : J → Reading a} {x : J → ↥neutral}
    (hi : Continuous i) (ht : Continuous t) (hz : Continuous z) (hx : Continuous x) :
    Continuous (fun j => (dynamics w (origin w) (t j) (F (i j) (z j))).val (x j)) := by
  simp only [dynamics_apply w (origin w) _ _ (hp _ _)]
  exact Sequence.continuous_transport s c A (P:=fun y : ι × Reading a => (F y.1 y.2).val)
    (fun y => hb y.1 y.2) hc (hi.prodMk hz) (continuous_subtype_val.comp ht) hx

theorem family_modulus [CompactSpace ι] (hp : ∀ i t, Supported A (F i t).val)
    (hb : ∀ i t, ‖(F i t).val‖ ≤ 1)
    (hc : ∀ x : ↥neutral, Continuous (fun z : ι × Reading a => (F z.1 z.2).val x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∀ x ∈ K, ∀ (t : Reading a) (y : ℝ),
      |y - signal t.val| < δ →
      ‖(dynamics w (origin w) t (F i (decoder w y))).val x -
        (dynamics w (origin w) t (F i t)).val x‖ ≤ ε := by
  letI := Sequence.compact_reading a
  letI := isCompact_iff_compactSpace.mp hK
  let p (j : ι × Reading a × Reading a × ↥K) := j.2.2.1.val - j.2.1.val
  let v (j : ι × Reading a × Reading a × ↥K) :=
    ‖(dynamics w (origin w) j.2.1 (F j.1 j.2.2.1)).val j.2.2.2.val -
      (dynamics w (origin w) j.2.1 (F j.1 j.2.1)).val j.2.2.2.val‖
  have h₁ : Continuous p :=
    (continuous_subtype_val.comp continuous_snd.snd.fst).sub
      (continuous_subtype_val.comp continuous_snd.fst)
  have h₂ : Continuous v :=
    ((family_continuous w hp hb hc continuous_fst continuous_snd.fst continuous_snd.snd.fst
      (continuous_subtype_val.comp continuous_snd.snd.snd)).sub
     (family_continuous w hp hb hc continuous_fst continuous_snd.fst continuous_snd.fst
      (continuous_subtype_val.comp continuous_snd.snd.snd))).norm
  have h₀ : ∀ j, p j = 0 → v j = 0 := by
    intro j hj
    have hj' : j.2.2.1 = j.2.1 := Subtype.ext (sub_eq_zero.mp hj)
    simp only [v,hj',sub_self,norm_zero]
  obtain ⟨d,hd,h⟩ := small_on_compact h₁ h₂ h₀ he
  have hcos := sq_pos_of_pos (Real.cosh_pos a)
  refine ⟨d / Real.cosh a ^ 2,div_pos hd hcos,fun i x hx t y hy => ?_⟩
  exact h (i,t,decoder w y,⟨x,hx⟩)
    ((Pair.Sample.decode_bound t.property y).trans_lt ((lt_div_iff₀' hcos).mp hy))

#print axioms family_continuous
#print axioms family_modulus
end ADM.Quantum.Osgood.Quadratic.Control
