import TorusCanonicalShearGateTests

/-! # A balanced TT excitation preserves the actual kicked Einstein launch -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

open MeasureTheory
open AntiWick.Infinite (component operator diagonal diagonal_integrable analyze law
  vacuum vacuum_unit)
open AntiWick.Infinite.Packet (Labels Localized Controls)
open ADM.Slice.Kick (pulse pulse_norm pulse_inner pulse_unitary pulse_eq_kick pulse_localized
  label_start start)
variable {s c a T ε p h : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width}


theorem box_bound (A B : Detector) (x : ↥neutral)
    {g : Labels → ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1)
    (hu : ∀ z, g z ≤ A.value z + B.value z) :
    (⟪x.val,operator g hg hb x.val⟫_ℂ).re ≤ (⟪x,A.act x⟫_ℂ).re + (⟪x,B.act x⟫_ℂ).re := by
  change _ ≤ (⟪x.val,operator A.value A.measurable A.bounded x.val⟫_ℂ).re +
    (⟪x.val,operator B.value B.measurable B.bounded x.val⟫_ℂ).re
  rw [AntiWick.Infinite.diagonal,AntiWick.Infinite.diagonal,AntiWick.Infinite.diagonal,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re,
    ← integral_add (diagonal_integrable A.value A.measurable A.bounded x.val)
      (diagonal_integrable B.value B.measurable B.bounded x.val)]
  refine integral_mono (diagonal_integrable g hg hb x.val)
    ((diagonal_integrable A.value A.measurable A.bounded x.val).add
      (diagonal_integrable B.value B.measurable B.bounded x.val)) ?_
  intro z
  simp only [← add_mul]
  exact mul_le_mul_of_nonneg_right (hu z) (sq_nonneg _)

theorem S_inner (i : Site) (x y : ↥neutral) : ⟪S i x,S i y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.mul_apply,(S_sa i).star_eq,S_sq,ContinuousLinearMap.one_apply]

theorem shifted_localized (i : Site) (q : Launch u a j p T ε γ) (ha : 0 < a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Localized (Motion.label β ρ γ 0) (fun h => S i (pulse a ρ j h p vacuum)) := by
  classical
  have hv := pulse_localized q ha β ρ
  have hS (x : ↥neutral) : ‖S i x‖ = ‖x‖ := (exchange i).norm_op x
  have ho := fixed_localized ((hS vacuum).trans vacuum_unit)
  refine ⟨fun h hh => (hS _).trans (hv.unit h hh),?_⟩
  intro U hU η hη
  let α := Motion.label β ρ γ 0
  have hα (k : AllMode) (hk : k ≠ .inl j) : α k = 0 := by
    rw [show α = _ from label_start q β ρ]
    exact Pi.single_eq_of_ne hk _
  have hα' (i : Site) (b : Bool) : α (.inr (i,b)) = 0 :=
    hα _ (by intro e;cases e)
  rw [nhds_pi] at hU
  obtain ⟨J,V,hv',hsub⟩ := Filter.mem_pi'.mp hU
  choose d hd hfit using fun k => Metric.mem_nhds_iff.mp (hv' k)
  let K := J.erase (.inl j)
  have hs : ∀ y : Labels, y ∈ box {.inl j} α d → y ∈ box K 0 d → y ∈ U := by
    intro y hy hz
    apply hsub
    intro k hk
    apply hfit k
    by_cases e : k = .inl j
    · exact hy k (Finset.mem_singleton.mpr e)
    · have h := hz k (Finset.mem_erase.mpr ⟨e,hk⟩)
      change dist (y k) (α k) < d k
      rw [hα k e]
      exact h
  filter_upwards [hv.control _ (box_mem {.inl j} α hd) _ (half_pos hη),
    ho.control _ (box_mem K 0 hd) _ (half_pos hη), self_mem_nhdsWithin]
    with h h₁ h₂ hh g hg hb _ _ he
  let A := miss {.inl j} α hα' d h
  let B := miss K 0 (fun _ _ => rfl) d h
  let Vh := pulse a ρ j h p
  have hA : Commute (S i) A.act :=
    (exchange i).commutes i (exchange_leaves i) A
      (miss_ignores _ _ _ _ _ (by simp [left])) (miss_ignores _ _ _ _ _ (by simp [right]))
  have hB := shear_comm a ρ j h B (miss_ignores _ _ _ _ _ (Finset.notMem_erase _ _))
  have hsum (z : Labels) : g z ≤ A.value z + B.value z := by
    have hub := (le_abs_self _).trans (hb z)
    simp only [A,B,miss]
    split
    · rename_i hx
      split
      · rename_i hy
        rw [he z (hs _ hx hy),add_zero]
      · simpa using hub
    · split <;> linarith only [hub]
  refine (box_bound A B _ hg hb hsum).trans ?_
  have h₃ : (⟪S i (Vh vacuum),A.act (S i (Vh vacuum))⟫_ℂ).re ≤ η/2 := by
    rw [← ContinuousLinearMap.mul_apply A.act (S i),hA.eq.symm,ContinuousLinearMap.mul_apply,S_inner]
    exact miss_good hα' h₁
  have h₄ : (⟪S i (Vh vacuum),B.act (S i (Vh vacuum))⟫_ℂ).re ≤ η/2 := by
    have hcomm := (pulse_comm i a ρ j h p).1
    unfold Vh
    rw [← ContinuousLinearMap.mul_apply,hcomm.eq,ContinuousLinearMap.mul_apply,
      ADM.Slice.Kick.invisible ha ρ j hh p hB]
    exact miss_good (fun _ _ => rfl) h₂
  exact (add_le_add h₃ h₄).trans_eq (add_halves η)
#print axioms shifted_localized
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
