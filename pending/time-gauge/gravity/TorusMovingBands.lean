import TorusMovingWindow
import TorusMovingSlope
import TorusMovingActive
import TorusMovingSpeed

/-! # Uniform control of the detector derivative on the active bands -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas Gauge Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window domain Slots mem_compactSet)
open Osgood
open LatticeAtlas (envelope envelope_pos)
open Real (exp sqrt)
variable {s c a T ε D C K V B t : ℝ} {u : Atlas s c}
  {d z : Input} {γ : ℝ → Input}

theorem wave_cost {E b w R : ℝ} (hE : 0 ≤ E) (hb : 1 ≤ b) (hC : 1 ≤ C)
    (hw : w^2 ≤ K * b^2 * E) (hr : R ≤ C * (E + b^4 * w^2)) :
    R ≤ C*(1+K)*b^6*E := by
  have h₆ : 1 ≤ b^6 := one_le_pow₀ hb
  have h₁ := mul_le_mul_of_nonneg_right h₆ hE
  rw [one_mul] at h₁
  exact hr.trans ((mul_le_mul_of_nonneg_left
    (add_le_add h₁ (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ b^4)))
    (zero_le_one.trans hC)).trans_eq (by ring))

theorem shear_cost {E R : ℝ} (hE : 0 ≤ E) (hC : 1 ≤ C)
    (h : 1 ≤ K * E) (hr : R ≤ C * sqrt E) : R ≤ C*(1+K)*E := by
  have hu : sqrt E ≤ (1+K)*E := by
    nlinarith only [h,Real.sq_sqrt hE,sq_nonneg (sqrt E - 1)]
  exact hr.trans ((mul_le_mul_of_nonneg_left hu (zero_le_one.trans hC)).trans_eq (by ring))

theorem Segment.bands (q : Segment u a T ε γ) (h : LocalBounds u a K C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (t : ℝ) (d : Input), |t| ≤ T → d.1=s+t → d ∈ domain s a →
      let L := energyJet (detector u T ε γ) (weaken d)
      let E := energy u d (γ t)
      Control u d (γ t) B ∧
      (∀ j : Fin 5, magBand L (.inl j) ≤ B * sqrt E) ∧
      (∀ j, a/16 ≤ jointGap d (γ t) (.inl j) → magBand L (.inl j) ≤ B * E) ∧
      ∀ i : Site, a/16 ≤ jointGap d (γ t) (.inr i) →
        envelope (idx i 0) * magBand L (.inr i) ≤ B * TensorForm.K (idx i 0)^6 * E := by
  obtain ⟨A,hA,ha⟩ := q.slope h.window h.one h.upper
  obtain ⟨P,_,hp⟩ := active_weight h.window h.one h.control
  obtain ⟨J,_,hj⟩ := active_shear h.window h.one h.control
  let B := max (max K A) (max (A*(1+J)) (A*(1+P)))
  have h₁ : K ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : A ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : A*(1+J) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : A*(1+P) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,h.one.trans h₁,?_⟩
  intro t d ht hs hd L E
  have hr := hs.trans (q.scale_at ht).symm
  have hz := q.in_domain ht
  have hc := h.control _ hd _ hz hr
  obtain ⟨hs₁,hs₂⟩ := ha t d ht hs hd
  refine ⟨hc.enlarge h₁,fun j => (hs₁ j).trans (mul_le_mul_of_nonneg_right h₂
    (Real.sqrt_nonneg _)),?_,?_⟩
  · intro j he
    exact (shear_cost hc.pos hA (hj d hd _ hz hr j he) (hs₁ j)).trans
      (mul_le_mul_of_nonneg_right h₃ hc.pos)
  intro i he
  exact (wave_cost hc.pos (TensorForm.K_ge_one _) hA (hp d hd _ hz hr i he) (hs₂ i)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ (by positivity)) hc.pos)

#print axioms wave_cost
#print axioms shear_cost
#print axioms Segment.bands

end ADM.Quantum.Motion.Moving
