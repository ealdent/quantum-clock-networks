import TorusSharpVelocityBase

/-! # Moving-detector extension of packet propagation on a compact time interval -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff
open TorusAtlas (Atlas Coord weaken shearUnit)
open TorusAtlas.Clip (Window Labels)
open Osgood (Detector TimeContinuous UniformZero Propagates clockK unitFrame packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open AntiWick.Infinite (neutral)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000

variable {a c s T ε t : ℝ} {u : Atlas s c} {γ : ℝ → Input}

open AntiWick.Infinite (physical_distance)

private theorem reading_transfer {A B : Detector} {r : ℝ}
    (hb : ∀ z, |A.value z - B.value z| < r)
    (m : ℝ) (x : ↥neutral) (hx : ‖x‖ = 1) (z : Labels) :
    ‖(A.dilate m).act x - (A.value z : ℂ) • x‖ ≤
      ‖(B.dilate m).act x - (B.value z : ℂ) • x‖ + 2*r := by
  have hop : ‖(A.dilate m).act - (B.dilate m).act‖ ≤ r :=
    physical_distance (A.dilate m).value (A.dilate m).measurable
      (A.dilate m).bounded (A.dilate m).invariant (B.dilate m).value
      (B.dilate m).measurable (B.dilate m).bounded (B.dilate m).invariant
      (fun y => (hb (m • y)).le)
  have hact := ((A.dilate m).act - (B.dilate m).act).le_of_opNorm_le hop x
  rw [ContinuousLinearMap.sub_apply,hx,mul_one] at hact
  have hsc : ‖(B.value z : ℂ) • x - (A.value z : ℂ) • x‖ ≤ r := by
    rw [← sub_smul,norm_smul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hx,
      mul_one,abs_sub_comm]
    exact (hb z).le
  refine (norm_le_norm_sub_add _ ((B.dilate m).act x - (B.value z : ℂ) • x)).trans ?_
  rw [show (A.dilate m).act x - (A.value z : ℂ) • x -
      ((B.dilate m).act x - (B.value z : ℂ) • x) =
      ((A.dilate m).act x - (B.dilate m).act x) +
      ((B.value z : ℂ) • x - (A.value z : ℂ) • x) by abel]
  have hsum := (norm_add_le _ _).trans (add_le_add hact hsc)
  linarith only [hsum]

variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {F : ℝ → Detector} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

/-- Uniform control for a norm-continuously changing detector. The packet preparation
and reference path may be completely arbitrary subject to the propagation hypothesis. -/
theorem moving_reading (hp : Propagates T β ρ w F α ψ) (B : ℝ → Detector)
    (ht : TimeContinuous B) (hc : ∀ t, Continuous (B t).value) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      ‖((B t).dilate (Real.sqrt h)).act (packetState β ρ w ψ h t) -
        ((B t).value (α t) : ℂ) • packetState β ρ w ψ h t‖) := by
  intro δ hδ
  let P (S : Set ℝ) : Prop := ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ S,
    ‖((B t).dilate (Real.sqrt h)).act (packetState β ρ w ψ h t) -
      ((B t).value (α t) : ℂ) • packetState β ρ w ψ h t‖ < δ
  have hwin : P (Icc (-T) T) := by
    refine isCompact_Icc.induction_on (p:=P) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall (fun _ _ ht => False.elim ht)
    · intro S R hsub hr
      exact hr.mono fun _ hh t ht => hh t (hsub ht)
    · intro S R hs hr
      exact (hs.and hr).mono fun _ h t ht => ht.elim (h.1 t) (h.2 t)
    · intro s₀ _
      let U := {t : ℝ | ∀ z, |(B t).value z - (B s₀).value z| < δ/4}
      have hu : U ∈ 𝓝 s₀ := ht s₀ _ (by positivity)
      refine ⟨Icc (-T) T ∩ U,inter_mem_nhdsWithin _ hu,?_⟩
      have hr := hp.2.2.2.1 (B s₀) (hc s₀) (δ/2) (half_pos hδ)
      unfold P
      filter_upwards [hr,self_mem_nhdsWithin] with h hh hh' t htu
      have h₀ := hh t (abs_le.mpr htu.1)
      rw [abs_of_nonneg (norm_nonneg _)] at h₀
      refine (reading_transfer (A:=B t) (B:=B s₀) (r:=δ/4) htu.2 (Real.sqrt h)
        (packetState β ρ w ψ h t) (hp.1 h hh' t) (α t)).trans_lt ?_
      linarith only [h₀]
  unfold P at hwin
  filter_upwards [hwin] with h hh t hT
  rw [abs_of_nonneg (norm_nonneg _)]
  exact hh t (abs_le.mp hT)

#print axioms moving_reading

end ADM.Quantum.Sharp.Free
