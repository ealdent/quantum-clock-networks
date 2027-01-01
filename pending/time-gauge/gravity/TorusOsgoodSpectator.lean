import TorusOsgoodTail

/-! # Spectator extension preserves all products, order and operator norm bounds -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 750000
variable {κ ι : Type} {e : ι ↪ κ}
  {B C : Fock ι →L[ℂ] Fock ι} {U V : Fock κ →L[ℂ] Fock κ}


def Spectator (e : ι ↪ κ) (B : Fock ι →L[ℂ] Fock ι) (U : Fock κ →L[ℂ] Fock κ) : Prop :=
  ∀ (a : Tail e) (x : Fock κ), slice a (U x) = B (slice a x)

theorem Spectator.sub (h : Spectator e B U) (k : Spectator e C V) :
    Spectator e (B-C) (U-V) := by
  intro a x
  rw [ContinuousLinearMap.sub_apply,map_sub,h a,k a,ContinuousLinearMap.sub_apply]

theorem Spectator.mul (h : Spectator e B U) (k : Spectator e C V) :
    Spectator e (B*C) (U*V) := by
  intro a x
  rw [ContinuousLinearMap.mul_apply,h a,k a,ContinuousLinearMap.mul_apply]

theorem Spectator.smul (h : Spectator e B U) (c : ℂ) :
    Spectator e (c • B) (c • U) := by
  intro a x
  rw [ContinuousLinearMap.smul_apply,map_smul,h a,ContinuousLinearMap.smul_apply]

theorem Spectator.bracket (h : Spectator e B U) (k : Spectator e C V) (r : ℝ) :
    Spectator e (Osgood.bracket r B C) (Osgood.bracket r U V) :=
  ((h.mul k).sub (k.mul h)).smul _

theorem Spectator.sum (h : Spectator e B U) (x y : Fock κ) :
    HasSum (fun a : Tail e => ⟪slice a x,B (slice a y)⟫_ℂ) ⟪x,U y⟫_ℂ := by
  exact (slice_sum e x (U y)).congr_fun fun a => by rw [h a y]

theorem Spectator.positive (h : Spectator e B U)
    (hb : ∀ x, 0 ≤ (⟪x,B x⟫_ℂ).re) (x : Fock κ) : 0 ≤ (⟪x,U x⟫_ℂ).re := by
  have hs := Complex.reCLM.hasSum (h.sum x x)
  exact hs.nonneg fun a => hb _

theorem slice_norm (e : ι ↪ κ) (x : Fock κ) :
    HasSum (fun a : Tail e => ‖slice a x‖^2) (‖x‖^2) := by
  rw [← Complex.hasSum_ofReal]
  simp only [Complex.ofReal_pow]
  simpa only [inner_self_eq_norm_sq_to_K] using slice_sum e x x

theorem Spectator.norm_le (h : Spectator e B U) {b : ℝ} (hb : ‖B‖ ≤ b) : ‖U‖ ≤ b := by
  have hb' := (norm_nonneg _).trans hb
  apply ContinuousLinearMap.opNorm_le_bound _ hb'
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun a => ?_) (slice_norm e (U x)) ((slice_norm e x).mul_left _)
  rw [h a x,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_of_opNorm_le hb _) 2

theorem Spectator.of_basis [DecidableEq κ]
    (he : ∀ (a b : Tail e) (μ ν : Multiset ι),
      ⟪basis κ (μ.map e + a.val),U (basis κ (ν.map e + b.val))⟫_ℂ =
        if a.val=b.val then ⟪basis ι μ,B (basis ι ν)⟫_ℂ else 0) :
    Spectator e B U := by
  have h (a : Tail e) (ρ : Multiset κ) : slice a (U (basis κ ρ)) = B (slice a (basis κ ρ)) := by
    obtain ⟨⟨b,ν⟩,heq⟩ := (combine_bijective e).2 ρ
    change ν.map e + b.val = ρ at heq
    subst ρ
    apply (basis ι).repr.injective
    apply lp.ext
    funext μ
    rw [HilbertBasis.repr_apply_apply,slice_entry,he,HilbertBasis.repr_apply_apply,
      slice_basis]
    by_cases h : a = b
    · simp [h]
    · simp [h,show a.val ≠ b.val from fun h' => h (Subtype.ext h')]
  intro a x
  have h1 := (slice a).hasSum (U.hasSum ((basis κ).hasSum_repr x))
  have h2 := B.hasSum ((slice a).hasSum ((basis κ).hasSum_repr x))
  exact h1.unique (h2.congr_fun fun ν => by simp only [map_smul,h])

#print axioms Spectator.of_basis
#print axioms Spectator.norm_le
#print axioms Spectator.positive
end ADM.Quantum.Osgood
