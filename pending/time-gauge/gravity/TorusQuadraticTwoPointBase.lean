import TorusQuadraticLocal
import TorusGravitonEdgeEnergyInitial

/-! # An actual common input at either endpoint of the clock window -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.TwoPoint
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral Space End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Noise (meter)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L r p : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S A : Finset Site} {l : ℝ}
  {x : ↥neutral}

/-- Launch an existing solution family at the specified reading. -/
def between (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral) (r t : ℝ) : ↥neutral ≃ₗᵢ[ℂ] ↥neutral :=
  (U r).symm.trans (U t)

theorem between_apply (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral) (r t : ℝ) (x : ↥neutral) :
    between U r t x = U t ((U r).symm x) := rfl

@[simp] theorem between_start (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral) (r : ℝ) (x : ↥neutral) :
    between U r r x = x := (U r).apply_symm_apply _

theorem between_comp (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral) (r q t : ℝ) (x : ↥neutral) :
    between U q t (between U r q x) = between U r t x := by
  simp only [between_apply,LinearIsometryEquiv.symm_apply_apply]

/-- The meter second moment is measured on the actual input, before any
backward propagation. -/
theorem launch_square (w : Window u a) (ρ : TorusQuantum.Width) (β : ScaleTT.Frame)
    (hr : |r| ≤ a) (x : Fock AllMode) :
    square (meter β ρ w r) x ≤ exp (4*a)^2 * square (meter β ρ w 0) x := by
  rw [← square_times]
  refine square_mono (fun z => ?_) _
  have hz : 0 ≤ (meter β ρ w r).value z := by
    rw [Noise.meter_value,Noise.energy]
    exact vacuumEnergy_pos _
  rw [abs_of_nonneg hz]
  exact Pair.Edge.meter_at w ρ β hr z

theorem mean_le (hx : ‖x‖ ≤ 1) (he : square (meter β ρ w r) x.val ≤ p^36) :
    expect (meter β ρ w r).op x.val ≤ p^18 := by
  let G := meter β ρ w r
  have hz : expect G.op x.val ≤ ‖G.op x.val‖ := (le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hx)))
  refine hz.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
  rw [← pow_mul]
  exact (op_square_le G x.val).trans he

section Paths
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [CompleteSpace E] {h R : ℝ}
  {X Y : ℝ → E} {A B : ℝ → E →L[ℂ] E}


theorem path_comparison {q : ℝ} (hh : 0 < h)
    (hx : ∀ s, HasDerivAt X ((-Complex.I / (h:ℂ)) • A s (X s)) s)
    (hy : ∀ s, HasDerivAt Y ((-Complex.I / (h:ℂ)) • B s (Y s)) s)
    (ha : ∀ s, IsSelfAdjoint (A s))
    (hb : ∀ s, |s| ≤ a → ‖⟪X s,(A s - B s) (Y s)⟫_ℂ‖ ≤ R)
    (hq : |q| ≤ a) (h0 : X q = Y q) (ht : |t| ≤ a) (hn : ‖X t‖ = ‖X q‖) (hm : ‖Y t‖ = ‖X q‖) :
    h * ‖X t - Y t‖^2 ≤ 2 * R * |t-q| := by
  have hq := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (overlap_rate (A:=A) (B:=B) hh (hx r) (hy r) (ha r)).hasDerivWithinAt)
    (fun r hr => by rw [norm_mul,Complex.norm_I,one_mul]; exact hb r (abs_le.mpr hr))
    (convex_Icc (-a) a) (show q ∈ Icc (-a) a from abs_le.mp hq)
    (show t ∈ Icc (-a) a from abs_le.mp ht)
  rw [Real.norm_eq_abs,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hh.le,
    ← h0] at hq
  have h1 : ‖X q‖^2 - (⟪X t,Y t⟫_ℂ).re ≤ ‖⟪X t,Y t⟫_ℂ - ⟪X q,X q⟫_ℂ‖ := by
    have hh0 : (⟪X q,X q⟫_ℂ).re = ‖X q‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) (X q)
    rw [← hh0,norm_sub_rev,← Complex.sub_re]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  rw [norm_sub_sq (𝕜:=ℂ),hn,hm,RCLike.re_to_complex]
  linarith only [(mul_le_mul_of_nonneg_left h1 hh.le).trans hq]
end Paths

#print axioms between_comp
#print axioms launch_square
#print axioms mean_le
#print axioms path_comparison
end ADM.Quantum.Osgood.Quadratic.TwoPoint
