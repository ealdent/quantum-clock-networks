import GowdyVolumeConvexBase
import Mathlib.Analysis.Convex.Deriv

/-! # Vanishing quadratic forms and affine intervals -/
noncomputable section
namespace ADM.Gowdy.VolumeConvex
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open VolumeAccel
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model E} {T V : E →L[ℂ] E}


/-- The null cone of a positive semidefinite operator is its kernel. -/
theorem mean_zero_iff (hs : IsSelfAdjoint V) (hp : ∀ x, 0 ≤ mean V x) (x : E) :
    mean V x = 0 ↔ V x = 0 := by
  refine ⟨fun h => ?_,fun hx => by simp [mean,hx]⟩
  let g : ℝ → E := fun t => x + t • V x
  have h0 : g 0 = x := by simp [g]
  have hd : HasDerivAt g (V x) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (V x)).const_add x)
  have hd' : HasDerivAt (fun t => V (g t)) (V (V x)) 0 :=
    (V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hd
  have hm : IsLocalMin (fun t => mean V (g t)) 0 := by
    exact Eventually.of_forall fun t => by simpa only [h0,h] using hp (g t)
  have hz := hm.hasDerivAt_eq_zero
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (hd.inner ℂ hd'))
  change (⟪g 0,V (V x)⟫_ℂ + ⟪V x,V (g 0)⟫_ℂ).re = 0 at hz
  have he : ⟪x,V (V x)⟫_ℂ = ⟪V x,V x⟫_ℂ := (hs.isSymmetric x (V x)).symm
  have hn : (⟪V x,V x⟫_ℂ).re = ‖V x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (V x)
  rw [h0,he,Complex.add_re,hn] at hz
  exact norm_eq_zero.mp (by nlinarith only [hz])

/-- Exact agreement with a scalar affine function on a chosen set. -/
def AffineOn (s : Set ℝ) (f : ℝ → ℝ) : Prop := ∃ m c : ℝ, ∀ t ∈ s, f t = m*t + c

theorem AffineOn.mono {s r : Set ℝ} {f : ℝ → ℝ} (h : AffineOn s f) (hr : r ⊆ s) :
    AffineOn r f := by
  obtain ⟨m,c,he⟩ := h
  exact ⟨m,c,fun t ht => he t (hr ht)⟩

theorem AffineOn.second_zero {s : Set ℝ} {f : ℝ → ℝ} (h : AffineOn s f)
    {t : ℝ} (ht : s ∈ 𝓝 t) : deriv (deriv f) t = 0 := by
  obtain ⟨m,c,he⟩ := h
  have hg : f =ᶠ[𝓝 t] fun u => m*u+c := by filter_upwards [ht] with u hu using he u hu
  have hd : deriv (fun u => m*u+c) = fun _ => m := by
    ext u
    simpa only [mul_one] using (((hasDerivAt_id' u).const_mul m).add_const c).deriv
  rw [hg.deriv.deriv_eq,hd,deriv_const']

theorem affine_univ_of_second_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (deriv f)) (hz : ∀ t, deriv (deriv f) t = 0) :
    AffineOn univ f := by
  let m := deriv f 0
  let g := fun t => f t - m*t
  have hd (t : ℝ) : HasDerivAt g 0 t := by
    have hm : deriv f t = m := is_const_of_deriv_eq_zero hg hz t 0
    simpa only [hm,mul_one,sub_self] using
      (hf t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul m)
  refine ⟨m,g 0,fun t _ => ?_⟩
  have ht : f t - m*t = g 0 := is_const_of_deriv_eq_zero
    (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
  exact sub_eq_iff_eq_add'.mp ht

/-- A monotone derivative is strictly increasing unless the second
derivative vanishes throughout some nonempty open interval. -/
theorem strict_of_no_flat_interval {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hm : Monotone (deriv f))
    (h : ∀ l r : ℝ, l < r → (∀ t ∈ Ioo l r, deriv (deriv f) t = 0) → False) :
    StrictConvexOn ℝ univ f := by
  apply StrictMono.strictConvexOn_univ_of_deriv hf.continuous
  intro l r hl
  refine lt_of_le_of_ne (hm hl.le) fun he => h l r hl ?_
  intro t ht
  have heq : deriv f =ᶠ[𝓝 t] fun _ => deriv f l := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact hm.eq_of_ge_of_le he hu.1.le hu.2.le
  rw [heq.deriv_eq,deriv_const']

#print axioms mean_zero_iff
#print axioms AffineOn
#print axioms AffineOn.mono
#print axioms AffineOn.second_zero
#print axioms affine_univ_of_second_zero
#print axioms strict_of_no_flat_interval

end ADM.Gowdy.VolumeConvex
