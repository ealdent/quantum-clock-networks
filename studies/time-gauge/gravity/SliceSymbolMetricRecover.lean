import SliceEinsteinFrame
import SliceTilt

/-! # Spatial reconstruction from the horizontal block of the ambient metric -/
noncomputable section
namespace ADM.Slice.SymbolMetric
open Quantum
open TorusSpace (R Point eval eval_ext)
open TorusAtlas (Atlas Ball Gauge)
open TorusAtlas.Homogeneous (reading reading_exact reading_shift reading_scale
  scaleSquared scale_exact line_eq spatial_eq)
open LatticeAtlas (coefficient envelope_pos)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000

variable {s c s' c' : ℝ} {u : Atlas s c} {v : Atlas s' c'}
  {d e : TorusAtlas.State} {b : Gauge u} {b' : Gauge v}
  {γ γ' : ℝ → TorusAtlas.State} {t r : ℝ}

theorem atPoint_injective : Function.Injective atPoint := by
  intro q q' h
  funext i k
  exact eval_ext fun x => congrArg (fun M => M i k) (congrFun h x)

/-- The spatial block of any ambient line element. -/
def block (G : Metric) (t : ℝ) (x : X) : Matrix I I ℝ :=
  Matrix.of fun i k => G (t,x) (tiltAxis (some i)) (tiltAxis (some k))

theorem block_eq (b : Gauge u) (γ : ℝ → TorusAtlas.State) (t : ℝ) :
    block (Einstein.ambient b γ) t = atPoint (u.q (γ t)) := by
  funext x
  ext i k
  change Einstein.ambient b γ (t,x) (tiltAxis (some i)) (tiltAxis (some k)) =
    eval x (u.q (γ t) i k)
  rw [Einstein.ambient_apply,line_eq,spatial_eq,spatial_eq,tiltAxis,tiltAxis]
  simp [Matrix.mulVec,dotProduct,atPoint,Pi.single_apply,ite_mul,mul_ite]

theorem block_iff :
    block (Einstein.ambient b γ) t = block (Einstein.ambient b' γ') r ↔
      u.q (γ t) = v.q (γ' r) := by
  rw [block_eq,block_eq,atPoint_injective.eq_iff]

theorem q_eq_of_ambient (h : ∀ x : X, Einstein.ambient b γ (t,x) =
    Einstein.ambient b' γ' (r,x)) : u.q (γ t) = v.q (γ' r) := by
  apply (block_iff (b:=b) (b':=b') (γ:=γ) (γ':=γ') (t:=t) (r:=r)).mp
  funext x
  simp only [block,h x]

/-- The atlas pullback recovers scale and every clipped position, including
    all standing TT modes. No information about the momenta is assumed. -/
theorem q_iff (hd : Ball s u.t d) (he : Ball s' v.t e) :
    u.q d = v.q e ↔ d.1 = e.1 ∧ d.2.1 = e.2.1 := by
  constructor
  · intro h
    have hs : d.1 = e.1 := by
      have eq := congrArg scaleSquared h
      rw [scale_exact hd,scale_exact he] at eq
      linarith only [Real.exp_injective eq]
    refine ⟨hs,Prod.ext ?_ ?_⟩
    · funext j
      rw [← reading_exact hd,← reading_exact he,h]
    · apply BoundedContinuousFunction.ext
      intro i
      have hit := u.q_amplitude hd i
      rw [h,v.q_amplitude he,hs,coefficient,coefficient] at hit
      exact mul_left_cancel₀ (envelope_pos i).ne'
        (mul_left_cancel₀ (Real.exp_pos _).ne' hit.symm)
  · rintro ⟨hs,hq⟩
    rw [u.decoded_metric hd,v.decoded_metric he,hs,hq]

theorem chart_of_ambient (hd : Ball s u.t (γ t)) (he : Ball s' v.t (γ' r))
    (h : ∀ x : X, Einstein.ambient b γ (t,x) = Einstein.ambient b' γ' (r,x)) :
    (γ t).1 = (γ' r).1 ∧ (γ t).2.1 = (γ' r).2.1 :=
  (q_iff hd he).mp (q_eq_of_ambient h)

/-- A translated and globally rescaled ambient spatial block gives the
    identical integrated, scale-free shear. -/
theorem reading_of_block {q q' : Tensor R} (j : Fin 5) (x₀ : X) {k : ℝ} (hk : k ≠ 0)
    (h : ∀ x i l, atPoint q x i l = k * atPoint q' (x+x₀) i l) :
    reading j q = reading j q' := by
  have he : q = k • LatticeChart.shifted x₀ q' := by
    funext i l
    exact eval_ext fun x => h x i l
  rw [he,reading_scale _ _ hk,reading_shift]

#print axioms atPoint_injective
#print axioms block_eq
#print axioms block_iff
#print axioms q_eq_of_ambient
#print axioms q_iff
#print axioms chart_of_ambient
#print axioms reading_of_block
end ADM.Slice.SymbolMetric
