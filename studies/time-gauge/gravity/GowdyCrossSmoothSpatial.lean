import GowdyCrossSmoothInitial
import GowdyCrossSmoothDefect

/-! # Propagation of the spatial derivative on a finite strip -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter Set Real
open scoped Topology
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

open Asymptotics
variable {u v : Bundle} {l r s : ℝ} {f : Profile}

theorem uniform_derivative (stab : Stability) (hl : 0 < l) (hs : s ∈ Icc l r)
    (hu : Solves u l r) (hi : Starts u s f) (hf : ∀ i, ContDiff ℝ 1 (f i)) (hp : Initial f)
    (hv : OnStrip v l r) (hd : Along v (variation u v) l r)
    (he : Starts v s (fun i => deriv (f i))) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h : ℝ in 𝓝 0, BoundedBy (translateX h u - u - h • v) l r (c * |h|) := by
  obtain ⟨C,V,hC,_,hb⟩ := translation_error stab hl hs hu hv hd
  let ε := c/(2*C)
  have hε : 0 < ε := by unfold ε; positivity
  have hw : ∀ᶠ h : ℝ in 𝓝 0, |h| * V^2 < ε := by
    have hcont : Continuous (fun h : ℝ => |h| * V^2) := by fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have h1 : ∀ᶠ h : ℝ in 𝓝 0, |h| < 1 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hw,h1,taylor_initial hf hp hε] with h hvh hh ht
  have hb' := hb h (ε*|h|) hh.le (by positivity) (by
    intro i x
    rw [hi i _,hi i _,he i x]
    exact ht i x)
  have hsq : h^2*V^2 ≤ ε*|h| := by
    rw [← sq_abs, pow_two, mul_assoc, mul_comm ε]
    exact mul_le_mul_of_nonneg_left hvh.le (abs_nonneg _)
  intro i t x htx
  refine (hb' i t x htx).trans ?_
  calc
    _ ≤ C * (ε*|h| + ε*|h|) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hC.le
    _ = c * |h| := by unfold ε; field_simp; ring

theorem spatial_derivative (stab : Stability) (hl : 0 < l) (hs : s ∈ Icc l r)
    (hu : Solves u l r) (hi : Starts u s f) (hf : ∀ i, ContDiff ℝ 1 (f i)) (hp : Initial f)
    (hv : OnStrip v l r) (hd : Along v (variation u v) l r)
    (he : Starts v s (fun i => deriv (f i))) (i : Face) (t x : ℝ) (ht : t ∈ Icc l r) :
    HasDerivAt (fun y => u i (t,y)) (v i (t,x)) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro c hc
  filter_upwards [uniform_derivative stab hl hs hu hi hf hp hv hd he hc] with h hh
  change ‖u i (t,x+h) - u i (t,x) - h*v i (t,x)‖ ≤ c * ‖h‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact hh i t x ht

theorem spatial_strip (lin : LinearExistence) (stab : Stability)
    (hl : 0 < l) (hs : s ∈ Icc l r)
    (hu : Solves u l r) (hi : Starts u s f) (hf : ∀ i, ContDiff ℝ 1 (f i)) (hp : Initial f) :
    ∃ v : Bundle, OnStrip v l r ∧ Along v (variation u v) l r ∧
      Starts v s (fun i => deriv (f i)) ∧
      ∀ i t x, t ∈ Icc l r → HasDerivAt (fun y => u i (t,y)) (v i (t,x)) x := by
  obtain ⟨v,hv,hd,he⟩ := lin hu.strip hl hs _ (derivative_initial hf hp)
  exact ⟨v,hv,hd,he,spatial_derivative stab hl hs hu hi hf hp hv hd he⟩

#print axioms uniform_derivative
#print axioms spatial_derivative
#print axioms spatial_strip

end ADM.Gowdy.Cross.Char
