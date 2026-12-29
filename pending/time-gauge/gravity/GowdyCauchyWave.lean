import GowdyCauchyGlue
import GowdyGeometryUnique

/-!
# Classical field and canonical momentum from arbitrary smooth data

Differentiate √t y_t = t φ_t + φ/2 to recover the wave equation
without differentiating the cutoff chosen at each point.
-/

noncomputable section
namespace ADM.Gowdy.Cauchy
open Set Real Filter
open scoped Topology
set_option maxHeartbeats 800000

variable {s t : ℝ}

def Trace (d : Data) (s : ℝ) (φ : Field) : Prop :=
  ∀ x : ℝ, φ (s,x) = d.g x ∧ s * dt φ (s,x) = d.p x

namespace Data
variable (d : Data)

def solution (s : ℝ) (q : ℝ × ℝ) : ℝ := d.y s q / √q.1

theorem solution_c2 (hs : 0 < s) : Smooth2 (d.solution s) := by
  intro q hq
  have h : 0 < q.1 := hq
  exact (((d.y_c2 hs).at_point q h).div (contDiffAt_fst.sqrt h.ne')
    (Real.sqrt_pos.2 h).ne').contDiffWithinAt

theorem solution_period (hp : d.Circle) (hs : 0 < s) : Periodic (d.solution s) := by
  intro t ht x
  simp only [solution,d.y_period hp hs t ht x]

theorem solution_local (d' : Data) (s t x : ℝ)
    (hg : EqOn d.g d'.g (Icc (x-|t-s|) (x+|t-s|)))
    (hp : EqOn d.p d'.p (Icc (x-|t-s|) (x+|t-s|))) :
    d.solution s (t,x) = d'.solution s (t,x) := by
  simp only [solution,d.y_local d' s t x hg hp]

theorem scale (s : ℝ) (ht : 0 < t) (x : ℝ) :
    d.y s (t,x) = √t * d.solution s (t,x) :=
  (mul_div_cancel₀ _ (Real.sqrt_pos.2 ht).ne').symm

theorem scale_t (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    √t * dt (d.y s) (t,x) = t * dt (d.solution s) (t,x) + d.solution s (t,x)/2 := by
  have hd : HasDerivAt (fun u => d.y s (u,x))
      (1/(2*√t) * d.solution s (t,x) + √t * dt (d.solution s) (t,x)) t := by
    apply ((Real.hasDerivAt_sqrt ht.ne').mul ((d.solution_c2 hs).regular.t (t,x) ht)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with u hu
    exact d.scale s hu x
  change √t * deriv (fun u => d.y s (u,x)) t = _
  rw [hd.deriv,mul_add,← mul_assoc,← mul_assoc (√t) (√t),Real.mul_self_sqrt ht.le]
  field_simp
  ring

theorem scale_xx (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    dx (dx (d.y s)) (t,x) = √t * dx (dx (d.solution s)) (t,x) := by
  have hx (w : ℝ) : dx (d.y s) (t,w) = √t * dx (d.solution s) (t,w) := by
    rw [dx]
    change deriv (fun u => d.y s (t,u)) w = _
    rw [funext (d.scale s ht)]
    exact (((d.solution_c2 hs).regular.x (t,w) ht).const_mul (√t)).deriv
  rw [dx]
  change deriv (fun u => dx (d.y s) (t,u)) x = _
  rw [funext hx]
  exact (((d.solution_c2 hs).regular.xx (t,x) ht).const_mul (√t)).deriv

theorem solution_initial (hs : 0 < s) : Trace d s (d.solution s) := by
  intro x
  obtain ⟨h₁,h₂⟩ := d.y_initial hs x
  have e := d.scale_t hs hs x
  have h₀ := mul_left_cancel₀ (Real.sqrt_pos.2 hs).ne' ((d.scale s hs x).symm.trans h₁)
  rw [h₂, mul_div_cancel₀ _ (Real.sqrt_pos.2 hs).ne',h₀] at e
  exact ⟨h₀,by linarith⟩

private theorem liouville {v a b c w : ℝ} (ht : 0 < t)
    (h₁ : √t * v = t*b+a/2)
    (h₂ : 1/(2*√t) * v + √t * (√t*w - 1/(4*t^2)*(√t*a)) = 1*b+t*c+b/2) :
    c+b/t-w = 0 := by
  have he : 1/(2*√t) * v = (t*b+a/2)/(2*t) := by
    rw [← h₁]
    field_simp
    rw [Real.sq_sqrt ht.le]
    ring
  have hw : √t * (√t*w - 1/(4*t^2)*(√t*a)) = t*w-a/(4*t) := by
    field_simp
    ring_nf
    rw [Real.sq_sqrt ht.le]
    ring
  rw [he,hw] at h₂
  field_simp at h₂ ⊢
  apply mul_left_cancel₀ (show (16:ℝ)*t ≠ 0 by positivity)
  linear_combination -h₂

theorem solution_wave (hs : 0 < s) : Solves (d.solution s) := by
  rintro ⟨t,x⟩ (ht : 0 < t)
  have hf := (d.solution_c2 hs).regular
  have hl := (Real.hasDerivAt_sqrt ht.ne').mul ((d.y_c2 hs).regular.tt (t,x) ht)
  have hr := ((hasDerivAt_id' t).mul (hf.tt (t,x) ht)).add ((hf.t (t,x) ht).div_const 2)
  have e : (fun u => √u * dt (d.y s) (u,x)) =ᶠ[𝓝 t]
      (fun u => u * dt (d.solution s) (u,x) + d.solution s (u,x)/2) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact d.scale_t hs hu x
  have h := (hl.congr_of_eventuallyEq e.symm).unique hr
  rw [d.y_wave hs ht, d.scale_xx hs ht, d.scale s ht] at h
  exact liouville ht (d.scale_t hs ht x) h

end Data

variable {d : Data} {φ ψ : Field}

/-- Uniqueness in the full periodic C² class, with no Fourier hypothesis. -/
theorem Trace.unique (hφ : Trace d s φ) (hψ : Trace d s ψ)
    (h₁ : Smooth2 φ) (h₂ : Smooth2 ψ) (w₁ : Solves φ) (w₂ : Solves ψ)
    (p₁ : Periodic φ) (p₂ : Periodic ψ) (hs : 0 < s) :
    EqOn φ ψ halfPlane :=
  fun q hq => cauchy_unique h₁ h₂ w₁ w₂ p₁ p₂ hs
    (fun x => (hφ x).1.trans (hψ x).1.symm)
    (fun x => mul_left_cancel₀ hs.ne' ((hφ x).2.trans (hψ x).2.symm)) hq q.2

#print axioms Data.solution_c2
#print axioms Data.solution_period
#print axioms Data.solution_local
#print axioms Data.scale
#print axioms Data.scale_t
#print axioms Data.scale_xx
#print axioms Data.solution_initial
#print axioms Data.solution_wave
#print axioms Trace.unique
end ADM.Gowdy.Cauchy
