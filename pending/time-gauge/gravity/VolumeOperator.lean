import VolumePull

/-! # Exact transformation of the second-order volume equation -/
noncomputable section
namespace ADM.Cone.Volume
open Set KG Filter
open scoped Topology
set_option maxHeartbeats 850000

def inverseArea (V : ℝ) := Real.exp (-2 * Real.log V / 3)
def A (v V : ℝ) := v^2/V^2
def L (κ q : ℝ) (p : ℝ × ℝ) := κ^2 + q * inverseArea p.1 * p.2^2

def U (κ q : ℝ) (p : ℝ × ℝ) :=
  κ^2 * Real.exp (2*p.1) + q * Real.exp (4*p.1/3) * p.2^2 - 1/4

theorem U_c1 (κ q : ℝ) : ContDiff ℝ 1 (U κ q) := by
  unfold U
  fun_prop

theorem U_pull (κ q x : ℝ) {V : ℝ} (hV : 0 < V) :
    U κ q (Real.log V,x) = V^2 * L κ q (V,x) - 1/4 := by
  simp only [U,L,inverseArea]
  have h : Real.exp (2 * Real.log V) = V^2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hV, sq]
  rw [show 4 * Real.log V / 3 = 2 * Real.log V + -2 * Real.log V / 3 by ring,
    Real.exp_add, h]
  ring

def wdw (v κ q : ℝ) (Ψ : Field) (p : ℝ × ℝ) :=
  dt (dt Ψ) p - (A v p.1 : ℂ) * dx (dx Ψ) p + (L κ q p:ℂ) * Ψ p

def residual (v κ q : ℝ) (f : Field) (p : ℝ × ℝ) :=
  dt (dt f) p - (v:ℂ)^2 * dx (dx f) p + (U κ q p:ℂ) * f p

structure Physical (v κ q : ℝ) (Ψ : Field) : Prop where
  smooth : ContDiffOn ℝ 2 Ψ positive
  kernel : ∀ V : ℝ, 0 < V → ∀ x, wdw v κ q Ψ (V,x) = 0

variable {f Ψ : Field} {V v κ q : ℝ}

theorem transform (hf : ContDiff ℝ 2 f) (v κ q : ℝ) (hV : 0 < V) (x : ℝ) :
    wdw v κ q (pull f) (V,x) =
      (Real.exp (Real.log V/2):ℂ)/(V:ℂ)^2 * residual v κ q f (Real.log V,x) := by
  simp only [wdw, residual, dtt_pull hf hV, dxx_pull hf, pull, A, U_pull κ q x hV]
  push_cast
  have hv := Complex.ofReal_ne_zero.mpr hV.ne'
  field_simp
  ring

theorem transform_zero (hf : ContDiff ℝ 2 f) (v κ q : ℝ) (hV : 0 < V) (x : ℝ) :
    wdw v κ q (pull f) (V,x) = 0 ↔ residual v κ q f (Real.log V,x) = 0 := by
  have hn : (Real.exp (Real.log V/2):ℂ)/(V:ℂ)^2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hV.ne'))
  rw [transform hf v κ q hV, mul_eq_zero_iff_left hn]

theorem physical_iff (hf : ContDiff ℝ 2 f) (v κ q : ℝ) :
    Physical v κ q (pull f) ↔ ∀ p, dt (dt f) p = (v:ℂ)^2 * dx (dx f) p -
      (U κ q p:ℂ) * f p := by
  constructor
  · intro h p
    have he := (transform_zero hf v κ q (Real.exp_pos p.1) p.2).mp
      (h.kernel _ (Real.exp_pos p.1) _)
    rw [Real.log_exp, Prod.mk.eta, residual] at he
    linear_combination he
  · intro h
    refine ⟨pull_c2 hf,fun V hV x => (transform_zero hf v κ q hV x).mpr ?_⟩
    rw [residual, h]
    ring

theorem dt_local {r : ℝ} (h : ∀ V, r < V → ∀ x, f (V,x) = Ψ (V,x))
    (hV : r < V) (x : ℝ) : dt f (V,x) = dt Ψ (V,x) := by
  have he : (fun t => f (t,x)) =ᶠ[𝓝 V] (fun t => Ψ (t,x)) :=
    (lt_mem_nhds hV).mono fun t ht => h t ht x
  exact he.deriv_eq

theorem dx_local (h : ∀ x, f (V,x) = Ψ (V,x)) (x : ℝ) :
    dx f (V,x) = dx Ψ (V,x) :=
  congrArg (fun u : ℝ → ℂ => deriv u x) (funext h)

theorem wdw_local {r : ℝ} (h : ∀ V, r < V → ∀ x, f (V,x) = Ψ (V,x))
    (hV : r < V) (x : ℝ) : wdw v κ q f (V,x) = wdw v κ q Ψ (V,x) := by
  rw [wdw, wdw, dt_local (fun _ ht => dt_local h ht) hV,
    dx_local (dx_local (h V hV)), h V hV]

theorem equation_lift (h : Physical v κ q Ψ) :
    ∀ p, dt (dt (lift Ψ)) p = (v:ℂ)^2 * dx (dx (lift Ψ)) p -
      (U κ q p:ℂ) * lift Ψ p := by
  apply (physical_iff (lift_c2 h.smooth) v κ q).mp
  refine ⟨pull_c2 (lift_c2 h.smooth),fun V hV x => ?_⟩
  rw [wdw_local (fun _ ht => pull_lift Ψ ht) hV, h.kernel V hV]

theorem trace (f : Field) (x : ℝ) : pull f (1,x) = f (0,x) := by simp [pull]

theorem velocity (hf : ContDiff ℝ 2 f) (x : ℝ) :
    dt (pull f) (1,x) = dt f (0,x) + f (0,x)/2 := by
  rw [dt_pull (hf.differentiable (by norm_num)) one_pos, trace]
  simp [offset]

#print axioms U_c1
#print axioms U_pull
#print axioms transform
#print axioms transform_zero
#print axioms physical_iff
#print axioms wdw_local
#print axioms equation_lift
#print axioms trace
#print axioms velocity
end ADM.Cone.Volume
