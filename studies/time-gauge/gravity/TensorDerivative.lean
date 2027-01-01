import TensorEnvelope

/-! # The first two volume derivatives are polynomials times the same wave -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Quantum.HJ Quantum.HJ.Flow KG Set Filter
open scoped Real Topology
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000

variable {c k V : ℝ} {d : ℂ}

def transportRate (c V : ℝ) : ℂ := ((V⁻¹ / (3*hubble c) : ℝ):ℂ)
def curvature (c k : ℝ) (d : ℂ) (V : ℝ) := width c k d (time c V)
def linear (c k : ℝ) (d : ℂ) (V : ℝ) :=
  -transportRate c V * curvature c k d V * (V:ℂ)⁻¹
def quadratic (c k : ℝ) (d : ℂ) (V : ℝ) :=
  transportRate c V * Complex.I * deriv (width c k d) (time c V) / 2

theorem time_c1 (c : ℝ) : ContDiffOn ℝ 1 (time c) (Ioi 0) :=
  (contDiffOn_id.log (fun _ ht => (show (0:ℝ) < _ from ht).ne')).div_const (3*hubble c)

theorem transportRate_c1 (c : ℝ) : ContDiffOn ℝ 1 (transportRate c) (Ioi 0) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_id.inv
    (fun _ ht => (show (0:ℝ) < _ from ht).ne')).div_const (3*hubble c))

theorem curvature_c1 (hc : c ≠ 0) (hd : d.im ≠ 0) (k : ℝ) :
    ContDiffOn ℝ 1 (curvature c k d) (Ioi 0) :=
  ((width_c2 hc hd k).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp_contDiffOn (time_c1 c)

theorem linear_c1 (hc : c ≠ 0) (hd : d.im ≠ 0) (k : ℝ) :
    ContDiffOn ℝ 1 (linear c k d) (Ioi 0) := by
  have hi : ContDiffOn ℝ 1 (fun s : ℝ => (s:ℂ)⁻¹) (Ioi 0) :=
    Complex.ofRealCLM.contDiff.contDiffOn.inv (fun t ht =>
      Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne')
  exact ((transportRate_c1 c).neg.mul (curvature_c1 hc hd k)).mul hi

theorem quadratic_c1 (hc : c ≠ 0) (hd : d.im ≠ 0) (k : ℝ) :
    ContDiffOn ℝ 1 (quadratic c k d) (Ioi 0) :=
  (((transportRate_c1 c).mul contDiffOn_const).mul
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) _ from width_c2 hc hd k)).2.2.comp_contDiffOn
      (time_c1 c))).div_const 2

theorem tensor_first (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (hV : 0 < V) (x : ℝ) :
    dt (tensor c k d) (V,x) =
      (linear c k d V + quadratic c k d V * (x:ℂ)^2) * tensor c k d (V,x) := by
  have hwidth := width_deriv c k d hc (right_ne_zero_of_mul hd.ne')
  have h := Gaussian.dt (size c) (width c k d) k (size_c2 c).continuous (size_pos c)
    hwidth (time c V) x (width_pos c k d hc hk hd _)
  rw [tensor_dtime hc hk hd hV,tensorWave,h.deriv,← Complex.ofReal_pow (size c (time c V)) 3,time_cube hc hV,
    quadratic,(hwidth _).deriv,linear,curvature,tensor,tensorWave,transportRate]
  ring

def next₀ (A : ℝ → ℂ) (s : ℝ) := deriv A s + (A s)^2
def next₂ (A B : ℝ → ℂ) (s : ℝ) := deriv B s + 2 * A s * B s
def next₄ (B : ℝ → ℂ) (s : ℝ) := (B s)^2

theorem poly_second {A B : ℝ → ℂ} {f : Field}
    (hA : ContDiffOn ℝ 1 A (Ioi 0)) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hf : ContDiffOn ℝ 2 f positive)
    (he : ∀ {V}, 0 < V → ∀ x : ℝ, dt f (V,x) = (A V + B V * (x:ℂ)^2) * f (V,x))
    (hV : 0 < V) (x : ℝ) :
    dt (dt f) (V,x) =
      (next₀ A V + next₂ A B V * (x:ℂ)^2 + next₄ B V * (x:ℂ)^4) * f (V,x) := by
  have ha := (hA.contDiffAt (isOpen_Ioi.mem_nhds hV)).differentiableAt le_rfl
  have hb := (hB.contDiffAt (isOpen_Ioi.mem_nhds hV)).differentiableAt le_rfl
  have hf' : ContDiffOn ℝ 2 (fun t => f (t,x)) (Ioi 0) :=
    hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ h => h)
  have hu := (hf'.contDiffAt (isOpen_Ioi.mem_nhds hV)).differentiableAt (by decide)
  have eq : (fun t => dt f (t,x)) =ᶠ[𝓝 V] fun t => (A t + B t * (x:ℂ)^2) * f (t,x) :=
    (eventually_gt_nhds hV).mono fun _ h => he h x
  have h := ((ha.hasDerivAt.fun_add (hb.hasDerivAt.mul_const ((x:ℂ)^2))).fun_mul hu.hasDerivAt)
  change deriv (fun t => dt f (t,x)) V = _
  rw [eq.deriv_eq,h.deriv,show deriv (fun t => f (t,x)) V = dt f (V,x) from rfl,he hV,
    next₀,next₂,next₄]
  ring

#print axioms curvature_c1
#print axioms linear_c1
#print axioms quadratic_c1
#print axioms tensor_first
#print axioms poly_second
end ADM.Cone.Volume.WKB
