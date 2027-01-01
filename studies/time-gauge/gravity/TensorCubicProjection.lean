import TensorCubicPhase
import TensorCubicDuhamel

/-! # The physical transition equation on transported circular excitations -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

def frequencies (g : Triad) : Triple :=
  ⟨siteK g.a,siteK g.b,siteK g.d,siteK_pos _,siteK_pos _,siteK_pos _⟩

def multiplier (c : ℝ) (T : Triple) :=
  channel c T.x * channel c T.y * channel c T.z * (4*Triad.factor)

theorem multiplier_sq (c : ℝ) (T : Triple) :
    ‖multiplier c T‖^2 = 2 * hubble c ^ 6 / T.prod^3 := by
  have hf : ‖(4:ℂ) * Triad.factor‖^2 = 2 := by
    rw [norm_mul,Triad.factor,Triad.circular_norm,mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [multiplier,norm_mul,mul_pow,hf,norm_mul,mul_pow,norm_mul,mul_pow,channel_sq c T.hx,
    channel_sq c T.hy,channel_sq c T.hz,Triple.prod]
  ring

variable (g : Triad) (e : Catalog)

theorem matrix_element (hc : c ≠ 0) (t : ℝ) :
    ⟪g.excited e c t,g.source e c t⟫_ℂ =
      multiplier c (frequencies g) * product (frequencies g) c t := by
  rw [Triad.source_overlap,Triad.amplitude₃,Triad.amplitude,channel_phase hc (siteK_pos g.a),
    channel_phase hc (siteK_pos g.b),channel_phase hc (siteK_pos g.d)]
  simp only [frequencies,multiplier,product,packet]
  ring

def response (c : ℝ) (T : Triple) (v : ℂ) (t : ℝ) :=
  v * multiplier c T * weight T c t

def Weak (c : ℝ) (v : ℂ) (b : ℝ → ℂ) :=
  ∀ t, HasDerivAt b (Complex.I * size c t * v * ⟪g.excited e c t,g.source e c t⟫_ℂ) t

theorem solution (hc : c ≠ 0) (v : ℂ) :
    Weak g e c v (response c (frequencies g) v) := by
  intro t
  rw [matrix_element g e hc]
  convert (weight_rate (frequencies g) hc t).const_mul (v * multiplier c (frequencies g)) using 1
  ring

theorem project (hc : c ≠ 0) {v : ℂ} {A : ℝ → ℂ}
    (h : BornEquation (frequencies g) c v (pulse (frequencies g) c A)) :
    Weak g e c v (fun t => A t * ⟪g.excited e c t,g.source e c t⟫_ℂ) := by
  have k := (born_iff _ hc).mp h
  intro t
  simp_rw [matrix_element g e hc]
  convert (k t).mul ((product_rate (frequencies g) hc t).const_mul
    (multiplier c (frequencies g))) using 1
  ring

theorem selected_projection (hc : c ≠ 0) (v : ℂ) (t : ℝ) :
    v * G (frequencies g) c t * ⟪g.excited e c t,g.source e c t⟫_ℂ =
      response c (frequencies g) v t := by
  rw [matrix_element g e hc,response,← G_product]
  ring

variable {g e} {v : ℂ} {b : ℝ → ℂ}

theorem Weak.between (h : Weak g e c v b) (hc : c ≠ 0) (s t : ℝ) :
    b t - b s = response c (frequencies g) v t - response c (frequencies g) v s := by
  have d (r : ℝ) : HasDerivAt (b - response c (frequencies g) v) 0 r := by
    have eq := (h r).sub (solution g e hc v r)
    rwa [sub_self] at eq
  have a := is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt)
    (fun r => (d r).deriv) t s
  simp only [Pi.sub_apply] at a
  linear_combination a

#print axioms multiplier_sq
#print axioms matrix_element
#print axioms solution
#print axioms project
#print axioms selected_projection
#print axioms Weak.between

end ADM.Quantum.HJ.TensorCubic
