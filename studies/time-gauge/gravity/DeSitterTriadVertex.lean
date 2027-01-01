import DeSitterTriadOpposite

/-! # The invariant cubic quadrature, including every sine contribution -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Triad

private theorem expand (x y z u v w h : ℂ) :
    h*u*v*w - h*x*y*w + h*x*v*z + h*u*y*z =
    (4*factor) * (
      h*((Circular.a:ℂ)*(x - Complex.I*u))*((Circular.a:ℂ)*(y - Complex.I*v))*
        ((Circular.a:ℂ)*(z + Complex.I*w)) -
      h*((Circular.a:ℂ)*(x + Complex.I*u))*((Circular.a:ℂ)*(y + Complex.I*v))*
        ((Circular.a:ℂ)*(z - Complex.I*w))) := by
  let D := h*u*v*w - h*x*y*w + h*x*v*z + h*u*y*z
  have he : (x - Complex.I*u)*(y - Complex.I*v)*(z + Complex.I*w) -
      (x + Complex.I*u)*(y + Complex.I*v)*(z - Complex.I*w) =
      -2*Complex.I*(u*v*w-x*y*w+x*v*z+u*y*z) := by
    linear_combination (2 * Complex.I * u * v * w) * Complex.I_sq
  have ha : (2:ℂ)*(Circular.a:ℂ)^2 = 1 := by exact_mod_cast Circular.a_sq
  rw [factor_eq]
  symm
  calc
    _ = (4*(Circular.a:ℂ)^3*Complex.I)*h*(Circular.a:ℂ)^3 *
      ((x - Complex.I*u)*(y - Complex.I*v)*(z + Complex.I*w) -
       (x + Complex.I*u)*(y + Complex.I*v)*(z - Complex.I*w)) := by ring
    _ = -(Complex.I^2) * (2*(Circular.a:ℂ)^2)^3 * D := by rw [he]; unfold D; ring
    _ = D := by rw [ha,Complex.I_sq]; ring

variable (g : Triad) (e : Catalog) (c t : ℝ)

theorem raw_decomposition :
    Product.ket (g.third e cosine cosine cosine) -
    Product.ket (g.third e sine sine cosine) +
    Product.ket (g.third e sine cosine sine) +
    Product.ket (g.third e cosine sine sine) =
      (4*factor) • (vector (g.pattern e) - vector (g.reverse e)) := by
  rw [Occupation.vector,Occupation.vector,pattern_word,reverse_word]
  apply Product.ext_ket
  intro f
  simp only [inner_add_right,inner_sub_right,inner_smul_right,triple_coordinates,
    plus_eq,minus_eq]
  exact expand _ _ _ _ _ _ _

/-- Position readings in the real quadratures with the signs of the exact
resonance p₁ + p₂ − p₃ = 0. -/
def vertex : Space :=
  g.cosines e c t - g.readings e c t sine sine cosine +
    g.readings e c t sine cosine sine + g.readings e c t cosine sine sine

def amplitude₃ := g.amplitude c t * (4*factor)

theorem vertex_eq :
    g.vertex e c t =
      g.amplitude₃ c t • ((g.excited e c t).val - (g.opposite e c t).val) := by
  rw [vertex,cosines,readings,readings,readings,readings,← smul_sub,← smul_add,← smul_add,
    ← map_sub,← map_add,← map_add,raw_decomposition,map_smul,map_sub,
    smul_smul,amplitude₃,excited_val,opposite_val]

theorem vertex_mem : g.vertex e c t ∈ fixed e := by
  rw [vertex_eq]
  exact (fixed e).smul_mem _ ((fixed e).sub_mem
    (g.excited e c t).property (g.opposite e c t).property)

def source : fixed e := ⟨g.vertex e c t,g.vertex_mem e c t⟩

theorem source_eq :
    g.source e c t = g.amplitude₃ c t • (g.excited e c t - g.opposite e c t) :=
  Subtype.ext (g.vertex_eq e c t)

theorem source_overlap :
    ⟪g.excited e c t,g.source e c t⟫_ℂ = g.amplitude₃ c t := by
  rw [source_eq,inner_smul_right,inner_sub_right,orthogonal,inner_self_eq_norm_sq_to_K,unit]
  simp

theorem vertex_coefficient :
    ⟪(g.excited e c t).val,g.vertex e c t⟫_ℂ = g.amplitude₃ c t :=
  g.source_overlap e c t

theorem amplitude₃_norm : ‖g.amplitude₃ c t‖ =
    √2 * (sd c (siteK g.a) t * sd c (siteK g.b) t * sd c (siteK g.d) t) := by
  have hf : ‖(4:ℂ) * factor‖ = √2 := by
    rw [norm_mul,factor,circular_norm]
    norm_num
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,inv_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  rw [amplitude₃,norm_mul,hf,amplitude_norm,mul_comm]

theorem vertex_norm : ‖⟪(g.excited e c t).val,g.vertex e c t⟫_ℂ‖ =
    √2 * (sd c (siteK g.a) t * sd c (siteK g.b) t * sd c (siteK g.d) t) := by
  rw [vertex_coefficient,amplitude₃_norm]

theorem source_norm : ‖g.source e c t‖ =
    2 * (sd c (siteK g.a) t * sd c (siteK g.b) t * sd c (siteK g.d) t) := by
  have h : ‖g.excited e c t - g.opposite e c t‖ = √2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := ℂ),unit,opposite_unit,orthogonal,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [source_eq,norm_smul,h,amplitude₃_norm,mul_right_comm,Real.mul_self_sqrt (by norm_num)]

#print axioms raw_decomposition
#print axioms vertex_eq
#print axioms vertex_mem
#print axioms source_overlap
#print axioms vertex_norm
#print axioms source_norm
end Triad

end ADM.Quantum.HJ.Flow.DeSitter.Torus
