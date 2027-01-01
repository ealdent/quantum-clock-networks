import DeSitterTriadAmplitude

/-! # Three cosine excitations and their exact balanced physical coefficient -/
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
open Product (Word reference fill)
abbrev Modes := Word Position₂.h

theorem fill_inner {w v : Modes} (n : ℕ) (x y : Weyl.H₂)
    (hw : w.val n = Position₂.h.val) (hv : v.val n = Position₂.h.val) :
    ⟪Product.ket (fill w n x),Product.ket (fill v n y)⟫_ℂ =
      ⟪Product.ket w,Product.ket v⟫_ℂ * ⟪x,y⟫_ℂ := by
  have hw' : fill w n Position₂.h.val = w := hw ▸ Product.fill_self w n
  have hv' : fill v n Position₂.h.val = v := hv ▸ Product.fill_self v n
  rw [Product.inner_fill,hw',hv']

variable (g : Triad) (e : Catalog) (c t : ℝ)

def first (x : Weyl.H₂) := fill (reference Position₂.h) (g.i e) x
def second (x y : Weyl.H₂) := fill (g.first e x) (g.j e) y
def third (x y z : Weyl.H₂) := fill (g.second e x y) (g.l e) z

theorem first_j (x : Weyl.H₂) : (g.first e x).val (g.j e) = Position₂.h.val := by
  simp only [first,fill,if_neg (g.ij e).symm,reference]

theorem second_l (x y : Weyl.H₂) : (g.second e x y).val (g.l e) = Position₂.h.val := by
  simp only [second,first,fill,if_neg (g.jl e).symm,if_neg (g.il e).symm,reference]

theorem triple_inner (x y z r s w : Weyl.H₂) :
    ⟪Product.ket (g.third e x y z),Product.ket (g.third e r s w)⟫_ℂ =
      ⟪x,r⟫_ℂ * ⟪y,s⟫_ℂ * ⟪z,w⟫_ℂ := by
  rw [third,third,fill_inner _ _ _ (g.second_l e _ _) (g.second_l e _ _),
    second,second,fill_inner _ _ _ (g.first_j e _) (g.first_j e _),first,first,
    fill_inner _ _ _ rfl rfl,inner_self_eq_norm_sq_to_K,Product.reference_norm]
  simp

theorem pattern_word : word (g.pattern e) = g.third e
    (Circular.state (1,0)) (Circular.state (1,0)) (Circular.state (0,1)) := by
  apply Subtype.ext
  funext n
  change Circular.state (g.pattern e n) = _
  by_cases hi : n = g.i e
  · subst n
    simp [pattern_i,third,second,first,fill,g.ij e,g.il e]
  by_cases hj : n = g.j e
  · subst n
    simp [pattern_j,third,second,fill,g.jl e]
  by_cases hl : n = g.l e
  · subst n
    simp [pattern_l,third,fill]
  simp [pattern_at,active,hi,hj,hl,third,second,first,fill,reference]
  exact Circular.state_vacuum

def amplitude := amp c (siteK g.a) t * amp c (siteK g.b) t * amp c (siteK g.d) t

def readings (x y z : Weyl.H₂) : Space :=
  g.amplitude c t • prepare e c t (Product.ket (g.third e x y z))

def cosines : Space := g.readings e c t cosine cosine cosine

def factor : ℂ := ((Circular.a:ℂ) * Complex.I) * ((Circular.a:ℂ) * Complex.I) *
      (-(Circular.a:ℂ) * Complex.I)

theorem factor_eq : factor = (Circular.a:ℂ)^3 * Complex.I := by
  rw [factor]
  linear_combination -((Circular.a:ℂ)^3 * Complex.I) * Complex.I_sq

theorem coefficient : ⟪(g.excited e c t).val,g.cosines e c t⟫_ℂ =
    g.amplitude c t * factor := by
  rw [excited_val,cosines,readings,inner_smul_right,LinearIsometryEquiv.inner_map_map,
    Occupation.vector,pattern_word,triple_inner,plus_overlap,minus_overlap,factor]

theorem amplitude_norm : ‖g.amplitude c t‖ =
    sd c (siteK g.a) t * sd c (siteK g.b) t * sd c (siteK g.d) t := by
  rw [amplitude,norm_mul,norm_mul,amp_norm _ _ (siteK_pos _),amp_norm _ _ (siteK_pos _),
    amp_norm _ _ (siteK_pos _)]

theorem coefficient_norm : ‖⟪(g.excited e c t).val,g.cosines e c t⟫_ℂ‖ =
    sd c (siteK g.a) t * sd c (siteK g.b) t * sd c (siteK g.d) t / √8 := by
  rw [coefficient,norm_mul,amplitude_norm,factor,circular_norm,mul_one_div]

theorem coefficient_projected :
    ⟪g.excited e c t,(fixed e).orthogonalProjection (g.cosines e c t)⟫_ℂ =
      g.amplitude c t * factor := by
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left,coefficient]

#print axioms triple_inner
#print axioms pattern_word
#print axioms factor_eq
#print axioms coefficient
#print axioms coefficient_norm
#print axioms coefficient_projected
end Triad

end ADM.Quantum.HJ.Flow.DeSitter.Torus
