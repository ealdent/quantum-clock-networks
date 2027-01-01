import TorusShortPair

/-! # The probability current of the ideal two-phase state -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open TorusRead (balanced)
variable {p q : ↥neutral} {w z : ℂ}

def current (κ : ℝ) (d y b : ↥neutral) :=
  2 * κ * (⟪d,b⟫_ℂ * conj ⟪d,y⟫_ℂ).im

theorem current_formula (κ L K : ℝ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ho : ⟪p,q⟫_ℂ = 0) (hw : ‖w‖ = 1) (r z : ℂ) :
    current κ (balanced p q r) (mix p q w (w*z)) (mix p q (w*L) (w*z*K)) =
      κ*(K-L)/2 * (conj r*z).im := by
  have he : w * conj w = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]; norm_num
  have hm : (w * (L:ℂ) + conj r * (w*z*(K:ℂ)))/2 * conj ((w + conj r*(w*z))/2) =
      ((L:ℂ) + conj r*z*(K:ℂ)) * conj (1 + conj r*z) / 4 := by
    calc
      _ = (w * conj w) * (((L:ℂ) + conj r*z*(K:ℂ)) * conj (1 + conj r*z) / 4) := by
          simp only [map_div₀,map_add,map_one,map_ofNat,map_mul,starRingEnd_self_apply]
          ring
      _ = _ := by rw [he,one_mul]
  rw [current,detect hp hq ho,detect hp hq ho,hm]
  generalize conj r * z = e
  simp [Complex.mul_im,Complex.mul_re,Complex.div_ofNat_im]
  ring

theorem current_bound (κ : ℝ) {B : ↥neutral →L[ℂ] ↥neutral} {d x y b : ↥neutral}
    (hd : ‖d‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {M ε : ℝ} (hM : ‖B‖ ≤ M) (he : ‖x-y‖ ≤ 2*ε) (hb : ‖B y - b‖ ≤ 2*ε) :
    |current κ d x (B x) - current κ d y b| ≤ (2 * |κ| * (4*M+2))*ε := by
  have hm := (norm_nonneg B).trans hM
  have ht : ‖⟪d,B x⟫_ℂ‖ ≤ M := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hd,one_mul]
    exact (B.le_opNorm _).trans (by rwa [hx,mul_one])
  have ht' : ‖⟪d,y⟫_ℂ‖ ≤ 1 :=
    (norm_inner_le_norm _ _).trans_eq (by rw [hd,hy,mul_one])
  have ha : ‖⟪d,B x-b⟫_ℂ‖ ≤ M*(2*ε)+2*ε := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hd,one_mul,← dist_eq_norm]
    refine (dist_triangle _ (B y) _).trans ?_
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact add_le_add ((B.le_opNorm _).trans (mul_le_mul hM he (norm_nonneg _) hm)) hb
  have hu : ‖⟪d,x-y⟫_ℂ‖ ≤ 2*ε :=
    (norm_inner_le_norm _ _).trans (by rwa [hd,one_mul])
  have hw : ⟪d,B x⟫_ℂ * conj ⟪d,x⟫_ℂ - ⟪d,b⟫_ℂ * conj ⟪d,y⟫_ℂ =
      ⟪d,B x⟫_ℂ * conj ⟪d,x-y⟫_ℂ + ⟪d,B x-b⟫_ℂ * conj ⟪d,y⟫_ℂ := by
    rw [inner_sub_right,inner_sub_right,map_sub]; ring
  rw [current,current,← mul_sub,← Complex.sub_im,hw,abs_mul,abs_mul,abs_of_pos zero_lt_two,
    mul_assoc (2 * |κ|)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    ((norm_add_le _ _).trans ?_)) (by positivity)
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  exact (add_le_add (mul_le_mul ht hu (norm_nonneg _) hm)
    ((mul_le_of_le_one_right (norm_nonneg _) ht').trans ha)).trans_eq (by ring)

#print axioms current_formula
#print axioms current_bound

end ADM.Quantum.TorusAtlas.Clip.Short
