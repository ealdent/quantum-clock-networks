import GowdyWeylContinuity
import Mathlib.MeasureTheory.Integral.Prod

/-! # Two independent real Schrödinger coordinates

The product ket is a concrete L² function for planar Lebesgue measure.
Pointwise representatives obey the product formula almost everywhere.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000


abbrev H₂ := Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))
abbrev Unitary₂ := H₂ ≃ₗᵢ[ℂ] H₂

private theorem product_mem (x y : H) :
    MemLp (fun z : ℝ × ℝ => x z.1 * y z.2) 2 (volume.prod volume) := by
  have hm : StronglyMeasurable (fun z : ℝ × ℝ => x z.1 * y z.2) :=
    ((Lp.stronglyMeasurable x).comp_measurable measurable_fst).mul
    ((Lp.stronglyMeasurable y).comp_measurable measurable_snd)
  have hs (f : H) := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp only [norm_mul,mul_pow]
  exact (hs x).mul_prod (hs y)

def ket₂ (x y : H) : H₂ := (product_mem x y).toLp _

theorem ket₂_ae (x y : H) :
    ⇑(ket₂ x y) =ᵐ[volume.prod volume] fun z => x z.1 * y z.2 :=
  (product_mem x y).coeFn_toLp

theorem inner_ket₂ (x y u v : H) :
    ⟪ket₂ x y,ket₂ u v⟫_ℂ = ⟪x,u⟫_ℂ * ⟪y,v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [ket₂_ae x y,ket₂_ae u v] with z hz hw
  simp only [hz,hw,RCLike.inner_apply',map_mul]
  ring

theorem norm_ket₂ (x y : H) : ‖ket₂ x y‖ = ‖x‖ * ‖y‖ := by
  have e := inner_ket₂ x y x y
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at e
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  exact_mod_cast e

def vacuum₂ := ket₂ vacuum vacuum

theorem vacuum₂_norm : ‖vacuum₂‖ = 1 := by rw [vacuum₂,norm_ket₂,vacuum_norm,one_mul]

private theorem lift₁ {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    (fun z : ℝ × ℝ => f z.1) =ᵐ[volume.prod volume] fun z => g z.1 :=
  Measure.quasiMeasurePreserving_fst.ae_eq_comp h

private theorem lift₂ {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    (fun z : ℝ × ℝ => f z.2) =ᵐ[volume.prod volume] fun z => g z.2 :=
  Measure.quasiMeasurePreserving_snd.ae_eq_comp h

theorem ket₂_add_left (x u y : H) : ket₂ (x+u) y = ket₂ x y + ket₂ u y := by
  apply Lp.ext
  filter_upwards [ket₂_ae (x+u) y,lift₁ (Lp.coeFn_add x u),
    Lp.coeFn_add (ket₂ x y) (ket₂ u y),ket₂_ae x y,ket₂_ae u y] with z hz hx hh ha hb
  simp only [hz,hx,hh,Pi.add_apply,ha,hb,add_mul]

theorem ket₂_add_right (x y v : H) : ket₂ x (y+v) = ket₂ x y + ket₂ x v := by
  apply Lp.ext
  filter_upwards [ket₂_ae x (y+v),lift₂ (Lp.coeFn_add y v),
    Lp.coeFn_add (ket₂ x y) (ket₂ x v),ket₂_ae x y,ket₂_ae x v] with z hz hx hh ha hb
  simp only [hz,hx,hh,Pi.add_apply,ha,hb,mul_add]

theorem ket₂_smul_left (c : ℂ) (x y : H) : ket₂ (c • x) y = c • ket₂ x y := by
  apply Lp.ext
  filter_upwards [ket₂_ae (c • x) y,lift₁ (Lp.coeFn_smul c x),
    Lp.coeFn_smul c (ket₂ x y),ket₂_ae x y] with z hz hx hh ha
  simp only [hz,hx,hh,Pi.smul_apply,ha,smul_eq_mul,mul_assoc]

theorem ket₂_smul_right (c : ℂ) (x y : H) : ket₂ x (c • y) = c • ket₂ x y := by
  apply Lp.ext
  filter_upwards [ket₂_ae x (c • y),lift₂ (Lp.coeFn_smul c y),
    Lp.coeFn_smul c (ket₂ x y),ket₂_ae x y] with z hz hx hh ha
  simp only [hz,hx,hh,Pi.smul_apply,ha,smul_eq_mul]
  ring

def slot₁ (y : H) : H →L[ℂ] H₂ :=
  LinearMap.mkContinuous
    (⟨⟨(fun x => ket₂ x y),fun x u => ket₂_add_left x u y⟩,
      fun c x => ket₂_smul_left c x y⟩ : H →ₗ[ℂ] H₂) ‖y‖ (by
        intro x
        change ‖ket₂ x y‖ ≤ _
        rw [norm_ket₂,mul_comm])

def slot₂ (x : H) : H →L[ℂ] H₂ :=
  LinearMap.mkContinuous
    (⟨⟨ket₂ x,ket₂_add_right x⟩,fun c y => ket₂_smul_right c x y⟩ : H →ₗ[ℂ] H₂)
    ‖x‖ (by intro y; exact (norm_ket₂ x y).le)

theorem ket₂_sub_left (x u y : H) : ket₂ (x-u) y = ket₂ x y - ket₂ u y :=
  map_sub (slot₁ y) x u

theorem ket₂_sub_right (x y v : H) : ket₂ x (y-v) = ket₂ x y - ket₂ x v :=
  map_sub (slot₂ x) y v

theorem ket₂_tendsto {ι : Type*} {l : Filter ι} {x y : ι → H} {u v : H}
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) :
    Tendsto (fun i => ket₂ (x i) (y i)) l (𝓝 (ket₂ u v)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h0 := ((tendsto_iff_dist_tendsto_zero.mp hx).mul hy.norm).add
    ((tendsto_iff_dist_tendsto_zero.mp hy).const_mul ‖u‖)
  rw [zero_mul,mul_zero,add_zero] at h0
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h0
  apply (dist_triangle _ (ket₂ u (y i)) _).trans
  simp only [dist_eq_norm,← ket₂_sub_left,← ket₂_sub_right,norm_ket₂,le_refl]

#print axioms ket₂_ae
#print axioms inner_ket₂
#print axioms vacuum₂_norm
#print axioms ket₂_tendsto
end ADM.Gowdy.Weyl
