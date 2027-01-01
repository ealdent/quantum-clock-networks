import SliceConeRegular

/-! # Matching the regularized coefficients with the physical tilt equation -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cone
open Pair
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r a b : ι → ℝ} {S T : Finset ι} {i j : ι}
  {s t M A B : ℝ}

theorem den_near (M : ℝ) : ∀ᶠ s in 𝓝 (1:ℝ), 0 < shiftDen M s := by
  have h : Continuous (shiftDen M) := by unfold shiftDen; fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (by simp [shiftDen] : 0 < shiftDen M 1))

theorem rad_near (M A B : ℝ) : ∀ᶠ s in 𝓝 (1:ℝ), 0 < rad M A B s := by
  filter_upwards [den_near (M-A),den_near (M-B)] with s hA hB
  unfold rad
  split <;> positivity

theorem sqrt_quad (hd : 0 < shiftDen M s) (hs : 0 < s) (h : 0 < rad M A B s) :
    Real.sqrt (quad A B (angle M s)) = left M A s * core M A B s / shiftDen M s := by
  rw [quad_eq hd.ne',Real.sqrt_div (mul_nonneg (sq_nonneg _) h.le),
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (left_pos M A hs).le,Real.sqrt_sq hd.le]
  rfl

theorem at_angle (M : ℝ) (r a b : ι → ℝ) (i : ι) (hr : r i ≠ 0) :
    ∀ᶠ s in 𝓝 (1:ℝ),
      speedU r a b M s i = shiftDen M s * freq r a b (angle M s) i ∧
      speedV r a b M s i = s^3 / shiftDen M s ^ 3 *
        (symbol r a b (angle M s) i / freq r a b (angle M s) i) ∧
      speedW r a b M s i = s^3 / shiftDen M s ^ 2 * symbol r a b (angle M s) i := by
  filter_upwards [den_near M,rad_near M (a i) (b i),Ioi_mem_nhds zero_lt_one]
    with s hd h hs
  have hl := left_pos M (a i) (show 0 < s from hs)
  have hc : 0 < core M (a i) (b i) s := Real.sqrt_pos.mpr h
  have hc2 : core M (a i) (b i) s ^ 2 = rad M (a i) (b i) s := Real.sq_sqrt h.le
  have hr₀ : right M (a i) s = s / left M (a i) s := by
    rw [eq_div_iff hl.ne',mul_comm,lr]
  unfold speedU speedV speedW symbol freq
  rw [sqrt_quad hd hs h,quad_eq hd.ne',← hc2,hr₀]
  refine ⟨?_,?_,?_⟩ <;> field_simp
theorem weight_eq_smul {u v : ι → ℝ} (S : Finset ι) (P : ι → Op E) (c : ℝ)
    (he : ∀ i, u i = c * v i) :
    weighted S P u = (c : ℂ) • weighted S P v := by
  rw [weighted,weighted,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [he,Complex.ofReal_mul,smul_smul]

variable [Fintype ι]

theorem LocalLaw.regular (h : LocalLaw S P r a b) (hr : ∀ i, r i ≠ 0) (M : ℝ) :
    ∀ᶠ s in 𝓝 (1:ℝ), weighted S P (speedU r a b M s) * weighted S P (speedV r a b M s) =
      weighted S P (speedW r a b M s) := by
  filter_upwards [(angle_tendsto M).eventually h,den_near M,
    eventually_all.mpr (fun i => at_angle M r a b i (hr i))] with s he hd hs
  have h₁ := weight_eq_smul (u:=speedU r a b M s) (v:=freq r a b (angle M s))
    S P (shiftDen M s) (fun i => (hs i).1)
  have h₂ := weight_eq_smul (u:=speedV r a b M s)
    (v:=fun i => symbol r a b (angle M s) i / freq r a b (angle M s) i)
    S P (s^3 / shiftDen M s ^ 3) (fun i => (hs i).2.1)
  have h₃ := weight_eq_smul (u:=speedW r a b M s) (v:=symbol r a b (angle M s))
    S P (s^3 / shiftDen M s ^ 2) (fun i => (hs i).2.2)
  rw [h₁,h₂,h₃,smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,he]
  rw [show shiftDen M s * (s^3 / shiftDen M s ^ 3) = s^3 / shiftDen M s ^ 2 by
    field_simp]

#print axioms den_near
#print axioms rad_near
#print axioms sqrt_quad
#print axioms at_angle
#print axioms weight_eq_smul
#print axioms LocalLaw.regular

end Cone

end ADM.Slice
