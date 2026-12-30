import ModularTime.GowAnnihilation

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Input
variable {w : Probe E} (x : Input w)
open Complex (I)

theorem differential_bound (r b u : ℝ) :
    ‖2*r*x.change u + u*x.χ u‖ ≤ 2*‖x.residual r b‖ := by
  rw [← x.equation r b u]
  refine (norm_sub_le _ _).trans ?_
  have a := norm_inner_le_norm (𝕜:=ℂ) (w.U (-u) x.ψ) (x.residual r b)
  have d := norm_inner_le_norm (𝕜:=ℂ) (x.residual r b) (w.U u x.ψ)
  rw [(w.U (-u)).norm_map,x.unit,one_mul] at a
  rw [(w.U u).norm_map,x.unit,mul_one] at d
  linarith

def damp (r u : ℝ) := Real.exp ((u^2-1)/(4*r))
def profile (r u : ℝ) := (damp r u:ℂ)*x.χ u
def profileSlope (r u : ℝ) :=
  (damp r u:ℂ)/(2*r)*(2*r*x.change u+u*x.χ u)

theorem damp_bound {r u : ℝ} (p : 0 < r) (h : u ∈ Icc (0:ℝ) 1) :
    |damp r u| ≤ 1 := by
  have b := h.1
  have c := h.2
  unfold damp
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

theorem profile_deriv {r : ℝ} (p : 0 < r) (u : ℝ) :
    HasDerivAt (x.profile r) (x.profileSlope r u) u := by
  have i := (((hasDerivAt_id' u).fun_pow 2).sub_const 1).div_const (4*r)
  have v : HasDerivAt (damp r) (damp r u*(u/(2*r))) u := by
    convert i.exp using 1
    norm_num [damp]
    field_simp
    ring
  convert v.ofReal_comp.fun_mul (x.dχ u) using 1
  have h : (r:ℂ)≠0 := by exact_mod_cast p.ne'
  unfold profileSlope
  push_cast
  field_simp
  ring

theorem profile_bound {r : ℝ} (p : 0 < r) (b : ℝ) (u : ℝ) (h : u ∈ Icc (0:ℝ) 1) :
    ‖x.profileSlope r u‖ ≤ ‖x.residual r b‖/r := by
  unfold profileSlope
  rw [norm_mul,norm_div,Complex.norm_real,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos p,show ‖(2:ℂ)‖=2 by norm_num]
  have d := div_le_div_of_nonneg_right (damp_bound p h)
    (show 0 ≤ 2*r by positivity)
  exact (mul_le_mul d (x.differential_bound r b u) (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp)

theorem distance {r : ℝ} (p : 0 < r) (b : ℝ) :
    ‖x.χ 1-(Real.exp (-1/(4*r)):ℂ)‖ ≤ ‖x.residual r b‖/r := by
  have d := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (x.profile_deriv p u).hasDerivWithinAt)
    (x.profile_bound p b) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [profile,damp,x.χ_zero] using d

theorem characteristic {r : ℝ} (p : 0 < r) (b : ℝ) :
    ‖x.χ 1-(Real.exp (-1/(4*r)):ℂ)‖^2 ≤ x.noise r b/(2*r) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (x.distance p b) 2).trans_eq ?_
  rw [div_pow,x.residual_sq p]
  field_simp
end Input
end ModularTime.Gowdy

