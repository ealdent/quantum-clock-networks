import TorusChoiceMatrix

/-! # Cutoff-independent suppression on low-lying physical vectors -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Choice
open TorusSpace Wheeler Filter Set MeasureTheory
open LatticeCharge (Site)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit vacuum vacuum_unit End)
open scoped Topology ContDiff Real InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


theorem response_norm (a : ℝ) (i : Fin 5) (x : neutral) :
    ‖perturb b ρ a i x‖^2 ≤ (⟪x,perturb b ρ a i x⟫_ℂ).re := by
  let P := perturb b ρ a i
  have h : 0 ≤ (⟪x - P x,P (x - P x)⟫_ℂ).re := (perturb_order b ρ a i _).1
  have hs : ⟪x,P (P x)⟫_ℂ = ⟪P x,P x⟫_ℂ :=
    ((perturb_hermitian b ρ a i).isSymmetric x (P x)).symm
  have hx : (⟪P x,P (P x)⟫_ℂ).re ≤ ‖P x‖^2 := (perturb_order b ρ a i _).2
  have hr : (⟪P x,P x⟫_ℂ).re = ‖P x‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖P x‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hs] at h
  simp only [Complex.sub_re,hr] at h
  change ‖P x‖^2 ≤ (⟪x,P x⟫_ℂ).re
  linarith

/-- Controls the full image of each input, including transitions to arbitrary high occupations. -/
theorem response_tail (ha : 0 < a) (i : Fin 5) (j : Bool) :
    ‖perturb b ρ a i (low i j)‖^2 ≤ tail b ρ a :=
  (response_norm b ρ a i _).trans ((Complex.re_le_norm _).trans
    (perturb_small b ρ ha i j j))

def cost (a : ℝ) := a^2 * ρ.val^2 / 2

theorem cost_pos (ha : 0 < a) : 0 < cost ρ a :=
  div_pos (mul_pos (pow_pos ha _) (pow_pos ρ.property _)) zero_lt_two

theorem tail_power (ha : 0 < a) (n : ℕ) :
    tail b ρ a ≤ (8 * n.factorial / cost ρ a ^ n) * b.hbar ^ n := by
  have hd := b.hbar_pos
  have he := cost_pos ρ ha
  have h := Real.pow_div_factorial_le_exp _ (div_pos he hd).le n
  rw [tail,show -(a^2 * ρ.val^2) / (2*b.hbar) = -(cost ρ a / b.hbar) by
    rw [cost]; ring,Real.exp_neg]
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc
    _ ≤ 8 * (((cost ρ a / b.hbar)^n / (n.factorial : ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h) (by norm_num)
    _ = _ := by rw [div_pow]; field_simp

/-- No constraint on the other widths as the unit tends to zero. -/
theorem tail_flat (ha : 0 < a) (n : ℕ) {α : Type} {l : Filter α}
    (F : α → ScaleTT.Frame) (hd : Tendsto (fun j => (F j).hbar) l (𝓝 0)) :
    Tendsto (fun j => tail (F j) ρ a / (F j).hbar ^ n) l (𝓝 0) := by
  let C : ℝ := 8 * (n+1).factorial / cost ρ a ^ (n+1)
  have ht : Tendsto (fun j => C * (F j).hbar) l (𝓝 0) := by
    simpa using hd.const_mul C
  refine squeeze_zero (fun j => div_nonneg (by unfold tail; positivity)
    (pow_pos (F j).hbar_pos _).le) (fun j => ?_) ht
  rw [div_le_iff₀ (pow_pos (F j).hbar_pos _)]
  refine (tail_power (F j) ρ ha (n+1)).trans_eq ?_
  change C * (F j).hbar ^ (n+1) = _
  ring

#print axioms tail_flat
#print axioms response_norm
#print axioms response_tail
#print axioms tail_power

end ADM.Quantum.TorusAtlas.Clip.Choice
