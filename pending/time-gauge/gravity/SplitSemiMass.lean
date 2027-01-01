import SplitMomentBase

/-! # Polynomial coefficient mass for unrestricted stencil expressions -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open Cost
variable {κ : Type}

/-- The largest number of differences multiplied in any expanded term.
Moves and smooth coefficients incur no growth. -/
def diffWeight : Form κ → ℕ
  | .coeff _ | .field _ => 0
  | .add p q | .sub p q => max (diffWeight p) (diffWeight q)
  | .mul p q => diffWeight p + diffWeight q
  | .step (.move _) p => diffWeight p
  | .step (.diff _ _ _) p | .step (.edge _ _ _) p => diffWeight p + 1

private theorem add_bound {a b C D t : ℝ} {u v : ℕ}
    (hC : 0 < C) (hD : 0 < D) (ht : 1 ≤ t) (ha : a ≤ C * t^u) (hb : b ≤ D * t^v) :
    a + b ≤ (C+D) * t ^ max u v := by
  rw [add_mul]
  exact add_le_add (ha.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (le_max_left _ _)) hC.le)) (hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (le_max_right _ _)) hD.le))

private theorem signed_diff (a : Radius) (i : Axis) (b : Bool) (n : ℕ) (s : Site n) (p : Form κ) :
    mass (expand n (.step (.diff i a b) p) s) =
    (2*a.h n)⁻¹ * (mass (expand n p (s + rot n (arm i a n))) +
      mass (expand n p (s + rot n (-arm i a n)))) := by
  have hh := a.h_pos n
  cases b <;> simp only [expand,spread,Bool.false_eq_true,↓reduceIte,mass_scale,mass_plus,
    abs_neg,abs_one,one_mul,abs_of_pos (show 0 < (2*a.h n)⁻¹ by positivity)]

private theorem signed_edge (i : Axis) (b d : Bool) (n : ℕ) (s : Site n) (p : Form κ) :
    mass (expand n (.step (.edge i b d) p) s) =
    (mesh n)⁻¹ * (mass (expand n p (s + rot n (edgeStep n i b))) + mass (expand n p s)) := by
  cases b <;> cases d <;> simp [expand,spread,mass_scale,mass_plus,abs_of_pos (mesh_pos n)]

/-- Uniform in the grid and site, without an upper bound on the step count. -/
theorem mass_expand_bound (e : Form κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (s : Site n), mass (expand n e s) ≤ C * ((n+1:ℕ):ℝ)^diffWeight e := by
  induction e with
  | coeff f =>
    obtain ⟨C,hC,h⟩ := Moment.sample_bound f
    exact ⟨C,hC,fun n s => by simpa only [expand,mass_atom,diffWeight,pow_zero,mul_one] using h n s⟩
  | field i => exact ⟨1,one_pos,by intros; simp [expand,diffWeight]⟩
  | add p q hp hq | sub p q hp hq =>
    obtain ⟨C,hC,h⟩ := hp
    obtain ⟨D,hD,k⟩ := hq
    refine ⟨C+D,add_pos hC hD,fun n s => ?_⟩
    have ht : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    simpa only [expand,mass_plus,mass_scale,abs_neg,abs_one,one_mul,diffWeight] using
      add_bound hC hD ht (h n s) (k n s)
  | mul p q hp hq =>
    obtain ⟨C,hC,h⟩ := hp
    obtain ⟨D,hD,k⟩ := hq
    refine ⟨C*D,mul_pos hC hD,fun n s => ?_⟩
    rw [expand,mass_prod,diffWeight,pow_add,mul_mul_mul_comm C D]
    exact mul_le_mul (h n s) (k n s) (mass_nonneg _) (by positivity)
  | step o p hp =>
    obtain ⟨C,hC,h⟩ := hp
    cases o with
    | move u =>
      refine ⟨C,hC,fun n s => ?_⟩
      rw [expand,spread,diffWeight]
      exact h n _
    | diff i a b =>
      refine ⟨(4*Real.pi)⁻¹ * (C+C),by positivity,fun n s => ?_⟩
      rw [signed_diff,diffWeight]
      refine (mul_le_mul (difference_scale a n) (add_le_add (h n _) (h n _))
        (add_nonneg (mass_nonneg _) (mass_nonneg _)) (by positivity)).trans_eq ?_
      rw [pow_succ]
      ring
    | edge i b d =>
      refine ⟨(2 * Real.pi)⁻¹ * (C+C), by positivity, fun n s => ?_⟩
      rw [signed_edge,diffWeight]
      refine (mul_le_mul_of_nonneg_left (add_le_add (h n _) (h n s))
        (inv_nonneg.mpr (mesh_pos n).le)).trans_eq ?_
      rw [pow_succ,mesh,inv_div]
      ring

theorem mass_grid_all (e : Form κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, mass (grid n e) ≤ C * ((n+1:ℕ):ℝ)^diffWeight e := by
  obtain ⟨C,hC,h⟩ := mass_expand_bound e
  refine ⟨C,hC,fun n => ?_⟩
  rw [grid,mass_scale,abs_of_pos (inv_pos.mpr (count_pos n)),mass_collect]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun s _ => h n s))
    (inv_nonneg.mpr (count_pos n).le)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,card_site,inv_mul_cancel_left₀ (count_pos n).ne']

theorem mass_grid_bound (e : Form κ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, mass (grid (W.index j) e) ≤ ((j:ℝ)+1)^d := by
  obtain ⟨C,hC,h⟩ := mass_grid_all e
  refine ⟨diffWeight e + 1,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C * 21^diffWeight e))] with j hj
  have he : ((W.index j+1:ℕ):ℝ) ≤ 21 * ((j:ℝ)+1) := by
    unfold W.index
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  refine (h _).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) he (diffWeight e)) hC.le).trans ?_)
  rw [mul_pow,←mul_assoc,pow_succ']
  exact mul_le_mul_of_nonneg_right (hj.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)

theorem restrict_bound [Finite κ] (q : κ × Bool → R) :
    ∀ᶠ j : ℕ in atTop, ∀ a, |restrict (W.index j) q a| ≤ (j:ℝ)+1 := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ b : κ × Bool, ∀ s : Site (W.index j),
      |sample (W.index j) (q b) s| ≤ (j:ℝ)+1 := by
    apply eventually_all.mpr
    intro b
    obtain ⟨C,_,hC⟩ := Moment.sample_bound (q b)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with j hj
    exact fun s => (hC _ s).trans (hj.trans (le_add_of_nonneg_right zero_le_one))
  exact h.mono fun _ hj a => hj a.2 a.1

#print axioms diffWeight
#print axioms mass_expand_bound
#print axioms mass_grid_all
#print axioms mass_grid_bound
#print axioms restrict_bound
end ADM.Split.Semi
