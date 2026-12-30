import ModularTime.Ladder

/-! Combining the fixed-spectrum optimum with the geometric separation
forced by a common modular period. All formulas below are homogeneous
in the sector mass. -/
namespace ModularTime
open Finset
noncomputable section
variable {I : Type*} [Fintype I] {n : ℕ}

def weight (a : Fin n → I → ℝ) := ∑ i, mass (fun j => a j i)
def defect (a : Fin n → I → ℝ) (r : ℝ) (e : I → Equiv.Perm (Fin n)) :=
  ∑ i, residual (fun j => a (e i j) i) (teeth n r)
def limitGain (n : ℕ) (r : ℝ) := (∑ j, teeth n r j)^2 / mass (teeth n r)

theorem limit_pos (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) : 0 < limitGain n r := by
  have p : 0 < ∑ j, teeth n r j := by
    refine sum_pos' (fun _ _ => pow_nonneg hr _) ⟨⟨0,hn⟩,mem_univ _,?_⟩
    simp [teeth]
  exact div_pos (sq_pos_of_pos p) (mass_teeth hn r)

theorem stability (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1)
    (a : Fin n → I → ℝ) (nonneg : ∀ j i, 0 ≤ a j i)
    (e : I → Equiv.Perm (Fin n)) (h : ∀ i, Spaced (fun j => a j i) r (e i)) :
    aligned a ≤ limitGain n r * (weight a - defect a r e) := by
  unfold aligned limitGain weight defect
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (mass_teeth hn r)).mpr
    (spaced_bound hn hr h1 (fun j => nonneg j i) (h i))

variable [LinearOrder I]

theorem ceiling (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1)
    (a : Fin n → I → ℝ) (nonneg : ∀ j i, 0 ≤ a j i) (ordered : ∀ j, Antitone (a j))
    (e : I → Equiv.Perm (Fin n)) (h : ∀ i, Spaced (fun j => a j i) r (e i))
    {X Y : Block (Fin n) I} (hx : Seed X) (hy : Seed Y) :
    gain a X Y ≤ limitGain n r * weight a := by
  apply (upper a nonneg ordered hx hy).trans
  apply (stability hn hr h1 a nonneg e h).trans
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sum_nonneg fun _ _ =>
    residual_nonneg _ _)) (limit_pos hn hr).le

theorem rigid (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1)
    (a : Fin n → I → ℝ) (nonneg : ∀ j i, 0 ≤ a j i) (ordered : ∀ j, Antitone (a j))
    (e : I → Equiv.Perm (Fin n)) (h : ∀ i, Spaced (fun j => a j i) r (e i))
    {X Y : Block (Fin n) I} (hx : Seed X) (hy : Seed Y)
    (eq : gain a X Y = limitGain n r * weight a) :
    ∀ i, ∃ c : ℝ, ∀ j, a (e i j) i = c * teeth n r j := by
  have t := (upper a nonneg ordered hx hy).trans (stability hn hr h1 a nonneg e h)
  rw [eq] at t
  have u := le_of_mul_le_mul_left t (limit_pos hn hr)
  have hd : defect a r e = 0 :=
    le_antisymm (by linarith only [u]) (sum_nonneg fun _ _ => residual_nonneg _ _)
  intro i
  have hh := (sum_eq_zero_iff_of_nonneg (fun k _ =>
    residual_nonneg (fun j => a (e k j) k) (teeth n r))).mp hd i (mem_univ i)
  exact ⟨_, factor hh⟩

theorem geometric_gain (hn : 0 < n) (r : ℝ) (c : I → ℝ) :
    let a : Fin n → I → ℝ := fun j i => c i * teeth n r j
    gain a (matchRank (Fin n) I) (matchRank (Fin n) I) = limitGain n r * weight a := by
  intro a
  rw [attain]
  unfold aligned weight limitGain
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have p := (mass_teeth hn r).ne'
  have m : mass (fun j => a j i) = c i ^ 2 * mass (teeth n r) := by
    simp only [mass, a, mul_pow, mul_sum]
  rw [m]
  simp only [a, ← mul_sum, mul_pow]
  rw [div_mul_eq_mul_div, eq_div_iff p]
  ring

end
end ModularTime
