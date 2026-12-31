import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic

/- **An average over all outside times that prefers none.** `G` is the group of the outside times, for instance all real numbers. It can also have several directions. Every bounded list of numbers `f`, one for each time, gets an average. A shift of all times does not change it. Nothing is measured or integrated, so `f` can be as rough as one likes. -/
namespace Overall
open Filter Topology
open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G]

/-- The average over `n + 1` steps in each of the directions in the list. -/
noncomputable def walk (n : ℕ) : List G → (G → ℂ) → ℂ
  | [], f => f 0
  | s :: l, f => walk n l fun t => ((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (t + k • s)

theorem walk_add (n : ℕ) (l : List G) (f g : G → ℂ) : walk n l (fun t => f t + g t) = walk n l f + walk n l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons s l ih => simp only [walk, Finset.sum_add_distrib, mul_add, ih]

theorem walk_smul (n : ℕ) (l : List G) (c : ℂ) (f : G → ℂ) : walk n l (fun t => c * f t) = c * walk n l f := by
  induction l generalizing f with
  | nil => rfl
  | cons s l ih =>
    simp only [walk, ← Finset.mul_sum]
    rw [← ih]
    congr 1
    funext t
    ring

theorem walk_conj (n : ℕ) (l : List G) (f : G → ℂ) : walk n l (fun t => conj (f t)) = conj (walk n l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons s l ih =>
    simp only [walk, ← ih]
    congr 1
    funext t
    simp

theorem walk_one (n : ℕ) (l : List G) (c : ℂ) : walk n l (fun _ => c) = c := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    simp only [walk, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, inv_mul_cancel_left₀ this, ih]

theorem step_le {n : ℕ} {f : G → ℂ} {C : ℝ} (h : ∀ t, ‖f t‖ ≤ C) (s t : G) : ‖((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (t + k • s)‖ ≤ C := by
  have p : (0 : ℝ) < n + 1 := by positivity
  have e : ‖((n : ℂ) + 1)⁻¹‖ = ((n : ℝ) + 1)⁻¹ := by
    rw [norm_inv, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg p.le]
  have := norm_sum_le_of_le (Finset.range (n + 1)) fun k _ => h (t + k • s)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  push_cast at this
  rw [norm_mul, e, inv_mul_le_iff₀ p]
  exact this

theorem walk_le (n : ℕ) (l : List G) {f : G → ℂ} {C : ℝ} (h : ∀ t, ‖f t‖ ≤ C) : ‖walk n l f‖ ≤ C := by
  induction l generalizing f with
  | nil => exact h 0
  | cons s l ih => exact ih fun t => step_le h s t

theorem walk_pos (n : ℕ) (l : List G) {f : G → ℂ} (h : ∀ t, 0 ≤ (f t).re) : 0 ≤ (walk n l f).re := by
  induction l generalizing f with
  | nil => exact h 0
  | cons s l ih =>
    refine ih fun t => ?_
    rw [show ((n : ℂ) + 1)⁻¹ = (((n : ℝ) + 1)⁻¹ : ℝ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => h _)

/-- A shift in one of the directions of the list changes the average by little. -/
theorem walk_shift (n : ℕ) (l : List G) {s : G} (hs : s ∈ l) {f : G → ℂ} {C : ℝ} (h : ∀ t, ‖f t‖ ≤ C) : ‖walk n l (fun t => f (t + s)) - walk n l f‖ ≤ 2 * C / (n + 1) := by
  induction l generalizing f with
  | nil => simp at hs
  | cons r l ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · have e : walk n (s :: l) (fun t => f (t + s)) - walk n (s :: l) f = walk n l fun t => ((n : ℂ) + 1)⁻¹ * (f (t + (n + 1) • s) - f t) := by
        have : ∀ x y : ℂ, x - y = x + -1 * y := fun x y => by ring
        rw [this, walk, walk, ← walk_smul, ← walk_add]
        congr 1
        funext t
        have a : ∑ k ∈ Finset.range (n + 1), f (t + k • s + s) = ∑ k ∈ Finset.range (n + 1), f (t + (k + 1) • s) := Finset.sum_congr rfl fun k _ => by rw [succ_nsmul, add_assoc]
        have b := (Finset.sum_range_succ (fun k => f (t + k • s)) (n + 1)).symm.trans (Finset.sum_range_succ' (fun k => f (t + k • s)) (n + 1))
        rw [zero_nsmul, add_zero] at b
        simp only [a]
        linear_combination -((n : ℂ) + 1)⁻¹ * b
      rw [e]
      refine walk_le n l fun t => ?_
      have p : (0 : ℝ) < n + 1 := by positivity
      rw [norm_mul, norm_inv, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg p.le, inv_mul_eq_div]
      gcongr
      exact (norm_sub_le _ _).trans (by linarith [h t, h (t + (n + 1) • s)])
    · have := ih hs (f := fun t => ((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (t + k • r)) fun t => step_le h r t
      simp only [walk]
      simpa only [add_right_comm] using this

variable (G) in
open scoped Classical in
/-- More and more directions, and more and more steps. -/
noncomputable def far : Ultrafilter (Finset G × ℕ) := Ultrafilter.of atTop

/-- The average over all outside times. -/
noncomputable def overall (f : G → ℂ) : ℂ := limUnder (far G : Filter (Finset G × ℕ)) fun x => walk x.2 x.1.toList f

/-- `f` is bounded. -/
def Limited (f : G → ℂ) : Prop := ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C

theorem limit {f : G → ℂ} (h : Limited f) : Tendsto (fun x : Finset G × ℕ => walk x.2 x.1.toList f) (far G) (𝓝 (overall f)) := by
  obtain ⟨C, hC⟩ := h
  set w : Finset G × ℕ → ℂ := fun x => walk x.2 x.1.toList f with hw
  have m : ∀ x, w x ∈ Metric.closedBall (0 : ℂ) C := fun x => by simpa [hw] using walk_le x.2 x.1.toList hC
  clear_value w
  have k : Metric.closedBall (0 : ℂ) C ∈ (far G).map w := Ultrafilter.mem_map.mpr (Filter.univ_mem' m)
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds _ (le_principal_iff.mpr k)
  have hy' : Tendsto w (far G) (𝓝 y) := hy
  rw [overall, ← hw]
  exact tendsto_nhds_limUnder ⟨y, hy'⟩

theorem overall_add {f g : G → ℂ} (hf : Limited f) (hg : Limited g) : overall (fun t => f t + g t) = overall f + overall g := by
  refine tendsto_nhds_unique (limit ?_) (((limit hf).add (limit hg)).congr fun x => (walk_add _ _ _ _).symm)
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun t => norm_add_le_of_le (hC t) (hD t)⟩

theorem overall_smul (c : ℂ) {f : G → ℂ} (hf : Limited f) : overall (fun t => c * f t) = c * overall f := by
  refine tendsto_nhds_unique (limit ?_) (((limit hf).const_mul c).congr fun x => (walk_smul _ _ _ _).symm)
  obtain ⟨C, hC⟩ := hf
  exact ⟨‖c‖ * C, fun t => by rw [norm_mul]; gcongr; exact hC t⟩

theorem overall_conj {f : G → ℂ} (hf : Limited f) : overall (fun t => conj (f t)) = conj (overall f) := by
  refine tendsto_nhds_unique (limit ?_) (((Complex.continuous_conj.tendsto _).comp (limit hf)).congr fun x => (walk_conj _ _ _).symm)
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun t => by rw [Complex.norm_conj]; exact hC t⟩

/-- What is the same at all times is its own average. -/
theorem overall_const (c : ℂ) : overall (fun _ : G => c) = c :=
  tendsto_nhds_unique (limit ⟨‖c‖, fun _ => le_rfl⟩) (tendsto_const_nhds.congr fun _ => (walk_one _ _ _).symm)

theorem overall_pos {f : G → ℂ} (hf : Limited f) (h : ∀ t, 0 ≤ (f t).re) : 0 ≤ (overall f).re :=
  ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (limit hf)) fun x => walk_pos x.2 x.1.toList h

theorem overall_le {f : G → ℂ} {C : ℝ} (h : ∀ t, ‖f t‖ ≤ C) : ‖overall f‖ ≤ C :=
  le_of_tendsto' (limit ⟨C, h⟩).norm fun x => walk_le x.2 x.1.toList h

/-- **No outside time is preferred.** The average does not change if all times are shifted by `s`. -/
theorem overall_shift {f : G → ℂ} (hf : Limited f) (s : G) : overall (fun t => f (t + s)) = overall f := by
  obtain ⟨C, hC⟩ := hf
  have a := (limit (f := fun t => f (t + s)) ⟨C, fun t => hC _⟩).sub (limit ⟨C, hC⟩)
  classical
  have far_le : (far G : Filter (Finset G × ℕ)) ≤ atTop := by
    rw [far]
    convert Ultrafilter.of_le _
  have b : Tendsto (fun x : Finset G × ℕ => 2 * C / ((x.2 : ℝ) + 1)) (far G) (𝓝 0) := by
    refine Tendsto.mono_left ?_ far_le
    have : Tendsto (fun x : Finset G × ℕ => x.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    exact (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp this
  have c : ∀ᶠ x : Finset G × ℕ in (far G : Filter (Finset G × ℕ)), ‖walk x.2 x.1.toList (fun t => f (t + s)) - walk x.2 x.1.toList f‖ ≤ 2 * C / ((x.2 : ℝ) + 1) := by
    refine far_le ((eventually_ge_atTop (({s} : Finset G), 0)).mono fun x hx => ?_)
    exact walk_shift _ _ (Finset.mem_toList.mpr (hx.1 (Finset.mem_singleton_self s))) hC
  exact sub_eq_zero.mp (tendsto_nhds_unique a (squeeze_zero_norm' c b))

/-- **What turns has the average zero.** -/
theorem overall_turning {f : G → ℂ} (hf : Limited f) {s : G} {c : ℂ} (hc : c ≠ 1) (h : ∀ t, f (t + s) = c * f t) : overall f = 0 := by
  have := overall_shift hf s
  simp only [h] at this
  rw [overall_smul c hf] at this
  have : (c - 1) * overall f = 0 := by linear_combination this
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc)

/-- **Where an ordinary average exists, it is this one.** Suppose that the average of `f` over some number of equal steps is as near to `L` as one likes, whatever time one starts at. Then the average over all outside times is `L`. -/
theorem overall_even {f : G → ℂ} (hf : Limited f) {L : ℂ} (h : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (s : G), ∀ t, ‖((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (t + k • s) - L‖ ≤ ε) : overall f = L := by
  obtain ⟨C, hC⟩ := hf
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨n, s, hn⟩ := h ε hε
  have moved : ∀ k : ℕ, Limited fun t => f (t + k • s) := fun k => ⟨C, fun t => hC _⟩
  have sums : ∀ m : ℕ, Limited (fun t => ∑ k ∈ Finset.range m, f (t + k • s)) ∧ overall (fun t => ∑ k ∈ Finset.range m, f (t + k • s)) = m * overall f := fun m => by
    induction m with
    | zero => simpa using ⟨⟨0, fun t => by simp⟩, overall_const (G := G) 0⟩
    | succ m ih =>
      obtain ⟨⟨D, hD⟩, e⟩ := ih
      simp only [Finset.sum_range_succ]
      refine ⟨⟨D + C, fun t => norm_add_le_of_le (hD t) (hC _)⟩, ?_⟩
      rw [overall_add ⟨D, hD⟩ (moved m), e, overall_shift ⟨C, hC⟩]
      push_cast
      ring
  have n0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  obtain ⟨l, e⟩ := sums (n + 1)
  have a : overall (fun t => ((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (t + k • s)) = overall f := by
    rw [overall_smul _ l, e]
    push_cast
    rw [inv_mul_cancel_left₀ n0]
  have b : overall (fun t => (((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (t + k • s)) + -L) = overall f + -L := by
    rw [overall_add ⟨C, fun t => step_le hC s t⟩ ⟨‖-L‖, fun _ => le_rfl⟩, a, overall_const]
  rw [sub_eq_add_neg, ← b, zero_add]
  exact overall_le fun t => by rw [← sub_eq_add_neg]; exact hn t

#print axioms walk_add
#print axioms walk_smul
#print axioms walk_conj
#print axioms walk_one
#print axioms step_le
#print axioms walk_le
#print axioms walk_pos
#print axioms walk_shift
#print axioms limit
#print axioms overall_add
#print axioms overall_smul
#print axioms overall_conj
#print axioms overall_const
#print axioms overall_pos
#print axioms overall_le
#print axioms overall_shift
#print axioms overall_turning
#print axioms overall_even
end Overall
