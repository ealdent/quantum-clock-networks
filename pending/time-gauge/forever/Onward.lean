import Throng
import Carries
import Rooted
import Radix
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/- Waves that come in at a fixed shortest wavelength, for all later sizes. Their number grows
   like the volume s², and the energy of each one, relative to the background, falls like
   1/s². So the sum of the energies over all entries has no bound. This file has the
   waves, the matter, their energy and how it changes. -/
namespace Onward
open Filter Topology Complex Bracket Comoving Pairs Throng ContinuousLinearMap

/-- The state has a growing part, which is `true`, and a shrinking part. Its time runs backwards. -/
def sign : Bool → ℝ
  | true => 1
  | false => -1

theorem sign_abs (σ : Bool) : |sign σ| = 1 := by cases σ <;> simp [sign]
theorem sign_sq (σ : Bool) : sign σ * sign σ = 1 := by cases σ <;> simp [sign]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The waves and the matter.** H is the energy of the matter and k the pace of the expansion. Up to
    the size s at most ν s² waves have come in. The operator d σ j takes wave j back to its quiet
    state in the part σ. The number δ σ j says how fast the wave leaves this state, z σ j is the energy that it
    has above it, and δ' and z' are their rates of change. -/
structure Sky (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  k : ℝ
  ν : ℝ
  r : ℝ
  e₁ : ℝ
  e₂ : ℝ
  ε₁ : ℝ
  ε₂ : ℝ
  s₀ : ℝ
  H : F →L[ℂ] F
  d : Bool → ℕ → ℝ → F →L[ℂ] F
  δ : Bool → ℕ → ℝ → ℂ
  δ' : Bool → ℕ → ℝ → ℂ
  z : Bool → ℕ → ℝ → ℝ
  z' : Bool → ℕ → ℝ → ℝ
  u : ℕ → ℝ → ℝ
  v : ℕ → ℝ → ℝ

namespace Sky
variable (W : Sky F)

/-- The number of waves that have come in. -/
noncomputable def count (s : ℝ) : ℕ := ⌈W.ν * s ^ 2⌉₊
/-- The energy of one wave, relative to the background, without its mean in the quiet state. -/
noncomputable def w (σ : Bool) (j : ℕ) (s : ℝ) : F →L[ℂ] F := wave (W.d σ j s) (W.δ σ j s) (W.z σ j s)
noncomputable def w' (σ : Bool) (j : ℕ) (s : ℝ) : F →L[ℂ] F := wave (W.d σ j s) (W.δ' σ j s) (W.z' σ j s)
/-- The energy of all waves. -/
noncomputable def K (s : ℝ) : F →L[ℂ] F := ∑ j ∈ Finset.range (W.count s), W.w true j s
noncomputable def K' (s : ℝ) : F →L[ℂ] F := ∑ j ∈ Finset.range (W.count s), W.w' true j s
/-- The energy of the waves together with that of the matter. -/
noncomputable def Q (s : ℝ) : F →L[ℂ] F := W.K s + ((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H
noncomputable def Q' (s : ℝ) : F →L[ℂ] F := W.K' s + ((-2 / (W.k ^ 2 * s ^ 3) : ℝ) : ℂ) • W.H
/-- The rate at which the part σ turns. -/
noncomputable def pace (σ : Bool) (s : ℝ) : ℝ := sign σ * (W.k * s)

/-- **What is assumed.** Every wave has two levels, moves with Schrödinger's equation, does nothing to other
    waves or to the matter, and is absent until it comes in. The energy of one wave is at most
    of the size e/s², and that of all waves together at most of the size ε. -/
structure Holds : Prop where
  s0 : 0 < W.s₀
  k0 : 0 < W.k
  ν0 : 0 < W.ν
  r0 : 0 < W.r
  along : ∀ σ j, Along (W.d σ j) W.Q (W.pace σ) W.s₀
  two : ∀ σ s, W.s₀ ≤ s → Two fun j => W.d σ j s
  same : ∀ j s, W.s₀ ≤ s → W.w false j s = W.w true j s
  self : star W.H = W.H
  matter : ∀ σ j s, W.s₀ ≤ s → Commute W.H (W.d σ j s)
  rate₁ : ∀ σ j s, W.s₀ ≤ s → HasDerivWithinAt (W.δ σ j) (W.δ' σ j s) (Set.Ici W.s₀) s
  rate₂ : ∀ σ j s, W.s₀ ≤ s → HasDerivWithinAt (W.z σ j) (W.z' σ j s) (Set.Ici W.s₀) s
  size₁ : ∀ σ j s, W.s₀ ≤ s → ‖W.δ σ j s‖ ≤ W.u j s
  size₂ : ∀ σ j s, W.s₀ ≤ s → |W.z σ j s| ≤ W.v j s
  size₁' : ∀ σ j s, W.s₀ ≤ s → ‖W.δ' σ j s‖ ≤ W.r / s * W.u j s
  size₂' : ∀ σ j s, W.s₀ ≤ s → |W.z' σ j s| ≤ W.r / s * W.v j s
  each₁ : ∀ j s, W.s₀ ≤ s → W.u j s ≤ W.e₁ / s ^ 2
  each₂ : ∀ j s, W.s₀ ≤ s → W.v j s ≤ W.e₂ / s ^ 2
  all₁ : ∀ m s, W.s₀ ≤ s → ∑ j ∈ Finset.range m, W.u j s ≤ W.ε₁
  all₂ : ∀ m s, W.s₀ ≤ s → ∑ j ∈ Finset.range m, W.v j s ≤ W.ε₂
  late : ∀ (j : ℕ) (s : ℝ), W.s₀ ≤ s → W.ν * s ^ 2 ≤ j → W.u j s = 0 ∧ W.v j s = 0
  small : 2 * W.ε₁ + W.ε₂ + 1 / (W.k * W.s₀) ^ 2 * ‖W.H‖ ≤ 1 / 2
end Sky

theorem wave_star (d : F →L[ℂ] F) (δ : ℂ) (z : ℝ) : star (wave d δ z) = wave d δ z := by
  unfold wave
  rw [star_add, star_add, star_smul, star_smul, star_smul, star_star, star_mul, star_star]
  have h1 : star (starRingEnd ℂ δ) = δ := by change starRingEnd ℂ _ = _; exact conj_conj δ
  have h2 : star (z : ℂ) = z := conj_ofReal z
  have h3 : star δ = starRingEnd ℂ δ := rfl
  rw [h1, h2, h3]; abel

theorem wave_zero (d : F →L[ℂ] F) : wave d 0 0 = 0 := by simp [wave]

/-- **The energy of a wave changes only through its two numbers.** What the motion of the wave itself
    does to it cancels. -/
theorem wave_rate {d Q : ℝ → F →L[ℂ] F} {ω : ℝ → ℝ} {δ : ℝ → ℂ} {z : ℝ → ℝ} {δ' : ℂ} {z' s₀ s : ℝ} (a : Along d Q ω s₀) (sa : ∀ s, s₀ ≤ s → star (Q s) = Q s)
    (hs : s₀ ≤ s) (h1 : HasDerivWithinAt δ δ' (Set.Ici s₀) s) (h2 : HasDerivWithinAt z z' (Set.Ici s₀) s) (c : Commute (wave (d s) (δ s) (z s)) (Q s)) :
    HasDerivWithinAt (fun s => wave (d s) (δ s) (z s)) (wave (d s) δ' z') (Set.Ici s₀) s := by
  have b := Carries.star a sa
  have n := Carries.mul b a
  have h1' : HasDerivWithinAt (fun s => starRingEnd ℂ (δ s)) (starRingEnd ℂ δ') (Set.Ici s₀) s :=
    (conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivWithinAt s h1
  have h2' : HasDerivWithinAt (fun s => (z s : ℂ)) (z' : ℂ) (Set.Ici s₀) s := (ofRealCLM.hasFDerivAt).comp_hasDerivWithinAt s h2
  refine (((h1.smul (a.rate s hs)).add (h1'.smul (b.rate s hs))).add (h2'.smul (n.rate s hs))).congr_deriv ?_
  have e : δ s • br (d s) (Q s) + (starRingEnd ℂ (δ s)) • br (star (d s)) (Q s) + (z s : ℂ) • br (star (d s) * d s) (Q s) = 0 := by
    have : br (wave (d s) (δ s) (z s)) (Q s) = 0 := Rooted.br_zero.mpr c
    rw [← this]; unfold br wave
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  calc _ = wave (d s) δ' z' + (I * ω s / 2) • (δ s • br (d s) (Q s) + (starRingEnd ℂ (δ s)) • br (star (d s)) (Q s) + (z s : ℂ) • br (star (d s) * d s) (Q s)) := by unfold wave; module
    _ = _ := by rw [e, smul_zero, add_zero]

namespace Sky.Holds
variable {W : Sky F} (h : W.Holds)
include h

theorem u0 (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : 0 ≤ W.u j s := (norm_nonneg _).trans (h.size₁ true j s hs)
theorem v0 (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : 0 ≤ W.v j s := (abs_nonneg _).trans (h.size₂ true j s hs)
theorem ε0₁ : 0 ≤ W.ε₁ := by simpa using h.all₁ 0 W.s₀ le_rfl
theorem ε0₂ : 0 ≤ W.ε₂ := by simpa using h.all₂ 0 W.s₀ le_rfl
theorem pos {s : ℝ} (hs : W.s₀ ≤ s) : 0 < s := h.s0.trans_le hs
theorem e0₁ : 0 ≤ W.e₁ := by
  have p := h.s0
  have := mul_nonneg ((h.u0 0 le_rfl).trans (h.each₁ 0 W.s₀ le_rfl)) (sq_nonneg W.s₀)
  rwa [div_mul_cancel₀ _ (by positivity)] at this
theorem e0₂ : 0 ≤ W.e₂ := by
  have p := h.s0
  have := mul_nonneg ((h.v0 0 le_rfl).trans (h.each₂ 0 W.s₀ le_rfl)) (sq_nonneg W.s₀)
  rwa [div_mul_cancel₀ _ (by positivity)] at this

theorem out {σ : Bool} {j : ℕ} {s : ℝ} (hs : W.s₀ ≤ s) (l : W.ν * s ^ 2 ≤ j) : W.w σ j s = 0 ∧ W.w' σ j s = 0 := by
  obtain ⟨u, v⟩ := h.late j s hs l
  have a1 := h.size₁ σ j s hs
  have a2 := h.size₂ σ j s hs
  have a3 := h.size₁' σ j s hs
  have a4 := h.size₂' σ j s hs
  rw [u] at a1; rw [v] at a2; rw [u, mul_zero] at a3; rw [v, mul_zero] at a4
  have b1 := norm_le_zero_iff.mp a1
  have b2 := abs_nonpos_iff.mp a2
  have b3 := norm_le_zero_iff.mp a3
  have b4 := abs_nonpos_iff.mp a4
  unfold Sky.w Sky.w'
  rw [b1, b2, b3, b4]; exact ⟨wave_zero _, wave_zero _⟩


theorem count_mono {s t : ℝ} (hs : W.s₀ ≤ s) (st : s ≤ t) : W.count s ≤ W.count t := by
  have := h.pos hs; have := h.ν0
  exact Nat.ceil_mono (by gcongr)

/-- The energy of all waves, with any number of waves that have not come in. -/
theorem K_is (σ : Bool) {s : ℝ} (hs : W.s₀ ≤ s) {m : ℕ} (hm : W.count s ≤ m) : W.K s = ∑ j ∈ Finset.range m, W.w σ j s := by
  have e : ∑ j ∈ Finset.range m, W.w σ j s = ∑ j ∈ Finset.range m, W.w true j s := Finset.sum_congr rfl fun j _ => by
    cases σ
    · exact h.same j s hs
    · rfl
  rw [e]
  refine Finset.sum_subset (Finset.range_subset_range.mpr hm) fun j _ hj => (h.out hs ?_).1
  exact (Nat.le_ceil _).trans (by exact_mod_cast (not_lt.mp fun x => hj (Finset.mem_range.mpr x)))

theorem Q_star (s : ℝ) : star (W.Q s) = W.Q s := by
  unfold Sky.Q Sky.K
  rw [star_add, star_smul, h.self, star_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => wave_star _ _ _
  · congr 1; exact conj_ofReal _

/-- What is made of the waves alone commutes with the matter. -/
theorem apart (σ : Bool) (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : Commute W.H (W.d σ j s) ∧ Commute W.H (star (W.d σ j s)) := by
  refine ⟨h.matter σ j s hs, ?_⟩
  have := (h.matter σ j s hs).star_star
  rwa [h.self] at this

theorem H_w (σ : Bool) (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : Commute W.H (W.w σ j s) ∧ Commute W.H (W.w' σ j s) :=
  ⟨with_wave (h.apart σ j hs).1 (h.apart σ j hs).2 _ _, with_wave (h.apart σ j hs).1 (h.apart σ j hs).2 _ _⟩

theorem w_Q (σ : Bool) (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : Commute (W.w σ j s) (W.Q s) := by
  unfold Sky.Q
  rw [h.K_is σ hs le_rfl]
  refine (Commute.sum_right _ _ _ fun i _ => ?_).add_right ((h.H_w σ j hs).1.symm.smul_right _)
  rcases eq_or_ne j i with e | ne
  · rw [e]; exact Commute.refl _
  · exact wave_wave (d := fun j => W.d σ j s) (δ := fun j => W.δ σ j s) (z := fun j => W.z σ j s) (h.two σ s hs) ne

theorem w_rate (σ : Bool) (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : HasDerivWithinAt (W.w σ j) (W.w' σ j s) (Set.Ici W.s₀) s :=
  wave_rate (h.along σ j) (fun s _ => h.Q_star s) hs (h.rate₁ σ j s hs) (h.rate₂ σ j s hs) (h.w_Q σ j hs)

theorem same_rate (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : W.w' false j s = W.w' true j s := by
  have h1 := h.w_rate false j hs
  have h2 := (h.w_rate true j hs).congr (f₁ := W.w false j) (fun t ht => h.same j t ht) (h.same j s hs)
  exact ((uniqueDiffOn_Ici W.s₀) s hs).eq_deriv _ h1 h2

theorem K'_is (σ : Bool) {s : ℝ} (hs : W.s₀ ≤ s) {m : ℕ} (hm : W.count s ≤ m) : W.K' s = ∑ j ∈ Finset.range m, W.w' σ j s := by
  have e : ∑ j ∈ Finset.range m, W.w' σ j s = ∑ j ∈ Finset.range m, W.w' true j s := Finset.sum_congr rfl fun j _ => by
    cases σ
    · exact h.same_rate j hs
    · rfl
  rw [e]
  refine Finset.sum_subset (Finset.range_subset_range.mpr hm) fun j _ hj => (h.out hs ?_).2
  exact (Nat.le_ceil _).trans (by exact_mod_cast (not_lt.mp fun x => hj (Finset.mem_range.mpr x)))

theorem K_rate {s : ℝ} (hs : W.s₀ ≤ s) : HasDerivWithinAt W.K (W.K' s) (Set.Ici W.s₀) s := by
  have near : W.count s ≤ W.count (s + 1) := h.count_mono hs (by linarith)
  rw [h.K'_is true hs near]
  refine (HasDerivWithinAt.fun_sum fun j _ => h.w_rate true j hs).congr_of_eventuallyEq ?_ (h.K_is true hs near)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : s < s + 1))] with t ht hlt
  exact h.K_is true ht (h.count_mono ht (le_of_lt hlt))

theorem Q_rate {s : ℝ} (hs : W.s₀ ≤ s) : HasDerivWithinAt W.Q (W.Q' s) (Set.Ici W.s₀) s := by
  have p := h.pos hs; have kp := h.k0
  have b : HasDerivAt (fun s : ℝ => 1 / (W.k * s) ^ 2) (-2 / (W.k ^ 2 * s ^ 3)) s := by
    have h1 := (((hasDerivAt_id s).const_mul W.k).fun_pow 2).fun_inv (by simp only [id]; positivity)
    simp only [one_div]
    refine h1.congr_deriv ?_
    simp only [id]; field_simp; norm_num; ring
  have b' : HasDerivWithinAt (fun s : ℝ => ((1 / (W.k * s) ^ 2 : ℝ) : ℂ)) ((-2 / (W.k ^ 2 * s ^ 3) : ℝ) : ℂ) (Set.Ici W.s₀) s :=
    (ofRealCLM.hasFDerivAt).comp_hasDerivWithinAt s b.hasDerivWithinAt
  exact (h.K_rate hs).add (b'.smul_const W.H)

theorem w_le (σ : Bool) (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : ‖W.w σ j s‖ ≤ 2 * W.u j s + W.v j s ∧ ‖W.w' σ j s‖ ≤ W.r / s * (2 * W.u j s + W.v j s) := by
  refine ⟨wave_le ((h.two σ s hs).one j) (h.size₁ σ j s hs) (h.size₂ σ j s hs), ?_⟩
  refine (wave_le ((h.two σ s hs).one j) (h.size₁' σ j s hs) (h.size₂' σ j s hs)).trans (le_of_eq (by ring))

theorem K_le {s : ℝ} (hs : W.s₀ ≤ s) : ‖W.K s‖ ≤ 2 * W.ε₁ + W.ε₂ ∧ ‖W.K' s‖ ≤ W.r * (2 * W.ε₁ + W.ε₂) / s := by
  have p := h.pos hs; have rp := h.r0
  have a : ∑ j ∈ Finset.range (W.count s), (2 * W.u j s + W.v j s) ≤ 2 * W.ε₁ + W.ε₂ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith [h.all₁ (W.count s) s hs, h.all₂ (W.count s) s hs]
  constructor
  · exact (norm_sum_le_of_le _ fun j _ => (h.w_le true j hs).1).trans a
  · refine (norm_sum_le_of_le _ fun j _ => (h.w_le true j hs).2).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ W.r / s * (2 * W.ε₁ + W.ε₂) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by ring

theorem Q_le {s : ℝ} (hs : W.s₀ ≤ s) : ‖W.Q s‖ ≤ 1 / 2 := by
  have p := h.pos hs; have kp := h.k0; have p0 := h.s0
  have b : 1 / (W.k * s) ^ 2 ≤ 1 / (W.k * W.s₀) ^ 2 := by gcongr
  have : ‖((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H‖ ≤ 1 / (W.k * W.s₀) ^ 2 * ‖W.H‖ := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]; gcongr
  have h1 := norm_add_le (W.K s) (((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H)
  have := (h.K_le hs).1
  have := h.small
  unfold Sky.Q; linarith

/-- **The root of 1 + K + b H**, with its rate of change. -/
theorem has_root : ∃ B B' : ℝ → F →L[ℂ] F, ∀ s, W.s₀ ≤ s → star (B s) = B s ∧ B s * B s = 1 + W.Q s ∧ ‖B s - 1‖ ≤ 1 / 2 ∧
    B s * B' s + B' s * B s = W.Q' s ∧ HasDerivWithinAt B (B' s) (Set.Ici W.s₀) s := by
  have ex : ∀ s, ∃ B : F →L[ℂ] F, W.s₀ ≤ s → star B = B ∧ B * B = 1 + W.Q s ∧ ‖B - 1‖ ≤ 1 / 2 := fun s => by
    by_cases hs : W.s₀ ≤ s
    · obtain ⟨B, hB⟩ := Radix.exists_root (h.Q_star s) (h.Q_le hs)
      exact ⟨B, fun _ => hB⟩
    · exact ⟨1, fun x => absurd x hs⟩
  choose B hB using ex
  have ex' : ∀ s, ∃ B' : F →L[ℂ] F, W.s₀ ≤ s → B s * B' + B' * B s = W.Q' s ∧ HasDerivWithinAt B B' (Set.Ici W.s₀) s := fun s => by
    by_cases hs : W.s₀ ≤ s
    · obtain ⟨B', hB'⟩ := Rooted.root_rate (D := Set.Ici W.s₀) hs (fun t ht => (hB t ht).2.2) (fun t ht => (hB t ht).2.1) (h.Q_rate hs)
      exact ⟨B', fun _ => hB'⟩
    · exact ⟨1, fun x => absurd x hs⟩
  choose B' hB' using ex'
  exact ⟨B, B', fun s hs => ⟨(hB s hs).1, (hB s hs).2.1, (hB s hs).2.2, (hB' s hs).1, (hB' s hs).2⟩⟩

end Sky.Holds

#print axioms wave_rate
#print axioms Sky.Holds.same_rate
#print axioms Sky.Holds.Q_rate
#print axioms Sky.Holds.has_root
end Onward
