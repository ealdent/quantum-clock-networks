import Fields

/- Waves with energies that have no upper limit, and with a direct action on each other. `p i` is the momentum of the wave `i`, and `U` is the energy that depends on where all waves are: their own
   tension and all that they do to each other. `G i` says how steeply `U` changes with the wave `i`, and `L` how it bends. -/
namespace Steep
open Complex Fields
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι] {p G : ι → Op E} {U L : Op E} {c s w : ℝ}

/-- What is needed about the waves. The energy `U` may grow without limit, but how steep it is and how it bends is limited by one plus the energy itself. -/
structure Waves (p G : ι → Op E) (U L : Op E) (c : ℝ) : Prop where
  c0 : 0 ≤ c
  symp : ∀ i, (p i).IsSymmetric
  symU : U.IsSymmetric
  symG : ∀ i, (G i).IsSymmetric
  pos : ∀ x, 0 ≤ (⟪x, U x⟫_ℂ).re
  swap : ∀ i x, U (p i x) - p i (U x) = I • G i x
  again : ∀ x, ∑ i, (G i (p i x) - p i (G i x)) = I • L x
  steep : ∀ x, ∑ i, ‖G i x‖ ^ 2 ≤ c * (‖x‖ ^ 2 + ‖U x‖ ^ 2)
  bends : ∀ x, ‖L x‖ ^ 2 ≤ c * (‖x‖ ^ 2 + ‖U x‖ ^ 2)
  bend : ∀ x, (⟪x, L x⟫_ℂ).re ≤ c * (‖x‖ ^ 2 + (⟪x, U x⟫_ℂ).re)

/-- The energy of motion. -/
def motion (p : ι → Op E) : Op E := ∑ i, p i * p i

/-- The whole energy, with the weights `s` and `w` that the expansion gives to the two parts. -/
noncomputable def whole (p : ι → Op E) (U : Op E) (s w : ℝ) : Op E := (s : ℂ) • motion p + (w : ℂ) • U

theorem motion_apply (x : E) : motion p x = ∑ i, p i (p i x) := by simp [motion, LinearMap.sum_apply]
theorem whole_apply (x : E) : whole p U s w x = (s : ℂ) • motion p x + (w : ℂ) • U x := by simp [whole]

theorem re_flip (x y : E) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by rw [← inner_conj_symm, conj_re]
theorem re_self (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast

theorem Waves.symT (h : Waves p G U L c) : (motion p).IsSymmetric := fun x y => by
  rw [motion_apply, motion_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h.symp i, h.symp i]

theorem Waves.symK (h : Waves p G U L c) (s w : ℝ) : (whole p U s w).IsSymmetric := fun x y => by
  rw [whole_apply, whole_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal, h.symT x y, h.symU x y]

theorem Waves.motion_form (h : Waves p G U L c) (x : E) : (⟪x, motion p x⟫_ℂ).re = ∑ i, ‖p i x‖ ^ 2 := by
  rw [motion_apply, inner_sum, re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← h.symp i, re_self]

theorem Waves.motion_nonneg (h : Waves p G U L c) (x : E) : 0 ≤ (⟪x, motion p x⟫_ℂ).re := by
  rw [h.motion_form]; exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- The two parts of the energy do not commute. What they miss is the bend. -/
theorem Waves.cross (h : Waves p G U L c) (x : E) : -(c / 2) * (‖x‖ ^ 2 + (⟪x, U x⟫_ℂ).re) ≤ (⟪motion p x, U x⟫_ℂ).re := by
  have e1 : ∀ i, (⟪p i (p i x), U x⟫_ℂ).re = (⟪p i x, U (p i x)⟫_ℂ).re + (⟪p i x, G i x⟫_ℂ).im := fun i => by
    have : p i (U x) = U (p i x) - I • G i x := by rw [← h.swap i x]; abel
    rw [h.symp i, this, inner_sub_right, inner_smul_right, sub_re, mul_re, I_re, I_im]; ring
  have e2 : ∑ i, (⟪p i x, G i x⟫_ℂ).im = -(1 / 2) * (⟪x, L x⟫_ℂ).re := by
    have k := congrArg (fun z => (⟪x, z⟫_ℂ).im) (h.again x)
    simp only [inner_sum, im_sum, inner_smul_right, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, inner_sub_right, sub_im] at k
    have : ∀ i, (⟪x, G i (p i x)⟫_ℂ).im - (⟪x, p i (G i x)⟫_ℂ).im = -2 * (⟪p i x, G i x⟫_ℂ).im := fun i => by
      rw [← h.symp i, ← h.symG i, ← inner_conj_symm (p i x) (G i x), conj_im]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum] at k
    linarith
  have e3 : (⟪motion p x, U x⟫_ℂ).re = ∑ i, (⟪p i x, U (p i x)⟫_ℂ).re - 1 / 2 * (⟪x, L x⟫_ℂ).re := by
    rw [motion_apply, sum_inner, re_sum, Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, e2]; ring
  have := h.bend x
  have : 0 ≤ ∑ i, (⟪p i x, U (p i x)⟫_ℂ).re := Finset.sum_nonneg fun i _ => h.pos _
  rw [e3]; linarith

theorem Waves.whole_form (_ : Waves p G U L c) (s w : ℝ) (x : E) : (⟪x, whole p U s w x⟫_ℂ).re = s * (⟪x, motion p x⟫_ℂ).re + w * (⟪x, U x⟫_ℂ).re := by
  rw [whole_apply, inner_add_right, inner_smul_right, inner_smul_right, add_re, re_ofReal_mul, re_ofReal_mul]

theorem Waves.whole_nonneg (h : Waves p G U L c) (s0 : 0 ≤ s) (w0 : 0 ≤ w) (x : E) : 0 ≤ (⟪x, whole p U s w x⟫_ℂ).re := by
  rw [h.whole_form]; exact add_nonneg (mul_nonneg s0 (h.motion_nonneg x)) (mul_nonneg w0 (h.pos x))

theorem Waves.part_le (h : Waves p G U L c) (s0 : 0 ≤ s) (x : E) : w * (⟪x, U x⟫_ℂ).re ≤ (⟪x, whole p U s w x⟫_ℂ).re := by
  rw [h.whole_form]; linarith [mul_nonneg s0 (h.motion_nonneg x)]

/-- The energy of motion and the whole energy point nearly the same way. -/
theorem Waves.along (h : Waves p G U L c) (s0 : 0 ≤ s) (w0 : 0 ≤ w) (x : E) :
    -(c / 2) * (w * ‖x‖ ^ 2 + (⟪x, whole p U s w x⟫_ℂ).re) ≤ (⟪motion p x, whole p U s w x⟫_ℂ).re := by
  have k := mul_le_mul_of_nonneg_left (h.cross x) w0
  have l := mul_le_mul_of_nonneg_left (h.part_le (w := w) s0 x) h.c0
  have n := mul_nonneg s0 (sq_nonneg ‖motion p x‖)
  have e : (⟪motion p x, whole p U s w x⟫_ℂ).re = s * ‖motion p x‖ ^ 2 + w * (⟪motion p x, U x⟫_ℂ).re := by
    rw [whole_apply, inner_add_right, inner_smul_right, inner_smul_right, add_re, re_ofReal_mul, re_ofReal_mul, re_self]
  rw [e]; linarith

/-- What the energy `U` does to a state is limited by what the whole energy does to it. -/
theorem Waves.act_le (h : Waves p G U L c) (s0 : 0 ≤ s) (w0 : 0 ≤ w) (x : E) :
    w ^ 2 * ‖U x‖ ^ 2 ≤ ‖whole p U s w x‖ ^ 2 + c * s * (w * ‖x‖ ^ 2 + (⟪x, whole p U s w x⟫_ℂ).re) := by
  have e : ‖whole p U s w x‖ ^ 2 = s ^ 2 * ‖motion p x‖ ^ 2 + 2 * (s * w) * (⟪motion p x, U x⟫_ℂ).re + w ^ 2 * ‖U x‖ ^ 2 := by
    rw [← re_self, ← re_self (motion p x), ← re_self (U x), whole_apply]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal, add_re, re_ofReal_mul, re_flip (U x) (motion p x)]
    ring
  have k := mul_le_mul_of_nonneg_left (h.cross x) (mul_nonneg s0 w0)
  have l := mul_le_mul_of_nonneg_left (h.part_le (w := w) s0 x) (mul_nonneg h.c0 s0)
  have := mul_nonneg (sq_nonneg s) (sq_nonneg ‖motion p x‖)
  rw [e]; nlinarith

/-- The same after the energy has acted a second time. The momenta that would be out of control add up to a square. -/
theorem Waves.along_twice (h : Waves p G U L c) (w0 : 0 ≤ w) (x : E) :
    -(3 * c * (w ^ 2 * ‖x‖ ^ 2 + w ^ 2 * ‖U x‖ ^ 2) + ‖whole p U s w x‖ ^ 2) ≤
      2 * (⟪motion p x, whole p U s w (whole p U s w x)⟫_ℂ).re + (⟪whole p U s w x, motion p (whole p U s w x)⟫_ℂ).re := by
  set K := whole p U s w with hK
  set z := K x with hz
  have e1 : U (motion p x) = motion p (U x) + ((2 * I) • ∑ i, p i (G i x) - L x) := by
    have : ∀ i, U (p i (p i x)) = p i (p i (U x)) + ((2 * I) • p i (G i x) + I • (G i (p i x) - p i (G i x))) := fun i => by
      have a1 : U (p i (p i x)) = p i (U (p i x)) + I • G i (p i x) := by rw [← h.swap i (p i x)]; abel
      have a2 : U (p i x) = p i (U x) + I • G i x := by rw [← h.swap i x]; abel
      rw [a1, a2, map_add, map_smul]; module
    rw [motion_apply, map_sum, Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, h.again, ← motion_apply, smul_smul, I_mul_I]
    module
  have e2 : K (motion p x) = motion p z + (w : ℂ) • ((2 * I) • ∑ i, p i (G i x) - L x) := by
    rw [hz, hK, whole_apply, whole_apply, e1, map_add, map_smul, map_smul]; module
  have e3 : (⟪motion p x, K z⟫_ℂ).re = ∑ i, ‖p i z‖ ^ 2 + w * (2 * ∑ i, (⟪G i x, p i z⟫_ℂ).im - (⟪L x, z⟫_ℂ).re) := by
    rw [← h.symK s w, ← hK, e2, inner_add_left, inner_smul_left, conj_ofReal, add_re, re_ofReal_mul, inner_sub_left, sub_re, re_flip (motion p z), h.motion_form, inner_smul_left, sum_inner]
    have : ((starRingEnd ℂ) (2 * I) * ∑ i, ⟪p i (G i x), z⟫_ℂ).re = 2 * ∑ i, (⟪G i x, p i z⟫_ℂ).im := by
      rw [← im_sum, Finset.sum_congr rfl fun i _ => h.symp i (G i x) z, map_mul, conj_I]
      simp [mul_re, mul_im]
    rw [this]
  have k1 : ∀ i, -(4 / 3 * (w ^ 2 * ‖G i x‖ ^ 2)) ≤ 3 * ‖p i z‖ ^ 2 + 4 * w * (⟪G i x, p i z⟫_ℂ).im := fun i => by
    have a := (abs_le.mp ((abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (G i x) (p i z)))).1
    have := mul_le_mul_of_nonneg_left a w0
    nlinarith [sq_nonneg (3 * ‖p i z‖ - 2 * (w * ‖G i x‖))]
  have k2 : -(4 / 3 * (w ^ 2 * ∑ i, ‖G i x‖ ^ 2)) ≤ 3 * ∑ i, ‖p i z‖ ^ 2 + 4 * w * ∑ i, (⟪G i x, p i z⟫_ℂ).im := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => k1 i
    simpa only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using this
  have k3 : 2 * w * (⟪L x, z⟫_ℂ).re ≤ w ^ 2 * ‖L x‖ ^ 2 + ‖z‖ ^ 2 := by
    have a := (re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (L x) z)
    have := mul_le_mul_of_nonneg_left a w0
    nlinarith [sq_nonneg (w * ‖L x‖ - ‖z‖)]
  have g1 := mul_le_mul_of_nonneg_left (h.steep x) (sq_nonneg w)
  have g2 := mul_le_mul_of_nonneg_left (h.bends x) (sq_nonneg w)
  have g3 : 0 ≤ c * (w ^ 2 * (‖x‖ ^ 2 + ‖U x‖ ^ 2)) := mul_nonneg h.c0 (by positivity)
  rw [e3, h.motion_form]
  linarith

#print axioms Waves.cross
#print axioms Waves.along
#print axioms Waves.act_le
#print axioms Waves.along_twice
end Steep
