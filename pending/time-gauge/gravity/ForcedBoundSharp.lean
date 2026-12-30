import ForcedBound

/-! # Equality along the constant isotropic family and escape in volume -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

private theorem isotropic_admissible (a : ℝ) (ha : 0 < a) :
    Admissible ((a^2) • (delta : Tensor R)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    simp only [Pi.smul_apply,delta_sym i j]
  all_goals
    intro x
    simp [minor₂,det,delta]
    positivity

/-- The spatial metric is a² times the identity. The scalar field is arbitrary. -/
def isotropic (a : ℝ) (ha : 0 < a) (f : R) : Q :=
  config ((a^2) • delta) f (isotropic_admissible a ha)

private theorem mean_const {p : R} {r : ℝ} (hp : ∀ x, eval x p = r) : avg p = r := by
  have e : p = r • (1:R) := by
    apply eval_ext
    intro x
    rw [hp,map_smul,map_one,smul_eq_mul,mul_one]
  rw [e,map_smul,avg_one,smul_eq_mul,mul_one]

theorem isotropic_values (a : ℝ) (ha : 0 < a) (f : R) :
    region.calculus.value (isotropic a ha f) metric.v = a^3 ∧
    (∀ i, region.calculus.value (isotropic a ha f) (lower i) = a⁻¹) ∧
    (∀ i, region.calculus.value (isotropic a ha f) (lowerSq i) = (a^5)⁻¹) := by
  let z := isotropic a ha f
  have q : (g z).q = (a^2) • (delta : Tensor R) := rfl
  have d (i : I) (x : Point) : eval x ((g z).q i i) = a^2 := by simp [q,delta]
  have v (x : Point) : eval x (g z).v = a^3 := by
    apply (sq_eq_sq₀ (g_positive z x).le (by positivity : 0 ≤ a^3)).mp
    rw [pow_two,← map_mul,g_square,q]
    simp [det,delta]
    ring
  have w (x : Point) : eval x (g z).w = (a^3)⁻¹ := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ha.ne')
    rw [← v x,← map_mul,(g z).volume,map_one,mul_inv_cancel₀ (g_positive z x).ne']
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · change avg (region.read z metric.v) = _
    rw [read_v]
    exact mean_const v
  · change avg (region.read z (lower i)) = _
    apply mean_const
    intro x
    rw [read_lower,map_mul,w,d]
    field_simp
  · change avg (region.read z (lowerSq i)) = _
    apply mean_const
    intro x
    rw [read_lowerSq,map_mul,map_pow,map_pow,w,d]
    field_simp

theorem sharp (a : ℝ) (ha : 0 < a) (f : R) :
    let z := isotropic a ha f
    region.calculus.value z metric.v * (∑ i : I, region.calculus.value z (lower i))^3 = 27 ∧
    (region.calculus.value z metric.v)^5 *
      (∑ i : I, region.calculus.value z (lowerSq i))^3 = 27 := by
  obtain ⟨hv,hL,hS⟩ := isotropic_values a ha f
  simp only [Fin.sum_univ_three,hv,hL,hS]
  constructor <;> field_simp <;> ring

private theorem forces_escape {ι : Type*} {l : Filter ι} {V S : ι → ℝ} (n : ℕ)
    (hv : ∀ i, 0 < V i) (h : ∀ i, 27 ≤ (V i)^n * (S i)^3)
    (hs : Tendsto S l (𝓝 0)) : Tendsto V l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have ht : Tendsto (fun i => b^n * (S i)^3) l (𝓝 0) := by
    simpa using (hs.pow 3).const_mul (b^n)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 27 by norm_num))] with i hi
  by_contra! e
  have ps : 0 < (S i)^3 :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (h i)) (pow_pos (hv i) n).le
  exact hi.not_ge ((h i).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hv i).le e.le n) ps.le))

private theorem vol_positive (z : Q) : 0 < region.calculus.value z metric.v := by
  change 0 < avg (region.read z metric.v)
  rw [read_v]
  exact avg_pos _ (g_positive z)

theorem lower_escape {ι : Type*} {l : Filter ι} (z : ι → Q)
    (h : Tendsto (fun j => ∑ i : I, region.calculus.value (z j) (lower i)) l (𝓝 0)) :
    Tendsto (fun j => region.calculus.value (z j) metric.v) l atTop :=
  forces_escape 1 (fun j => vol_positive (z j))
    (fun j => by rw [pow_one]; exact lower_bound (z j)) h

theorem lowerSq_escape {ι : Type*} {l : Filter ι} (z : ι → Q)
    (h : Tendsto (fun j => ∑ i : I, region.calculus.value (z j) (lowerSq i)) l (𝓝 0)) :
    Tendsto (fun j => region.calculus.value (z j) metric.v) l atTop :=
  forces_escape 5 (fun j => vol_positive (z j)) (fun j => lowerSq_bound (z j)) h

#print axioms isotropic_values
#print axioms sharp
#print axioms lower_escape
#print axioms lowerSq_escape
end ADM.Quantum.Forced
