import ColouredCubicGeometry

/-! # Sum over a whole shell, including all soft legs

Fix one maximal frequency, then bound by allowing the other two
momenta to range independently. Momentum conservation recovers the
omitted momentum, so no extra volume factor is lost. -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


def raw (r : ℝ) (p : Pair) : ℝ := r^level p.1 * r^level p.2 * r^level (last p)

def constant (r : ℝ) : ℝ := 64 * (8*r)/(8*r-1)
def cap (n : ℕ) : Finset Label := (ball n).filter (fun k => level k ≤ n)

theorem mem_cap {k : Label} {n : ℕ} (h : level k ≤ n) : k ∈ cap n :=
  Finset.mem_filter.mpr ⟨mem_ball h,h⟩

theorem cost {r : ℝ} (hr : 1 < 8*r) (n : ℕ) :
    ∑ k ∈ cap n, r^level k ≤ constant r * (8*r)^n := by
  have hr' : 0 < r := by linarith
  have hm : ∀ i ∈ cap n, level i ∈ Finset.range (n+1) := fun _ hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
  rw [←Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), 64*(8*r)^j := by
      refine Finset.sum_le_sum fun j _ => ?_
      let b := (cap n).filter (fun i => level i = j)
      have hs : b ⊆ ball j := fun i hi => mem_ball (Finset.mem_filter.mp hi).2.le
      calc
        _ = ∑ _i ∈ b, r^j := Finset.sum_congr rfl fun i hi => by
          rw [(Finset.mem_filter.mp hi).2]
        _ ≤ ∑ _i ∈ ball j, r^j :=
          Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
        _ = _ := by
          rw [Finset.sum_const,ball_card,nsmul_eq_mul,mul_pow]
          push_cast
          ring
    _ = 64 * (((8*r)^(n+1)-1)/(8*r-1)) := by
      rw [←Finset.mul_sum,geom_sum_eq hr.ne']
    _ ≤ 64 * ((8*r)^(n+1)/(8*r-1)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.mpr hr.le))
        (by norm_num)
    _ = _ := by rw [constant,pow_succ]; ring

private theorem pair_cost {r : ℝ} (hr : 1 < 8*r) (n : ℕ) (S : Finset Pair)
    (f : Pair → Pair) (hf : Function.Injective f)
    (hs : ∀ p ∈ S, level (f p).1 ≤ n ∧ level (f p).2 ≤ n) :
    ∑ p ∈ S, r^level (f p).1 * r^level (f p).2 ≤ (constant r * (8*r)^n)^2 := by
  have hr' : 0 < r := by linarith
  have h : S.image f ⊆ cap n ×ˢ cap n := by
    apply Finset.image_subset_iff.mpr
    exact fun p hp => Finset.mem_product.mpr ⟨mem_cap (hs p hp).1,mem_cap (hs p hp).2⟩
  calc
    _ = ∑ p ∈ S.image f, r^level p.1 * r^level p.2 := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ p ∈ cap n ×ˢ cap n, r^level p.1 * r^level p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
    _ = (∑ k ∈ cap n, r^level k)^2 := by rw [Finset.sum_product,sq,Finset.sum_mul_sum]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (cost hr n) 2

theorem raw_nonneg {r : ℝ} (hr : 0 ≤ r) (p : Pair) : 0 ≤ raw r p := by
  unfold raw
  positivity

private theorem factor {r : ℝ} (hr : 0 ≤ r) {i j k n : ℕ} (h : max (max i j) k = n) :
    r^i * r^j * r^k ≤ r^n * (r^i * r^j + r^i * r^k + r^j * r^k) := by
  have e : i = n ∨ j = n ∨ k = n := by omega
  rcases e with h|h|h
  · rw [←h,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · rw [←h,mul_comm (r^i) (r^j),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity)
  · rw [←h,mul_comm (r^i * r^j)]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity)

theorem shell_upper {r : ℝ} (hr : 1 < 8*r) {n : ℕ} (S : Finset Pair)
    (hs : ∀ p ∈ S, shell p = n) :
    ∑ p ∈ S, raw r p ≤ (3 * (constant r)^2) * (64*r^3)^n := by
  have hr' : 0 < r := by linarith
  have b (p : Pair) (hp : p ∈ S) := (shell_bounds p n).mp (hs p hp).le
  have h₀ := pair_cost hr n S id Function.injective_id (fun p hp => (b p hp).1)
  have h₁ := pair_cost hr n S (fun p => (p.1,last p)) (by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [last,Prod.mk.injEq,neg_inj] at h
    exact Prod.ext h.1 (add_left_cancel (h.1 ▸ h.2)))
    (fun p hp => ⟨(b p hp).1.1,(b p hp).2⟩)
  have h₂ := pair_cost hr n S (fun p => (p.2,last p)) (by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [last,Prod.mk.injEq,neg_inj] at h
    exact Prod.ext (add_right_cancel (h.1 ▸ h.2)) h.1)
    (fun p hp => ⟨(b p hp).1.2,(b p hp).2⟩)
  calc
    _ ≤ ∑ p ∈ S, r^n * (r^level p.1 * r^level p.2 + r^level p.1 * r^level (last p) +
          r^level p.2 * r^level (last p)) :=
      Finset.sum_le_sum fun p hp => factor hr'.le (hs p hp)
    _ ≤ r^n * (((constant r * (8*r)^n)^2 + (constant r * (8*r)^n)^2) +
        (constant r * (8*r)^n)^2) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ h₁) h₂) (by positivity)
    _ = _ := by
      rw [show 64*r^3 = r*((8*r)*(8*r)) by ring,mul_pow r,mul_pow (8*r)]
      ring

#print axioms cost
#print axioms shell_upper
end ADM.Quantum.HalfFock.ColouredCubic
