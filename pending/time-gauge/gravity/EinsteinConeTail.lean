import EinsteinCone
import EinsteinCollinearCutoff

/-! # A quantitative test for nonsummability at the six-dimensional endpoint -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open Filter Flow.DeSitter.Torus
open Real
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 850000
open EinsteinVertex.Collinear
open scoped Topology InnerProductSpace

theorem Good.ratio {L : ℝ} (hL : 0 < L) {g : Triad} (h : Good L g) :
    L ≤ (frequencies g).sum ∧ (frequencies g).sum ≤ 14*L ∧
    (frequencies g).sum / 10 ≤ (frequencies g).x ∧
    (frequencies g).sum / 10 ≤ (frequencies g).y ∧
    (frequencies g).sum / 10 ≤ (frequencies g).z ∧
    (1/200:ℝ) * (frequencies g).sum ^ 2 ≤ |V g| := by
  have hi : (frequencies g).sum ≤ 14*L := by
    simp only [frequencies,Triple.sum]
    linarith [h.x.2,h.y.2,h.z.2]
  refine ⟨(h.bounds hL (le_refl (1:ℝ))).1,hi,?_,?_,?_,?_⟩
  · change (frequencies g).sum / 10 ≤ siteK g.a
    linarith [h.x.1]
  · change (frequencies g).sum / 10 ≤ siteK g.b
    linarith [h.y.1]
  · change (frequencies g).sum / 10 ≤ siteK g.d
    linarith [h.z.1]
  · have e := pow_le_pow_left₀ (frequencies g).positive.le hi 2
    exact le_trans (by linarith only [e,sq_nonneg L]) h.bound

theorem orient_sum (e : Catalog) (g : Triad) :
    (frequencies (Burst.orient e g).val).sum = (frequencies g).sum := by
  rw [Burst.orient]
  split
  · rfl
  · simp only [frequencies,Triple.sum,Burst.swap,add_comm (siteK g.b) (siteK g.a)]

private theorem finite_lower {ι : Type} (s : Finset ι) (F : ι → ℝ) {A C n : ℝ}
    (ha : 0 < A) (hn : 0 < n) (hc : C * n^6 ≤ s.card)
    (h : ∀ x ∈ s, A ≤ n^6 * F x) : C*A ≤ ∑ x ∈ s, F x := by
  apply (mul_le_mul_iff_right₀ (pow_pos hn 6)).mp
  calc
    _ = C*n^6*A := by ring
    _ ≤ (s.card:ℝ)*A := mul_le_mul_of_nonneg_right hc ha.le
    _ = ∑ _ ∈ s, A := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ s, n^6 * F x := Finset.sum_le_sum h
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- A nonzero floor on the scaled mass per mode need only hold on the good
bands. They eventually avoid any prescribed finite set of channels. -/
theorem tail_test (e : Catalog) (F : Ordered e → ℝ) {A : ℝ} (ha : 0 < A)
    (h : ∀ᶠ n : ℕ in atTop, ∀ g : Triad, Good n g →
      A ≤ (n:ℝ)^6 * F (Burst.orient e g)) :
    ¬ Summable F := by
  classical
  obtain ⟨C,hC,_,grid⟩ := rich
  intro hf
  obtain ⟨T,hT⟩ := summable_iff_vanishing_norm.mp hf (C*A) (mul_pos hC ha)
  have high : ∀ᶠ n : ℕ in atTop, ∀ g ∈ T, (frequencies g.val).sum < n :=
    (eventually_all_finset _).mpr fun g _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n,⟨hn,high⟩,mass⟩ := (((eventually_gt_atTop (0:ℕ)).and high).and h).exists
  obtain ⟨s,hi,hc,hg⟩ := grid n hn
  have inj : Set.InjOn (Burst.orient e) ↑s := by
    intro g hgs k hks he
    apply hi hgs hks
    change g.support = k.support
    rw [← orient_support e g,← orient_support e k,he]
  have sep : Disjoint (s.image (Burst.orient e)) T := by
    apply Finset.disjoint_left.mpr
    intro k hk ht
    obtain ⟨g,hgs,rfl⟩ := Finset.mem_image.mp hk
    have short := high _ ht
    rw [orient_sum] at short
    exact (not_lt_of_ge ((hg g hgs).ratio (Nat.cast_pos.mpr hn)).1) short
  have small := hT _ sep
  rw [Finset.sum_image inj,Real.norm_eq_abs] at small
  have lower := finite_lower s (fun g => F (Burst.orient e g)) ha (Nat.cast_pos.mpr hn) hc
    (fun g hgs => mass g (hg g hgs))
  exact (not_lt_of_ge (lower.trans (le_abs_self _))) small

/-- Inverse sixth-power density fails even at the endpoint. -/
theorem weight_test (e : Catalog) (F : Ordered e → ℝ) {A R : ℝ} (ha : 0 < A)
    (h : ∀ g : Triad, (frequencies g).sum / 10 ≤ (frequencies g).x →
      (frequencies g).sum / 10 ≤ (frequencies g).y →
      (frequencies g).sum / 10 ≤ (frequencies g).z →
      (1/200:ℝ) * (frequencies g).sum ^ 2 ≤ |V g| → R ≤ (frequencies g).sum →
      A / (frequencies g).sum ^ 6 ≤ F (Burst.orient e g)) :
    ¬ Summable F := by
  apply tail_test e F (show 0 < A / 14^6 by positivity)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn hR g hg
  obtain ⟨lo,hi,x,y,z,v⟩ := hg.ratio (Nat.cast_pos.mpr hn)
  have hS := (frequencies g).positive
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hu := h g x y z v (hR.trans lo)
  have he := div_le_div_of_nonneg_left ha.le (pow_pos hS 6) (pow_le_pow_left₀ hS.le hi 6)
  calc
    _ = (n:ℝ)^6 * (A / (14*n)^6) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (he.trans hu) (by positivity)

#print axioms tail_test
#print axioms weight_test

end ADM.Quantum.HJ.TensorCubic.Shell
