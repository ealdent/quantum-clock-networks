import HorizontalGaugeUniform

/-! # Polynomial approximation with uniformly controlled velocity

This proof permits positive denominators which approach zero on
the support. The rate estimate is independent of the degree. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded


def level (n : ℕ) (a : ℝ) := 1 - (1-a)^(n+1)
def slope (n : ℕ) (a : ℝ) := ((n:ℝ)+1) * a * (1-a)^n

theorem approximation (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    0 ≤ slope n a ∧ slope n a ≤ level n a ∧ level n a ≤ 1 := by
  have h0 : 0 ≤ 1-a := by linarith
  refine ⟨by unfold slope; positivity,?_,sub_le_self _ (by positivity)⟩
  induction n with
  | zero => simp [level,slope]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih h0
    have h' := mul_le_mul_of_nonneg_left (show (1-a)^(n+1) ≤ 1 from pow_le_one₀ h0 (by linarith)) ha
    simp only [slope,level,Nat.cast_succ,pow_succ] at h h' ⊢
    linarith

theorem approximation_limit {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    Tendsto (fun n => level n a) atTop (𝓝 1) ∧ Tendsto (fun n => slope n a) atTop (𝓝 0) := by
  have h0 : 0 ≤ 1-a := by linarith
  have h1 : 1-a < 1 := by linarith
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hn := tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 h1
  constructor
  · simpa only [level,Function.comp_def,sub_zero] using
      (h.comp (tendsto_add_atTop_nat 1)).const_sub (1:ℝ)
  · have hh := ((hn.add h).mul_const a)
    rw [zero_add,zero_mul] at hh
    exact hh.congr (fun n => by unfold slope; ring)

variable {Ω : Type} {R : Tests Ω} {u a r : Ω → ℝ}

theorem step (ha : R.ok a (r*a)) (hb : R.ok (u*a) (r*(u*a))) (n : ℕ) :
    R.ok (fun z => u z * level n (a z)) (fun z => r z * u z * slope n (a z)) := by
  induction n with
  | zero =>
    apply Tests.change hb <;> intro z <;> simp [level,slope,mul_assoc]
  | succ n ih =>
    apply Tests.change (R.add hb (R.mul (Tests.sub (R.number 1) ha) ih)) <;>
      intro z <;> simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply,Pi.mul_apply,level,slope,
        pow_succ,Nat.cast_succ] <;> ring

theorem Flat.steps (h : Flat R u) : ∃ a r : Ω → ℝ,
    (∀ z, 0 < a z ∧ a z ≤ 1) ∧ (∃ K : ℝ, 0 ≤ K ∧ ∀ z, |r z| ≤ K) ∧
    ∀ n, R.ok (fun z => u z * level n (a z)) (fun z => r z * u z * slope n (a z)) := by
  obtain ⟨q,r,hq,⟨K,hK⟩,h1,h2⟩ := h
  obtain ⟨L,hL⟩ := R.bound h1
  let M := |L|+1
  have hm : 0 < M := by unfold M; positivity
  let a := fun z => M⁻¹ * q z
  have ha : R.ok a (r*a) := Tests.change (Tests.scale M⁻¹ h1)
    (fun _ => rfl) (fun z => by simp only [a,Pi.mul_apply]; ring)
  have hb : R.ok (u*a) (r*(u*a)) := Tests.change (Tests.scale M⁻¹ h2)
    (fun z => by simp only [a,Pi.mul_apply]; ring) (fun z => by simp only [a,Pi.mul_apply]; ring)
  refine ⟨a,r,fun z => ⟨mul_pos (inv_pos.mpr hm) (hq z),?_⟩,
    ⟨|K|,abs_nonneg _,fun z => (hK z).trans (le_abs_self _)⟩,step ha hb⟩
  rw [show a z = q z/M by unfold a; ring]
  exact (div_le_one hm).mpr (by unfold M; linarith [le_abs_self (q z),hL z,le_abs_self L])

#print axioms approximation
#print axioms approximation_limit
#print axioms Flat.steps
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
