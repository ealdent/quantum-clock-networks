import TorusMovingTailSlots

/-! # Bounds on the two infinite series of moving Fourier differences -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open TorusAtlas (Atlas Ball)
open TorusAtlas.Clip (Window domain)
open LatticeAtlas (synthesis)
open TensorForm (Index)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {s c a K : ℝ} {u : Atlas s c} {d z : Input}

/-- The mean-free Green test discards both the shear and the complementary
part of the momentum difference. -/
private theorem green_pair (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1) :
    avg (pair (Slots.test (d.2.2.2 - z.2.2.2)) (momentum u d z)) =
      exp (-(2*z.1)) * G (Slots.test (d.2.2.2 - z.2.2.2))^2 := by
  let p := d.2.2.2 - z.2.2.2
  have hs := TorusAtlas.Project.expansion_pair (synthesis (Slots.green p)) (momentum u d z)
  conv_lhs => rw [Slots.test,TorusAtlas.frame_apply,TorusModuli.uniform_zero,zero_add]
  refine hs.unique (((Slots.test_norm p).mul_left (exp (-(2*z.1)))).congr_fun ?_)
  intro i
  rw [TorusAtlas.Project.readout,momentum_slot hd hz hr,Slots.green_coeff]
  unfold p
  ring

private theorem green_bound (h : Control u d z K) (hk : 1 ≤ K)
    (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1) :
    exp (-(2*z.1)) * G (Slots.test (d.2.2.2 - z.2.2.2)) ≤
      2*K * sqrt (energy u d z) := by
  let p := d.2.2.2 - z.2.2.2
  have hw := h.weak (Slots.test (d.2.2.2 - z.2.2.2))
  rw [green_pair hd hz hr,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),H1] at hw
  have hk₀ := zero_le_one.trans hk
  rcases (G_nonneg (Slots.test p)).eq_or_lt with h₀|h₀
  · change exp (-(2*z.1)) * G (Slots.test p) ≤ _
    rw [← h₀,mul_zero]
    positivity
  apply (mul_le_mul_iff_left₀ h₀).mp
  rw [sq] at hw
  calc
    _ = exp (-(2*z.1)) * (G (Slots.test p) * G (Slots.test p)) := mul_assoc _ _ _
    _ ≤ K * (M (Slots.test p) + G (Slots.test p)) * sqrt (energy u d z) := hw
    _ ≤ K * (G (Slots.test p) + G (Slots.test p)) * sqrt (energy u d z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_right (Slots.test_mass p) _) hk₀) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Parseval for position and a single dual test for momentum. The two
bounds are for actual sums and retain the exact momentum scale factor. -/
theorem Control.series (h : Control u d z K) (hk : 1 ≤ K)
    (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1) :
    ∃ A B : ℝ,
      HasSum (fun i => (TensorForm.K i * LatticeAtlas.coefficient (d.2.1.2 - z.2.1.2) i)^2) A ∧
      HasSum (fun i => (LatticeAtlas.coefficient (d.2.2.2 - z.2.2.2) i / TensorForm.K i)^2) B ∧
      A ≤ K^2 * energy u d z ∧
      exp (-(2*z.1))^2 * B ≤ (2*K)^2 * energy u d z := by
  refine ⟨G (displacement d z)^2,_,?_,Slots.test_norm (d.2.2.2 - z.2.2.2),?_,?_⟩
  · rw [G_sq,TorusStaticCurv.energy_pair,displacement]
    exact Osgood.modalSlope_hasSum (d.2.1 - z.2.1)
  · simpa only [mul_pow,Real.sq_sqrt h.pos] using
      pow_le_pow_left₀ (G_nonneg _) h.gradient 2
  · simpa only [mul_pow,Real.sq_sqrt h.pos] using
      pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (G_nonneg _))
        (green_bound h hk hd hz hr) 2

/-- The physical position and dual momentum sums have one common bound
on a closed window, with no mode cutoff and no pair-dependent scale. -/
theorem series_bounds (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K) :
    ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 →
      ∃ S : ℝ, HasSum (fun i =>
        (TensorForm.K i * LatticeAtlas.coefficient (d.2.1.2 - z.2.1.2) i)^2 +
        (LatticeAtlas.coefficient (d.2.2.2 - z.2.2.2) i / TensorForm.K i)^2) S ∧
        S ≤ C * energy u d z := by
  let D := exp (2*(s+a))
  refine ⟨K^2 + (D*(2*K))^2,add_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  intro d hd z hz hr
  obtain ⟨A,B,hA,hB,hq,hp⟩ := (hC d hd z hz hr).series hk (w.inside d hd) (w.inside z hz) hr
  have hB₀ : 0 ≤ B := by
    rw [← hB.tsum_eq]
    exact tsum_nonneg fun _ => sq_nonneg _
  refine ⟨A+B,hA.add hB,?_⟩
  rw [add_mul]
  refine add_le_add hq ?_
  calc
    B ≤ (D * exp (-(2*z.1)))^2 * B :=
      le_mul_of_one_le_left hB₀ (one_le_pow₀ (scale_bound hz))
    _ = D^2 * (exp (-(2*z.1))^2 * B) := by rw [mul_pow,mul_assoc]
    _ ≤ D^2 * ((2*K)^2 * energy u d z) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by rw [mul_pow D, mul_assoc]

/-- A single constant controls the weighted gap pair at every label. -/
theorem weighted_slot_bounds (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K) :
    ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → ∀ i : Index,
      (TensorForm.K i * LatticeAtlas.coefficient (d.2.1.2 - z.2.1.2) i)^2 +
      (LatticeAtlas.coefficient (d.2.2.2 - z.2.2.2) i / TensorForm.K i)^2 ≤
        C * energy u d z := by
  obtain ⟨C,h₀,hs⟩ := series_bounds w hk hC
  refine ⟨C,h₀,?_⟩
  intro d hd z hz hr i
  obtain ⟨S,hS,hb⟩ := hs d hd z hz hr
  exact ((hS.summable.le_tsum i (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
    hS.tsum_eq).trans hb

#print axioms Control.series
#print axioms series_bounds
#print axioms weighted_slot_bounds
end ADM.Quantum.Motion.Moving
