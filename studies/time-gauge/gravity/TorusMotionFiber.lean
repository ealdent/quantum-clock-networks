import TorusMotionBalance

/-! # Strong and weak momentum estimates on the same neighborhood -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}
open TorusAtlas.Local (JointAt)
open TorusAtlas (weaken)
open TorusLapse (Cap)
variable {ε : ℝ} {F : Input → R}

/-- The full solved momentum, including its infinite complementary part. -/
structure Fiber (u : Atlas s c) (K : ℝ) : Prop where
  unit : 1 ≤ K
  absorbed : ∀ᶠ d in 𝓝 (center s), Absorbed u d K
  solved : ∀ᶠ d in 𝓝 (center s), M (waveP u d) ≤ K * waveSize d
  free : ∀ᶠ d in 𝓝 (center s),
    M (freeP d) ≤ K * (sqrt (excess u d) + H2 (waveQ d))
  change : ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 →
    M (waveP u p.1 - waveP u p.2) ≤ K * ‖p.1 - p.2‖ * waveSize p.2

theorem fiber (u : Atlas s c) : ∃ K : ℝ, Fiber u K := by
  obtain ⟨K,hk,h⟩ := strongData u
  obtain ⟨C,_,hb,hd⟩ := strong h hk
  refine ⟨max K C,hk.trans (le_max_left _ _),
    h.absorbed.mono (fun _ hx => hx.mono (le_max_left _ _)),?_,?_,?_⟩
  · exact hb.mono fun d h₁ =>
      h₁.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (size_nn d))
  · exact hb.mono fun d h₁ => h₁.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (Real.sqrt_nonneg _) (H2_nonnegative _)))
  · filter_upwards [hd] with p h₁ hw hv
    exact (h₁ hw hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (size_nn _))

theorem Fiber.lower_cost {K : ℝ} (h : Fiber u K) :
    ∀ᶠ d in 𝓝 (center s),
      |restTerm u d| ≤ (2+K)*K * sqrt (excess u d) * waveSize d := by
  have hp := zero_lt_one.trans_le h.unit
  filter_upwards [h.absorbed,restTerm_bound u h.solved] with d hd ht
  exact ht.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd.gradient (by positivity : 0 ≤ 2+K))
      (size_nn d)).trans_eq (by ring))

theorem Fiber.lower_change {K : ℝ} (h : Fiber u K) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 →
      |restTerm u p.1 - restTerm u p.2| ≤ C * ‖p.1 - p.2‖ * waveSize p.2 *
        (sqrt (excess u p.2) + ‖p.1 - p.2‖ * waveSize p.2) := by
  have hp := zero_lt_one.trans_le h.unit
  obtain ⟨C,hc,ht⟩ := restTerm_diff u h.solved h.change h.unit
  refine ⟨C*K,by positivity,?_⟩
  filter_upwards [ht,h.absorbed.prod_nhds h.absorbed] with p hd ha hw hv
  have he := ha.2.gradient.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (norm_nonneg (p.1-p.2)) (size_nn p.2))) hp.le)
  exact (hd hw hv).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C * ‖p.1-p.2‖))
      (size_nn p.2)).trans_eq (by ring))

#print axioms fiber
#print axioms Fiber.lower_cost
#print axioms Fiber.lower_change

end ADM.Quantum.Motion
