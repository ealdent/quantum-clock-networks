import TorusSectorProductBinary

/-! # Fixed finite strings of bounded continuous physical observables -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate Real
open Osgood (Probe)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {K : Set Labels} {ψ : ℝ → ↥neutral}

def Test.identity : Test where
  f _ := 1
  cont := continuous_const
  bounded := ⟨1,fun _ => by simp⟩
  inv _ _ _ := rfl

theorem Test.identity_op (h : ℝ) : Test.identity.op h = 1 := by
  let P : Probe AllMode := ⟨fun _ => 1,measurable_const,1,fun _ => by simp⟩
  have he : (Test.identity.toProbe.dilate √h).op = P.op := Probe.same (fun _ => rfl)
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (Test.identity.toProbe.dilate √h).op x.val = x.val
  rw [he,show P.op = 1 from operator_one AllMode,ContinuousLinearMap.one_apply]

/-- Pointwise product, with the empty list giving the constant one. -/
def Test.word (W : List Test) : Test := W.foldr Test.product Test.identity

theorem Test.word_value (W : List Test) (z : Labels) :
    (Test.word W).f z = (W.map fun F => F.f z).prod := by
  induction W with
  | nil => rfl
  | cons F W ih => exact congrArg (F.f z * ·) ih

/-- Ordered product on the neutral space. The rightmost operator acts first. -/
def Test.wordOp (W : List Test) (h : ℝ) : End := (W.map fun F => F.op h).prod

/-- The induction always applies binary multiplicativity to the original supported input. -/
theorem Supported.word (hp : Supported K ψ) (hk : IsCompact K) (W : List Test) :
    Tendsto (fun h => ‖Test.wordOp W h (ψ h) - (Test.word W).op h (ψ h)‖)
      (𝓝[>] 0) (𝓝 0) := by
  induction W with
  | nil =>
    simp only [Test.wordOp,Test.word,List.map_nil,List.prod_nil,List.foldr_nil,Test.identity_op,
      sub_self,norm_zero]
    exact tendsto_const_nhds
  | cons F W ih =>
    have ht := (ih.const_mul F.bounded.choose).add (hp.product hk F (Test.word W))
    rw [mul_zero,zero_add] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) ht
    change ‖F.op h (Test.wordOp W h (ψ h)) - (F.product (Test.word W)).op h (ψ h)‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F.op h ((Test.word W).op h (ψ h))) _).trans
      (add_le_add ?_ le_rfl)
    rw [← map_sub]
    exact (F.op h).le_of_opNorm_le (physical_norm _ (scaled_measurable F.cont.measurable h)
      (scaled_bound F.bounded.choose_spec h) (scaled_invariant F.inv h)) _

theorem Supported.word_perm (hp : Supported K ψ) (hk : IsCompact K)
    {U V : List Test} (hw : U.Perm V) :
    Tendsto (fun h => ‖Test.wordOp U h (ψ h) - Test.wordOp V h (ψ h)‖)
      (𝓝[>] 0) (𝓝 0) := by
  have he : Test.word U = Test.word V := by
    apply Test.eq_of_values
    intro z
    rw [Test.word_value,Test.word_value]
    exact (hw.map (fun F => F.f z)).prod_eq
  have ht := hp.word hk U
  rw [he] at ht
  exact common_target ht (hp.word hk V)

private theorem transfer_bound {u v : ℝ → ↥neutral} {C : ℝ}
    (hu : Tendsto (fun h => ‖u h - v h‖) (𝓝[>] 0) (𝓝 0))
    (hv : ∀ r > C, ∀ᶠ h in 𝓝[>] (0:ℝ), ‖v h‖ < r) :
    ∀ r > C, ∀ᶠ h in 𝓝[>] (0:ℝ), ‖u h‖ < r := by
  intro r hr
  obtain ⟨t,ht,ht'⟩ := exists_between hr
  filter_upwards [hu.eventually (gt_mem_nhds (sub_pos.mpr ht')),hv t ht] with h hd hb
  exact (norm_le_norm_sub_add (u h) (v h)).trans_lt
    ((add_lt_add hd hb).trans_eq (sub_add_cancel r t))

/-- The sharp supported bound for a string is determined by the pointwise product on K. -/
theorem exact_word_bound (hk : IsCompact K) (W : List Test) {C : ℝ} (hC : 0 ≤ C) :
    (∀ z ∈ K, |(W.map fun F => F.f z).prod| ≤ C) ↔
    ∀ ψ : ℝ → ↥neutral, Supported K ψ →
      ∀ r > C, ∀ᶠ h in 𝓝[>] (0:ℝ), ‖Test.wordOp W h (ψ h)‖ < r := by
  simp_rw [← Test.word_value]
  rw [exact_bound _ hC]
  constructor
  · exact fun hf ψ hp => transfer_bound (hp.word hk W) (hf ψ hp)
  intro hf ψ hp
  apply transfer_bound _ (hf ψ hp)
  simpa only [norm_sub_rev] using hp.word hk W

#print axioms Supported.product
#print axioms Supported.commutator
#print axioms Test.identity_op
#print axioms Test.word_value
#print axioms Supported.word
#print axioms Supported.word_perm
#print axioms exact_word_bound

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
