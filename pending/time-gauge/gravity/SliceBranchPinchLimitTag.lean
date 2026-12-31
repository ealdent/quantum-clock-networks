import SliceBranchPinchLimitBase

/-! # Reading the initial branch from the direct clock output -/
noncomputable section
namespace ADM.Slice.Branch.Pinch
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D r t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

variable {K : End} {n : ℕ} {x y v : Sample.Hilbert} {α ζ : ℂ}

/-- Append to each ordinary outcome the bit computed from its raw value. -/
def inferred (K : End) (n : ℕ) (v : Sample.Hilbert) (k : Bool × Fin (n+1)) : ℝ :=
  if first (Sample.raw n k.2) = k.1 then Sample.prob K n v k.2 else 0

private def wrong (K : End) (n : ℕ) (x : Sample.Hilbert) (b : Bool) (k : Fin (n+1)) : ℝ :=
  if first (Sample.raw n k) = b then 0 else Sample.prob K n x k

private theorem incorrect (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hx : ‖x‖ = 1)
    {b : Bool} (h : 1 - δ ≤ Sample.ev x (Sample.event K n (accurate q₁ q₂ b t η n))) :
    ∑ k, wrong K n x b k ≤ δ := by
  let S := Finset.univ.filter fun k => first (Sample.raw n k) = b
  have hs : accurate q₁ q₂ b t η n ⊆ S :=
    fun _ h' => Finset.mem_filter.mpr ⟨Finset.mem_univ _,((accurate_iff _ _).mp h').1⟩
  have he : 1-δ ≤ ∑ k ∈ S, Sample.prob K n x k := by
    rw [Sample.event_born] at h
    exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg hs fun k _ _ => Sample.prob_nonneg hk hc n x k)
  have hu : (∑ k, wrong K n x b k) + (∑ k ∈ S, Sample.prob K n x k) = 1 := by
    unfold S
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    refine Eq.trans ?_ ((Sample.prob_sum K n x).trans (by rw [hx,one_pow]))
    apply Finset.sum_congr rfl
    intro k _
    unfold wrong
    split <;> simp
  linarith only [hu,he]

private theorem single (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (x y v : Sample.Hilbert) (α ζ : ℂ) (k : Fin (n+1)) :
    |inferred K n v (true,k) - tagged K n x y α ζ (true,k)| +
      |inferred K n v (false,k) - tagged K n x y α ζ (false,k)| ≤
    |Sample.prob K n v k - (‖α‖^2 * Sample.prob K n x k + ‖ζ‖^2 * Sample.prob K n y k)| +
    2 * (‖α‖^2 * wrong K n x true k + ‖ζ‖^2 * wrong K n y false k) := by
  have hx := mul_nonneg (sq_nonneg ‖α‖) (Sample.prob_nonneg hk hc n x k)
  have hy := mul_nonneg (sq_nonneg ‖ζ‖) (Sample.prob_nonneg hk hc n y k)
  cases he : first (Sample.raw n k)
  · simp only [inferred,tagged,wrong,he,Bool.false_eq_true,↓reduceIte,zero_sub,
      abs_neg,abs_of_nonneg hx,mul_zero,add_zero]
    have hi := abs_sub_le (Sample.prob K n v k)
      (‖α‖^2 * Sample.prob K n x k + ‖ζ‖^2 * Sample.prob K n y k)
      (‖ζ‖^2 * Sample.prob K n y k)
    rw [add_sub_cancel_right,abs_of_nonneg hx] at hi
    linarith only [hi]
  · simp only [inferred,tagged,wrong,he,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      zero_sub,abs_neg,abs_of_nonneg hy,mul_zero,zero_add]
    have hi := abs_sub_le (Sample.prob K n v k)
      (‖α‖^2 * Sample.prob K n x k + ‖ζ‖^2 * Sample.prob K n y k)
      (‖α‖^2 * Sample.prob K n x k)
    rw [add_sub_cancel_left,abs_of_nonneg hy] at hi
    linarith only [hi]

/-- The direct readout with its computed branch bit approaches the ideal
tagged distribution if the direct mixture and both pure-arm scores do. -/
theorem infer_mix (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖ζ‖^2 = 1)
    (hp : 1-δ ≤ Sample.ev x (Sample.event K n (accurate q₁ q₂ true t η n)))
    (hn : 1-δ ≤ Sample.ev y (Sample.event K n (accurate q₁ q₂ false t η n)))
    (hm : ∑ k, |Sample.prob K n v k -
      (‖α‖^2 * Sample.prob K n x k + ‖ζ‖^2 * Sample.prob K n y k)| < δ) :
    ∑ k, |inferred K n v k - tagged K n x y α ζ k| < 3*δ := by
  have hs := incorrect hk hc hx hp
  have ht := incorrect hk hc hy hn
  have hu := add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg ‖α‖))
    (mul_le_mul_of_nonneg_left ht (sq_nonneg ‖ζ‖))
  rw [← add_mul,hw,one_mul] at hu
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ => single hk hc x y v α ζ k) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum]
  linarith only [hm,hu]


/-- The two pure-arm instances already supply the sign tests needed to
compare the full labeled law of the direct measurement. -/
theorem infer_resolved (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hj : ∀ α ζ : ℂ, ‖α‖^2 + ‖ζ‖^2 = 1 →
      Resolved K n x y (normalized (α • x + ζ • y)) α ζ
        (accurate q₁ q₂ true t η n) (accurate q₁ q₂ false t η n) δ)
    (hw : ‖α‖^2 + ‖ζ‖^2 = 1) :
    ∑ k, |inferred K n (normalized (α • x + ζ • y)) k - tagged K n x y α ζ k| < 3*δ := by
  have hl := (hj 1 0 (by norm_num)).left
  have hr := (hj 0 1 (by norm_num)).right
  simp only [one_smul,zero_smul,add_zero,normalized,hx,Complex.ofReal_one,inv_one,
    norm_one,one_pow] at hl
  simp only [one_smul,zero_smul,zero_add,normalized,hy,Complex.ofReal_one,inv_one,
    norm_one,one_pow] at hr
  refine infer_mix (q₁ := q₁) (q₂ := q₂) (t := t) (η := η) hk hc hx hy hw ?_ ?_
    (hj α ζ hw).law
  · linarith only [(abs_lt.mp hl).1]
  · linarith only [(abs_lt.mp hr).1]

#print axioms infer_resolved

theorem triangle {ι : Type} [Fintype ι] (f g p : ι → ℝ)
    {c d : ℝ} (hf : ∑ i, |f i - p i| < c) (hg : ∑ i, |g i - p i| < d) :
    ∑ i, |f i - g i| < c+d := by
  refine lt_of_le_of_lt ?_ (add_lt_add hf hg)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [abs_sub_comm (g i)]; exact abs_sub_le _ _ _

/-- Both comparisons refer to the same preparation and the same late bin.
The only operational difference is whether an early projection is made. -/
structure Agreement (P : End) (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (K : End)
    (n : ℕ) (v : Sample.Hilbert) (δ : ℝ) : Prop where
  bins : ∑ k, |Sample.prob K n (U v) k - Sample.ev v (pinched P U K n k)| < δ
  joint : ∑ k, |inferred K n (U v) k - Sample.ev v (recorded P U K n k)| < δ

theorem compare {P : End} {U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert}
    (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hd : 0 < δ)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖ζ‖^2 = 1)
    (hclose : Close P U K n x y (normalized (α • x + ζ • y)) α ζ δ)
    (hj : ∀ ξ z : ℂ, ‖ξ‖^2 + ‖z‖^2 = 1 →
      Resolved K n (U x) (U y) (normalized (ξ • U x + z • U y)) ξ z
        (accurate q₁ q₂ true t η n) (accurate q₁ q₂ false t η n) δ) :
    Agreement P U K n (normalized (α • x + ζ • y)) (4*δ) := by
  have he : U (normalized (α • x + ζ • y)) = normalized (α • U x + ζ • U y) := by
    unfold normalized
    rw [map_smul,← LinearIsometryEquiv.norm_map U (α • x + ζ • y),map_add,map_smul,map_smul]
  constructor
  · simp_rw [he]
    exact (triangle _ _ _ (hj α ζ hw).law hclose.bins).trans_le (by linarith only [hd])
  · simp_rw [he]
    exact (triangle _ _ _ (infer_resolved hk hc ((U.norm_map x).trans hx)
      ((U.norm_map y).trans hy) hj hw) hclose.joint).trans_eq (by ring)

#print axioms compare
#print axioms infer_mix
end ADM.Slice.Branch.Pinch
