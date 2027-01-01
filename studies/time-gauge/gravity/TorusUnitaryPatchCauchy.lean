import TorusUnitary

/-! # Patching a strong Cauchy estimate across an interval -/

noncomputable section
namespace ADM.Quantum.TorusUnitary
open Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 750000
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {l : Filter ι} {a δ : ℝ}

namespace Patch
variable {U : ι → ℝ → ℝ → E ≃ₗᵢ[ℂ] E}

/-- Uniformity in both endpoints, for each fixed input vector. -/
def Short (U : ι → ℝ → ℝ → E ≃ₗᵢ[ℂ] E) (l : Filter ι) (a δ : ℝ) : Prop :=
  ∀ x : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l ×ˢ l,
    ∀ s t : ℝ, |s| ≤ a → |t| ≤ a → |t-s| ≤ δ →
      dist (U p.1 s t x) (U p.2 s t x) < ε

/-- The uniformity extends from single vectors to all vectors in a compact set. -/
theorem Short.compact (h : Short U l a δ) {K : Set E} (hK : IsCompact K)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p in l ×ˢ l, ∀ x ∈ K, ∀ s t : ℝ, |s| ≤ a → |t| ≤ a → |t-s| ≤ δ →
      dist (U p.1 s t x) (U p.2 s t x) < ε := by
  obtain ⟨J,_,hJ,hcover⟩ := hK.finite_cover_balls (show 0 < ε/3 by positivity)
  have hr : ∀ᶠ p in l ×ˢ l, ∀ y ∈ J, ∀ s t : ℝ,
      |s| ≤ a → |t| ≤ a → |t-s| ≤ δ →
        dist (U p.1 s t y) (U p.2 s t y) < ε/3 :=
    (eventually_all_finite hJ).mpr fun y _ => h y _ (by positivity)
  filter_upwards [hr] with p hp x hx s t hs ht hst
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcover hx)
  have hxy' := Metric.mem_ball.mp hxy
  refine (dist_triangle4_right _ _ (U p.1 s t y) (U p.2 s t y)).trans_lt ?_
  rw [(U p.1 s t).isometry.dist_eq,(U p.2 s t).isometry.dist_eq]
  linarith [hp y hy s t hs ht hst]

variable [l.NeBot]

/-- Freeze one approximating first leg. Its compact image suffices for uniform
control of the second leg, even though the original intermediate vector varies
with the cutoff. -/
theorem Short.double (h : Short U l a δ)
    (hm : ∀ i r s t x, U i s t (U i r s x) = U i r t x)
    (hc : ∀ i x, Continuous (fun p : ℝ × ℝ => U i p.1 p.2 x)) :
    Short U l a (δ * 2) := by
  intro x ε hε
  obtain ⟨_,hgood,_,hbase,hpair⟩ :=
    eventually_prod_iff.mp (h x (ε/3) (by positivity))
  obtain ⟨i,hi⟩ := hbase.exists
  have hK := (isCompact_Icc (a := -a) (b := a)).prod
    (isCompact_Icc (a := -a) (b := a))
  filter_upwards [hgood.prod_mk hgood,
    h.compact (hK.image (hc i x)) (ε/3) (by positivity)] with p hp hu s t hs ht hst
  let r := (s+t)/2
  have hr : |r| ≤ a := by
    unfold r
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2,
      (abs_le.mp ht).1,(abs_le.mp ht).2]
  have hs' : |r-s| ≤ δ := by
    unfold r
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hst).1,(abs_le.mp hst).2]
  have ht' : |t-r| ≤ δ := by
    unfold r
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hst).1,(abs_le.mp hst).2]
  have h₁ : dist (U p.1 s r x) (U i s r x) < ε/3 := hpair hp.1 hi s r hs hr hs'
  have h₂ : dist (U p.2 s r x) (U i s r x) < ε/3 := hpair hp.2 hi s r hs hr hs'
  have h₃ := hu (U i s r x) ⟨(s,r),⟨abs_le.mp hs,abs_le.mp hr⟩,rfl⟩ r t hr ht ht'
  rw [← hm p.1 s r t x,← hm p.2 s r t x]
  refine (dist_triangle4_right _ _ (U p.1 r t (U i s r x)) (U p.2 r t (U i s r x))).trans_lt ?_
  rw [(U p.1 r t).isometry.dist_eq,(U p.2 r t).isometry.dist_eq]
  linarith

theorem Short.extend (h : Short U l a δ) (hd : 0 < δ)
    (hm : ∀ i r s t x, U i s t (U i r s x) = U i r t x)
    (hc : ∀ i x, Continuous (fun p : ℝ × ℝ => U i p.1 p.2 x)) :
    ∀ x : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l ×ˢ l,
      ∀ s t : ℝ, |s| ≤ a → |t| ≤ a → dist (U p.1 s t x) (U p.2 s t x) < ε := by
  have hpow (n : ℕ) : Short U l a (δ * 2 ^ n) := by
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ,← mul_assoc]; exact ih.double hm hc
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
    (eventually_gt_atTop (2*a/δ))).exists
  have hn' := (div_lt_iff₀ hd).mp hn
  intro x ε hε
  filter_upwards [hpow n x ε hε] with p hp s t hs ht
  refine hp s t hs ht ?_
  exact (abs_sub _ _).trans ((add_le_add ht hs).trans (by linarith))

#print axioms Short.double
#print axioms Short.extend
end Patch

end ADM.Quantum.TorusUnitary
