import GraphSkewData
import GraphSkewRule
import GraphCurvatureWitness

/-! # A small test in every large band detects the skew row -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}
    {P : Mode.Sector s d} {z a b c e : Ω → ℕ → ℂ}

variable {X C : Type} [TopologicalSpace X] [Fintype C] {W : X → Vec ℂ} {K : ℂ}

variable {L : D → ℂ}

theorem Rule.limit {t : ℕ → D} {u : Lp ℂ 2 μ} (h : Rule s d L)
    (hs : ∀ p, Tendsto (fun n => s.J (p*t n)) atTop (𝓝 0))
    (hn : u ≠ 0) (hu : Tendsto (Mode.average (fun n => d (t n))) atTop (𝓝 u)) :
    ∃ p : D, ∃ T : ℂ, T ≠ 0 ∧ Tendsto (Marker.mean (fun n => L (p*t n))) atTop (𝓝 T) := by
  have hp : ∃ p, ⟪s.J p,u⟫_ℂ ≠ 0 := by
    by_contra! h₀
    apply hn
    apply s.toTests.ext
    intro p
    rw [←inner_conj_symm,h₀,inner_zero_left,map_zero]
  obtain ⟨p,hp⟩ := hp
  refine ⟨star p,_,hp,?_⟩
  have ht : Tendsto (fun n => s.J (t n)) atTop (𝓝 0) := by simpa using hs 1
  have hz : Tendsto (fun n => s.J (star (t n))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply Tendsto.congr' _ (show Tendsto (fun n => ‖s.J (t n)‖) atTop (𝓝 0)
      from by simpa using ht.norm)
    filter_upwards with n
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ),←inner_self_eq_norm_sq (𝕜:=ℂ),s.pair,s.pair,
      star_star,mul_comm]
  have h₁ := (tendsto_const_nhds (x:=s.J p)).inner (𝕜:=ℂ) hu
  simp only [Mode.average_inner] at h₁
  have h₂ := hz.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=d (star p)))
  rw [inner_zero_left] at h₂
  have hh := h₁.add h₂.cesaro_smul
  rw [add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Marker.mean]
  rw [←smul_add,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [h,star_star]

theorem Rule.growth {t : ℕ → D} {u : Lp ℂ 2 μ} (h : Rule s d L)
    (hs : ∀ p, Tendsto (fun n => s.J (p*t n)) atTop (𝓝 0))
    (hn : u ≠ 0) (hh : Tendsto (Mode.average (fun n => d (t n))) atTop (𝓝 u)) :
    Unbounded s L := by
  obtain ⟨p,T,hT,ht⟩ := h.limit hs hn hh
  intro R _
  by_contra! hc
  have hz : Tendsto (fun n => L (p*t n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hc _) (by simpa using (hs p).norm.const_mul R)
  exact hT (tendsto_nhds_unique ht hz.cesaro_smul)

theorem Rays.pairing_limit {m : ℕ} (w : Rays P z a b c e) (h : Rule s d L)
    (hn : ¬∀ᵐ x ∂μ, Marker.atoms (response (a x) (b x) (c x) (e x)) (z x) m = 0) :
    ∃ p : D, ∃ T : ℂ, T ≠ 0 ∧
      Tendsto (Marker.mean (fun n => L (p*w.test m n))) atTop (𝓝 T) := by
  obtain ⟨y,hne,hy⟩ := w.detected hn
  exact h.limit (fun p => w.small p m) hne hy

namespace Survey
variable [IsProbabilityMeasure μ] (v : Survey s d C K W)
include v

theorem witness (h : Rule s d L) (ho : ∃ y, W y ≠ 0) :
    ∃ k p r m t, p ≠ r ∧ ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      (∀ n : ℕ, ‖s.J (t*(v.rays k p r).test m n)‖ ≤ (n:ℝ)⁻¹*B) ∧
      ∀ᶠ j : ℕ in atTop, ∃ n, j ≤ n ∧ n < j+j ∧ ε < ‖L (t*(v.rays k p r).test m n)‖ := by
  obtain ⟨k,p,r,m,hne,hz⟩ := v.signal ho
  obtain ⟨t,T,hT,ht⟩ := (v.rays k p r).pairing_limit (m:=m) h hz
  obtain ⟨B,hB,hb⟩ := (v.rays k p r).size t m
  obtain ⟨ε,hε,he⟩ := Curvature.shell hT ht
  exact ⟨k,p,r,m,t,hne,B,ε,hB,hε,hb,he⟩

theorem unbounded (h : Rule s d L) (ho : ∃ y, W y ≠ 0) : Unbounded s L := by
  obtain ⟨k,p,r,m,_,hz⟩ := v.signal ho
  obtain ⟨y,hne,hy⟩ := (v.rays k p r).detected (m:=m) hz
  exact h.growth (fun a => (v.rays k p r).small a m) hne hy

theorem bounded_iff (h : Rule s d L) (hd : (∀ y, W y = 0) → ∀ p, d p = 0) :
    (∃ u, ∀ p, L p = ⟪u,s.J p⟫_ℂ) ↔ ∀ y, W y = 0 := by
  constructor
  · intro hu y
    by_contra he
    exact (v.unbounded h ⟨y,he⟩).no_vector hu
  · intro he
    exact ⟨0,fun p => by rw [h.zero (hd he),inner_zero_left]⟩

end Survey

#print axioms Rule.limit
#print axioms Rule.growth
#print axioms Rays.pairing_limit
#print axioms Survey.witness
#print axioms Survey.unbounded
#print axioms Survey.bounded_iff

end ADM.GraphKinematics.Skew
