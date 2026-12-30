import TorusGravitonEdgeDecode

/-! # Uniform robustness when the true set only accumulates at launch -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Filter Set
open scoped Classical Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {K L : Set Parameters} {p q : Parameters} {F : Parameters → ℝ} {ε : ℝ}

/-- Resolution and even the complete report rule may change with the tolerance.
The noise is arbitrary subject to the indicated coordinate error. -/
def Robust (L : Set Parameters) (F : Parameters → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ D : (Channel → ℝ) → ℝ, ∀ p ∈ L,
    ∀ r : Channel → ℝ, (∀ j, |r j - signature p j| < η) → |D r - F p| < ε

theorem Robust.fibre (h : Robust L F) (hc : closure L = K)
    (hn : ∀ p ∈ K, p.1 ≠ 0) (hF : ContinuousOn F K)
    (hp : p ∈ K) (hq : q ∈ K) (he : signature p = signature q) : F p = F q := by
  have hs : ContinuousOn signature K := signature_cont.mono fun p hp => hn p hp
  have hsub : L ⊆ K := hc ▸ subset_closure
  by_contra hneq
  have hd := abs_pos.mpr (sub_ne_zero.mpr hneq)
  let ε := |F p - F q| / 3
  obtain ⟨η,hη,D,hD⟩ := h ε (by unfold ε; positivity)
  have bound (a : Parameters) (ha : a ∈ K) : |D (signature a) - F a| ≤ ε := by
    letI : NeBot (𝓝[L] a) := mem_closure_iff_nhdsWithin_neBot.mp (hc.symm ▸ ha)
    have h₁ : Tendsto F (𝓝[L] a) (𝓝 (F a)) := (hF a ha).mono hsub
    have h₂ : Tendsto signature (𝓝[L] a) (𝓝 (signature a)) := (hs a ha).mono hsub
    refine le_of_tendsto ((tendsto_const_nhds.sub h₁).abs) ?_
    filter_upwards [self_mem_nhdsWithin,h₂.eventually (Metric.ball_mem_nhds _ hη)]
      with b hb hd'
    change dist (signature b) (signature a) < η at hd'
    rw [dist_comm,dist_pi_lt_iff hη] at hd'
    exact (hD b hb (signature a) (fun j => by simpa only [Real.dist_eq] using hd' j)).le
  have ha := bound p hp
  have hb := bound q hq
  rw [he,abs_sub_comm] at ha
  have ht := (abs_sub_le (F p) (D (signature q)) (F q)).trans (add_le_add ha hb)
  unfold ε at ht
  linarith

/-- Even omitting every launch point is insufficient if two distinct
launch limits of the true set require different outputs. -/
theorem robust_iff (hK : IsCompact K) (hc : closure L = K) (hn : ∀ p ∈ K, p.1 ≠ 0)
    (hF : ContinuousOn F K) :
    Robust L F ↔
      ∀ p ∈ K, ∀ q ∈ K, p.2.1 = p.2.2 → q.2.1 = q.2.2 → F p = F q := by
  constructor
  · intro h p hp q hq h₁ h₂
    exact h.fibre hc hn hF hp hq
      ((signature_iff (hn _ hp) (hn _ hq)).mpr (.inr ⟨h₁,h₂⟩))
  · intro hz ε he
    obtain ⟨η,hη,hd⟩ := calibrate_on hK hn hK Subset.rfl hF hz he
    have hsub : L ⊆ K := hc ▸ subset_closure
    exact ⟨η,hη,fun r => F (read K r),fun p hp => hd p (hsub hp)⟩

#print axioms Robust.fibre
#print axioms robust_iff

/-- Finite random outcomes need no deterministic noise model. For
continuous probabilities agreeing at launch, uniform success above
one half with positive margin on L already forces constancy on all
launch points of its closure. Each experiment may have its own margin. -/
theorem launch_limit {A : Type*} {ι : A → Type*} [∀ a, Fintype (ι a)]
    (μ : ∀ a, Parameters → ι a → ℝ) (D : ∀ a, ι a → ℝ)
    (hc : closure L = K) (hF : ContinuousOn F K)
    (hm : ∀ a i, ContinuousOn (fun p => μ a p i) K)
    (hn : ∀ a p, p ∈ K → ∀ i, 0 ≤ μ a p i)
    (h1 : ∀ a p, p ∈ K → ∑ i, μ a p i = 1)
    (he : ∀ a, ∀ p ∈ K, ∀ q ∈ K, p.2.1 = p.2.2 → q.2.1 = q.2.2 → μ a p = μ a q)
    (hgood : ∀ ε : ℝ, 0 < ε → ∃ a, ∃ δ : ℝ, δ < 1 / 2 ∧ ∀ p ∈ L,
      (∑ i ∈ Finset.univ.filter (fun i => ε ≤ |D a i - F p|), μ a p i) ≤ δ) :
    ∀ p ∈ K, ∀ q ∈ K, p.2.1 = p.2.2 → q.2.1 = q.2.2 → F p = F q := by
  have hsub : L ⊆ K := hc ▸ subset_closure
  intro p hp q hq hp₀ hq₀
  refine launch_constant (K:=K) (F:=F) (fun a => μ a p) D
    (fun a => hn a p hp) (fun a => h1 a p hp) ?_ p hp q hq hp₀ hq₀
  intro ε hε
  obtain ⟨a,δ,hδ,ha⟩ := hgood (ε/2) (half_pos hε)
  refine ⟨a,fun q hq hq₀ => ?_⟩
  let S := Finset.univ.filter fun i => ε ≤ |D a i - F q|
  change ∑ i ∈ S, μ a p i < 1/2
  rw [he a p hp q hq hp₀ hq₀]
  letI : NeBot (𝓝[L] q) := mem_closure_iff_nhdsWithin_neBot.mp (hc.symm ▸ hq)
  have hs : ContinuousOn (fun v => ∑ i ∈ S, μ a v i) K :=
    continuousOn_finset_sum S fun i _ => hm a i
  have ht : Tendsto F (𝓝[L] q) (𝓝 (F q)) := (hF q hq).mono hsub
  refine lt_of_le_of_lt (le_of_tendsto ((hs q hq).mono hsub) ?_) hδ
  filter_upwards [self_mem_nhdsWithin,ht.eventually (Metric.ball_mem_nhds _ (half_pos hε))]
    with v hv hf
  change dist (F v) (F q) < ε/2 at hf
  rw [Real.dist_eq] at hf
  refine le_trans ?_ (ha v hv)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hn a v (hsub hv) i)
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩
  have hq' : ε ≤ |D a i - F q| := (Finset.mem_filter.mp hi).2
  linarith [abs_sub_le (D a i) (F v) (F q)]

#print axioms launch_limit

end ADM.Quantum.Osgood.Pair.Edge
