import TorusCanonicalShearGateMovingLaunch

/-! # Uniform localization on the full closed kick and time rectangle -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
open Readout (pointer)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {s c a T ε p h t d δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {Γ : ℝ → ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {E : Fock.Lift.Scheme} {J : Reserve E} {R : ℕ} {w : Window u a}
  {K : Set Fock.Space} {M : ℕ → Marks}

namespace Counter

/-- A bad sequence would define a single moving input. At repeated values of h
use any occurrence in the subsequence. No continuity of the test is needed. -/
private theorem compact_moving {X : Type} [MetricSpace X] {S : Set X}
    (hS : IsCompact S) (P : ℝ → X → Prop)
    (good : ∀ z ∈ S, ∀ v : ℝ → X, Tendsto v (𝓝[>] 0) (𝓝 z) →
      ∀ᶠ h : ℝ in 𝓝[>] 0, v h ∈ S → P h (v h)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ S, P h y := by
  classical
  by_contra hbad
  have hf : ∃ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ ∃ y ∈ S, ¬ P h y := by
    have hh : ∃ᶠ h : ℝ in 𝓝[>] 0, ¬ ∀ y ∈ S, P h y := not_eventually.mp hbad
    push_neg at hh
    exact Eventually.and_frequently self_mem_nhdsWithin hh
  obtain ⟨b,h₀,hb⟩ := exists_seq_forall_of_frequently hf
  choose y hy hy' using fun n => (hb n).2
  obtain ⟨z,hz,φ,hφ,hl⟩ := hS.tendsto_subseq hy
  let v (h : ℝ) := if e : ∃ n, b (φ n) = h then y (φ e.choose) else z
  have hv : Tendsto v (𝓝[>] 0) (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hl η hη)
    have hfin : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n ∈ Finset.range N, h < b (φ n) :=
      (eventually_all_finite (Finset.range N).finite_toSet).mpr fun n _ =>
        (eventually_lt_nhds (hb (φ n)).1).filter_mono nhdsWithin_le_nhds
    filter_upwards [hfin] with h hh
    unfold v
    split
    · rename_i e
      apply hN
      exact le_of_not_gt fun hlt => (hh _ (Finset.mem_range.mpr hlt)).ne e.choose_spec.symm
    · simpa only [dist_self] using hη
  obtain ⟨n,hn⟩ := ((h₀.comp hφ.tendsto_atTop).eventually (good z hz v hv)).exists
  have e : ∃ m, b (φ m) = b (φ n) := ⟨n,rfl⟩
  change v (b (φ n)) ∈ S → P (b (φ n)) (v (b (φ n))) at hn
  rw [show v (b (φ n)) = y (φ e.choose) by unfold v;rw [dif_pos e]] at hn
  apply hy' (φ e.choose)
  rw [e.choose_spec]
  exact hn (hy _)

open TorusAtlas.Homogeneous (signal reading_exact)

theorem Fan.pointer_limit (f : Fan u a j d T ε Γ) (hp : |p| ≤ d) (ht : |t| ≤ T)
    {v : ℝ → ℝ × ℝ} (hv : Tendsto v (𝓝[>] 0) (𝓝 (p,t))) :
    Tendsto (fun h => pointer u a (Γ (v h).1) j (v h).2 - pointer u a (Γ p) j (v h).2)
      (𝓝[>] 0) (𝓝 0) := by
  let F (y : TorusAtlas.State) : ℝ := a⁻¹ * y.2.1.1 j
  have hF : Continuous F := by unfold F;fun_prop
  have h₁ := (f.continuous p t hp ht).tendsto.comp hv
  have h₂ := (f.continuous p t hp ht).tendsto.comp
    ((tendsto_const_nhds (x:=p)).prodMk_nhds hv.snd_nhds)
  have he := ((hF.tendsto _).comp h₁).sub ((hF.tendsto _).comp h₂)
  rw [sub_self] at he
  have hi := (f.rays p hp).segment.solution.inside t
    (abs_lt.mp (ht.trans_lt (f.rays p hp).segment.margin))
  refine he.congr' ?_
  filter_upwards [h₁.eventually hi.nhds,h₂.eventually hi.nhds] with h hh hh'
  change TorusAtlas.Ball s u.t (Γ (v h).1 (v h).2) at hh
  change TorusAtlas.Ball s u.t (Γ p (v h).2) at hh'
  simp only [pointer,TorusAtlas.Homogeneous.signal,reading_exact hh,reading_exact hh']
  rfl

theorem Fan.compact (f : Fan u a j d T ε Γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (J : Reserve E) (R : ℕ) (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ p, |p| ≤ d → ∀ t, |t| ≤ T → ∀ x ∈ K,
      ‖sampleAt w β ρ j h t (pre J R a ρ j p h x) -
        (pointer u a (Γ p) j t:ℂ) • pre J R a ρ j p h x‖ < δ := by
  let P (h : ℝ) (z : ℝ × ℝ) := ∀ x ∈ K,
    ‖sampleAt w β ρ j h z.2 (pre J R a ρ j z.1 h x) -
      (pointer u a (Γ z.1) j z.2:ℂ) • pre J R a ρ j z.1 h x‖ < δ
  suffices ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z ∈ Icc (-d) d ×ˢ Icc (-T) T, P h z by
    filter_upwards [this] with h hh p hp t ht
    exact hh (p,t) ⟨abs_le.mp hp,abs_le.mp ht⟩
  apply compact_moving (isCompact_Icc.prod isCompact_Icc)
  rintro ⟨p,t⟩ ⟨hp,ht⟩ v hv
  have q := f.rays p (abs_le.mpr hp)
  let D (h : ℝ) := pre J R a ρ j (v h).1 h
  let B (h t : ℝ) := (sampleAt w β ρ j h t).comp (D h).toContinuousLinearMap -
    (pointer u a (Γ p) j t:ℂ) • (D h).toContinuousLinearMap
  have hB (h t : ℝ) (ht : |t| ≤ T) (x : Fock.Space) : ‖B h t x‖ ≤ 2*‖x‖ := by
    change ‖sampleAt w β ρ j h t (D h x) - (pointer u a (Γ p) j t : ℂ) • D h x‖ ≤ _
    have hr : ‖(pointer u a (Γ p) j t:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (q.bound w ht).trans (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have he := add_le_add ((sampleAt w β ρ j h t).le_of_opNorm_le
      (sampleAt_norm w β ρ j h t) (D h x)) (mul_le_mul_of_nonneg_right hr (norm_nonneg (D h x)))
    exact he.trans_eq (by rw [(D h).norm_map];ring)
  have h₁ := basis_to_compact B hB (fun μ _ => moving_one hv.fst_nhds q w hb β ρ J R μ)
    hK (half_pos hδ)
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Fock.Space => x) K)
  have h₂ := (f.pointer_limit (abs_le.mpr hp) (abs_le.mpr ht) hv).abs.mul_const (|A|+1)
  rw [abs_zero,zero_mul] at h₂
  filter_upwards [h₁,h₂.eventually (gt_mem_nhds (half_pos hδ))] with h hh he hs x hx
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((pointer u a (Γ p) j (v h).2:ℂ) • D h x) _).trans_lt ?_
  refine (add_lt_add (hh (v h).2 (abs_le.mpr hs.2) x hx) ?_).trans_eq (add_halves δ)
  change ‖_ - _ • D h x‖ < _
  rw [norm_sub_rev,← sub_smul,norm_smul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,LinearIsometry.norm_map]
  exact (mul_le_mul_of_nonneg_left ((hA x hx).trans ((le_abs_self A).trans
    (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _)).trans_lt he

#print axioms Fan.pointer_limit
#print axioms Fan.compact
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
