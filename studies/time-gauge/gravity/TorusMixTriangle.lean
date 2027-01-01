import TorusMixCompatibility
import TorusMixRate

/-! # A nonzero omitted wave in the canonical vector field and in actual trajectories -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (Evolution window)

variable {S T : Finset Site} {s r c : ℝ} {n : ℕ}

variable (hn : 0 < n) (hs : pairSites n hn ⊆ S) (ht : waveSites n hn ⊆ T) (h : S ⊆ T)

theorem invisible (hm : Omits S n hn) (x : Coord S) :
    avg (pair (detector n) (field x)) = 0 := by
  rw [detector,wave₃,← ScaleTT.cosine_reflect]
  exact missing_field (waveRay₃ n hn) hm _ _ _

theorem straight (r : ℝ) (a : ℝ) :
    includeData h (initial r (sources hn hs) a) = initial r (up h (sources hn hs)) a := by
  rw [initial,include_apply,map_smul,map_zero,initial]

theorem no_small_velocity (hm : Omits S n hn) (d : Input S) :
    momentum (test hn ht) (includeData h d) = 0 := by
  change coordPair (up h d.2.2) (test hn ht) = 0
  rw [← field_pair,pair_comm,up_field,field_test,invisible hn hm]

private theorem zero_overlap (hm : Omits S n hn) :
    avg (pair (field (test hn ht)) (field (up h (sources hn hs)))) = 0 := by
  rw [field_test,up_field,invisible hn hm]

private theorem contraction :
    avg (bending (field (test hn ht)) (field (up h (sources hn hs)))) = -1 := by
  rw [field_test,up_field,field_sources,detector_trace hn]

variable (v : Chart T s c) (hv : Inside s v.t ((r,0,0) : Input T))

include hv in
theorem third_rate :
    Tendsto (fun a => momentum (test hn ht)
        (Response.flow v (includeData h (initial r (sources hn hs) a))) / a^2)
      (𝓝[≠] 0) (𝓝 (-4/c * Real.exp (-(3*r)))) := by
  have he := projected_force v hv (test hn ht) (up h (sources hn hs))
  rw [contraction,show 4/c * Real.exp (-(3*r)) * -1 = -4/c * Real.exp (-(3*r)) by ring] at he
  simp_rw [straight]
  exact he

include hv ht in
theorem third_reading (hm : Omits S n hn) {ε : ℝ} {γ : ℝ → ℝ → Input T}
    (he : ∀ᶠ a in 𝓝 0, Evolution v (includeData h (initial r (sources hn hs) a)) ε (γ a)) :
    Tendsto (fun a => deriv (fun t => reading v (detector n) (γ a t)) 0 / a^2)
      (𝓝[≠] 0) (𝓝 (-4/c * Real.exp (-(5*r)))) := by
  have hl := measured_force v hv (test hn ht) (up h (sources hn hs))
  rw [contraction,show 4/c * Real.exp (-(5*r)) * -1 = -4/c * Real.exp (-(5*r)) by ring] at hl
  refine hl.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds he] with a ha
  rw [straight] at ha
  rw [← field_test hn ht,(reading_velocity v (zero_overlap hn hs ht h hm) ha).deriv]

include hv ht in
/-- The large-chart vector field is transverse to zero extension, and
all actual evolutions through these initial data acquire a TT momentum
that no chart missing the output ray can reproduce, even by translating. -/
theorem leaves_cutoff (hm : Omits S n hn) :
    ∀ᶠ a in 𝓝[≠] (0:ℝ),
      (∀ w : Input S, Response.flow v (includeData h (initial r (sources hn hs) a)) ≠
        includeData h w) ∧
      ∀ (ε : ℝ) (γ : ℝ → Input T), Evolution v
          (includeData h (initial r (sources hn hs) a)) ε γ →
        deriv (fun t => reading v (detector n) (γ t)) 0 ≠ 0 ∧
        ∀ᶠ t in 𝓝[≠] (0:ℝ), t ∈ window ε ∧
          ∀ (U : Finset Site), Omits U n hn → ∀ (s' : ℝ)
            (u : Chart U s' c) (d : Input U) (z : Point),
            v.P (γ t) ≠ LatticeChart.shifted z (u.P d) := by
  have hf := generated v hv _ _ (zero_overlap hn hs ht h hm) (by rw [contraction]; norm_num)
  filter_upwards [hf] with a ha
  rw [straight]
  refine ⟨fun w hw => ha.1 ?_,?_⟩
  · rw [hw,no_small_velocity hn ht h hm]
  intro ε γ he
  obtain ⟨hd,ht'⟩ := ha.2 ε γ he
  rw [field_test] at hd
  refine ⟨hd,?_⟩
  filter_upwards [ht'] with t hγ
  refine ⟨hγ.1,?_⟩
  intro U hU s' u d z e
  apply hγ.2
  rw [reading,field_test,e,detector_zero hn hU]

#print axioms third_rate
#print axioms third_reading
#print axioms leaves_cutoff
end ADM.Quantum.TorusModuli.Mix
