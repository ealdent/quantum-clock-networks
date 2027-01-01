import TorusCanonicalRadiationBase

/-! # Independent thresholds for frequency reserves and signed labels -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open AntiWick.Infinite (neutral End)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve dynamics_law)
open ADM.Slice.WaveSharp (phase phase_norm phase_add)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {E : Fock.Lift.Scheme} {K K' : Set Fock.Space} {ε C : ℝ}

/-- The compact tube swept out by the limiting free group. -/
def radiationTube (M : ℝ) (K : Set Fock.Space) : Set Fock.Space :=
  (fun p : ℝ × Fock.Space => Fock.flow p.1 p.2) '' (Icc (-M) M ×ˢ K)

theorem radiationTube_compact (M : ℝ) (hK : IsCompact K) :
    IsCompact (radiationTube M K) :=
  (isCompact_Icc.prod hK).image Fock.flow_law.joint

theorem radiationTube_mem {M r : ℝ} (hr : |r| ≤ M) {x : Fock.Space} (hx : x ∈ K) :
    Fock.flow r x ∈ radiationTube M K :=
  ⟨(r,x),⟨abs_le.mp hr,hx⟩,rfl⟩

theorem radiate_mem {M r : ℝ} (hr : |r| ≤ M)
    {B : Fock.Space →L[ℂ] Fock.Space} {x : Fock.Space} (hx : B (Fock.flow r x) ∈ K) :
    radiate r B x ∈ radiationTube M K :=
  radiationTube_mem (by rwa [abs_neg]) hx

/-- The same pair of thresholds works simultaneously for all bounded
operations whose target vectors after the forward free motion lie in K'. -/
theorem radiate_compact (M C : ℝ) (J : Reserve E)
    (hK : IsCompact K) (hK' : IsCompact K') (he : 0 < ε) :
    ∀ᶠ rl : ℕ × Finset (Multiset WaveMode) in atTop, ∀ x ∈ K, ∀ r, |r| ≤ M →
      ∀ U : Physical, (∀ y, phase (E.fee rl.1 * r) • U (J.physical rl.1 y) =
        J.physical rl.1 (Fock.Lift.dynamics E rl.1 r y)) →
      ∀ B : Fock.Space →L[ℂ] Fock.Space, ‖B‖ ≤ C → B (Fock.flow r x) ∈ K' →
        ‖observe U (carrierOp J rl.1 rl.2 B).val (J.physical rl.1 x) -
          J.physical rl.1 (radiate r B x)‖ < ε := by
  let η := ε / (|C| + 2)
  have hη : 0 < η := by unfold η; positivity
  have h := J.uniform_compact ((isCompact_Icc (a := -M) (b := M)).prod
    (hK.union (radiationTube_compact M hK')))
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp h _ hη)
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1
    (carrierOp_compact C (radiationTube_compact M hK) hK' hη)
  filter_upwards [eventually_ge_atTop (R₀,L₀)] with rl hrl x hx r hr U hu B hb hBx
  have hp (y : Fock.Space) (hy : y ∈ K ∪ radiationTube M K') :
      ‖Fock.Lift.dynamics E rl.1 r y - Fock.flow r y‖ < η := by
    have hd := hR₀ rl.1 hrl.1 (r,y) ⟨abs_le.mp hr,hy⟩
    rw [dist_comm,dist_eq_norm] at hd
    exact hd
  have hg := hL₀ rl.2 hrl.2 J rl.1 B hb _ (radiationTube_mem hr hx) hBx
  have hm := mul_le_mul ((carrierOp_norm J rl.1 rl.2 B).trans (hb.trans (le_abs_self C)))
    (hp x (Or.inl hx)).le (norm_nonneg _) (abs_nonneg _)
  refine (radiate_estimate J rl.1 U r hu _ B x).trans_lt
    ((add_lt_add (add_lt_add_of_le_of_lt hm hg) (hp _ (Or.inr (radiate_mem hr hBx)))).trans_eq ?_)
  rw [show |C| * η + η + η = (|C| + 2) * η by ring]
  exact mul_div_cancel₀ ε (by positivity : |C| + 2 ≠ 0)


variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
  {B : T → Fock.Space →L[ℂ] Fock.Space}

/-- Inputs may vary jointly with the choice of operation. -/
theorem radiation_family_image (hb : ∀ i, ‖B i‖ ≤ C)
    (hc : ∀ x, Continuous (fun i => B i x)) (hK : IsCompact K) :
    IsCompact ((fun z : T × Fock.Space => B z.1 z.2) '' (univ ×ˢ K)) := by
  refine (isCompact_univ.prod hK).image (continuous_iff_continuousAt.mpr fun p => ?_)
  refine (((hc p.2).comp continuous_fst).tendsto p).congr_dist ?_
  have ht : Tendsto (fun z : T × Fock.Space => C * dist p.2 z.2) (𝓝 p) (𝓝 0) := by
    simpa only [dist_self,mul_zero] using
      ((tendsto_const_nhds (x:=p.2)).dist (continuous_snd.tendsto p)).const_mul C
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) ht
  simp only [Function.comp_apply,dist_eq_norm,← map_sub]
  exact (B z.1).le_of_opNorm_le (hb _) _

theorem radiate_family (M : ℝ) (J : Reserve E)
    (hb : ∀ i, ‖B i‖ ≤ C) (hc : ∀ x, Continuous (fun i => B i x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ rl : ℕ × Finset (Multiset WaveMode) in atTop, ∀ x ∈ K, ∀ r, |r| ≤ M →
      ∀ U : Physical, (∀ y, phase (E.fee rl.1 * r) • U (J.physical rl.1 y) =
        J.physical rl.1 (Fock.Lift.dynamics E rl.1 r y)) →
      ∀ i : T, ‖observe U (carrierOp J rl.1 rl.2 (B i)).val (J.physical rl.1 x) -
          J.physical rl.1 (radiate r (B i) x)‖ < ε := by
  have hK' := radiation_family_image hb hc (radiationTube_compact M hK)
  filter_upwards [radiate_compact M C J hK hK' he] with rl hrl x hx r hr U hu i
  exact hrl x hx r hr U hu (B i) (hb i)
    ⟨(i,Fock.flow r x),⟨mem_univ _,radiationTube_mem hr hx⟩,rfl⟩

#print axioms radiate_compact
#print axioms radiate_family

end ADM.Quantum.Osgood.Quadratic.Canonical
