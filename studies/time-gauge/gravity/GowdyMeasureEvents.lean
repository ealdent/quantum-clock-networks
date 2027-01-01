import GowdyMeasureRotation

/-! # Covariance of position projections and invariant events

The projectors for coordinate events on this realization act on
arbitrary states. Invariant events preserve invariant states, with
no assumptions of Gaussianity or independence of the measured modes. -/
noncomputable section
namespace ADM.Gowdy.Position₂
open MeasureTheory Set Filter Product Weyl
open scoped ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 195000

variable {s t : Set Config}

def project (hs : MeasurableSet s) : Space h →L[ℂ] Space h where
  toFun ψ := realization.symm (Position.mask hs (observe ψ))
  map_add' ψ φ := by
    rw [← map_add,map_add]
    apply congrArg realization.symm
    apply Lp.ext
    filter_upwards [Position.mask_ae hs (observe ψ + observe φ),
      Lp.coeFn_add (observe ψ) (observe φ),Position.mask_ae hs (observe ψ),
      Position.mask_ae hs (observe φ),Lp.coeFn_add (Position.mask hs (observe ψ))
        (Position.mask hs (observe φ))] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₃,h₄]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,Set.indicator_of_mem hx,h₂,Pi.add_apply]
    · simp [hx]
  map_smul' c ψ := by
    rw [RingHom.id_apply,← map_smul,map_smul]
    apply congrArg realization.symm
    apply Lp.ext
    filter_upwards [Position.mask_ae hs (c • observe ψ),Lp.coeFn_smul c (observe ψ),
      Position.mask_ae hs (observe ψ),Lp.coeFn_smul c (Position.mask hs (observe ψ))]
      with x h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.smul_apply,h₃]
    by_cases hx : x ∈ s <;> simp [hx,h₂]
  cont := realization.symm.continuous.comp ((Position.mask_continuous hs).comp observe.continuous)

theorem observe_project (hs : MeasurableSet s) (ψ : Space h) :
    observe (project hs ψ) = Position.mask hs (observe ψ) :=
  realization.apply_symm_apply _

theorem project_ae (hs : MeasurableSet s) (ψ : Space h) :
    ⇑(observe (project hs ψ)) =ᵐ[base] s.indicator ⇑(observe ψ) := by
  rw [observe_project]
  exact Position.mask_ae _ _

theorem project_probability (hs : MeasurableSet s) (ψ : Space h) :
    born (observe ψ) s = ENNReal.ofReal (‖project hs ψ‖^2) := by
  rw [← observe.norm_map (project hs ψ),observe_project,Position.born_apply _ hs]

theorem project_inner (hs : MeasurableSet s) (ψ φ : Space h) :
    ⟪project hs ψ,φ⟫_ℂ = ⟪ψ,project hs φ⟫_ℂ := by
  rw [← observe.inner_map_map (project hs ψ),← observe.inner_map_map ψ,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [project_ae hs ψ,project_ae hs φ] with x hx hy
  by_cases hx' : x ∈ s <;> simp [hx,hy,hx']

theorem project_inter (hs : MeasurableSet s) (ht : MeasurableSet t) (ψ : Space h) :
    project hs (project ht ψ) = project (hs.inter ht) ψ := by
  apply observe.injective
  apply Lp.ext
  filter_upwards [project_ae hs (project ht ψ),project_ae ht ψ,project_ae (hs.inter ht) ψ]
    with x hx hy hz
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hx,hy,hz,hxs,hxt]

theorem project_idem (hs : MeasurableSet s) (ψ : Space h) :
    project hs (project hs ψ) = project hs ψ := by
  simpa only [Set.inter_self] using project_inter hs hs ψ

theorem project_univ (ψ : Space h) : project MeasurableSet.univ ψ = ψ := by
  apply observe.injective
  apply Lp.ext
  filter_upwards [project_ae MeasurableSet.univ ψ] with x hx
  simpa only [Set.indicator_univ] using hx

theorem project_coefficient (hs : MeasurableSet s) (ψ φ : Space h) :
    ⟪ψ,project hs φ⟫_ℂ = ∫ x in s, ⟪observe ψ x,observe φ x⟫_ℂ ∂base := by
  rw [← observe.inner_map_map ψ,L2.inner_def,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [project_ae hs φ] with x hx
  by_cases hxs : x ∈ s <;> simp [hx,hxs]

theorem project_countable (a : ℕ → Set Config) (ha : ∀ i, MeasurableSet (a i))
    (hd : Pairwise (Function.onFun Disjoint a)) (ψ φ : Space h) :
    HasSum (fun i => ⟪ψ,project (ha i) φ⟫_ℂ)
      ⟪ψ,project (MeasurableSet.iUnion ha) φ⟫_ℂ := by
  simp_rw [project_coefficient]
  exact hasSum_integral_iUnion ha hd
    (L2.integrable_inner (𝕜 := ℂ) (observe ψ) (observe φ)).integrableOn

theorem rotation_ae (θ : ℕ → ℝ) (hu : Restricted h (fun i => R (θ i))) (ψ : Space h) :
    ⇑(observe (implement h _ hu ψ)) =ᵐ[base] fun x => observe ψ (turn (-θ) x) := by
  rw [observe_rotation]
  exact pull_ae θ _

theorem project_rotation (θ : ℕ → ℝ) (hu : Restricted h (fun i => R (θ i)))
    (hs : MeasurableSet s) (ψ : Space h) :
    project hs (implement h _ hu ψ) =
      implement h _ hu (project (hs.preimage (turn_measurable θ)) ψ) := by
  let ht := hs.preimage (turn_measurable θ)
  have hi (x : Config) : turn θ (turn (-θ) x) = x := by
    simpa only [neg_neg] using turn_inverse (-θ) x
  apply observe.injective
  apply Lp.ext
  filter_upwards [project_ae hs (implement h _ hu ψ),rotation_ae θ hu ψ,
    rotation_ae θ hu (project ht ψ),(turn_preserving (-θ)).quasiMeasurePreserving.ae_eq_comp
      (project_ae ht ψ)] with x hx hy hz hw
  simp only [Function.comp_apply] at hw
  rw [hx,hz,hw]
  by_cases hxs : x ∈ s <;> simp [hi,hxs,hy]

theorem invariant_event (θ : ℕ → ℝ) (hu : Restricted h (fun i => R (θ i)))
    (hs : MeasurableSet s) (hi : turn θ ⁻¹' s = s) (ψ : Space h)
    (hψ : implement h _ hu ψ = ψ) :
    implement h _ hu (project hs ψ) = project hs ψ := by
  have hp_eq (a b : Set Config) (ha : MeasurableSet a) (hb : MeasurableSet b)
      (hab : a = b) : project ha = project hb := by subst b; rfl
  have he := hp_eq _ _ (hs.preimage (turn_measurable θ)) hs hi
  have hp := project_rotation θ hu hs ψ
  rwa [hψ,he,eq_comm] at hp

/-- The squared sine-cosine amplitude at each frequency. -/
def amplitudes (x : Config) : ℕ → ℝ := fun i => radius (x i)

theorem amplitudes_measurable : Measurable amplitudes := by
  unfold amplitudes radius
  fun_prop

theorem amplitudes_turn (θ : ℕ → ℝ) (x : Config) :
    amplitudes (turn θ x) = amplitudes x := by
  funext i
  exact rotation_radius (θ i) (x i)

theorem amplitudes_event (θ : ℕ → ℝ) (hu : Restricted h (fun i => R (θ i)))
    {a : Set (ℕ → ℝ)} (ha : MeasurableSet a)
    (ψ : Space h) (hψ : implement h _ hu ψ = ψ) :
    implement h _ hu (project (ha.preimage amplitudes_measurable) ψ) =
      project (ha.preimage amplitudes_measurable) ψ := by
  refine invariant_event θ hu _ ?_ ψ hψ
  ext x
  simp only [Set.mem_preimage,amplitudes_turn]

#print axioms project_probability
#print axioms project_inner
#print axioms project_inter
#print axioms project_countable
#print axioms project_rotation
#print axioms invariant_event
#print axioms amplitudes_event
end ADM.Gowdy.Position₂
