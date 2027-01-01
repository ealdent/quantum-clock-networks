import GowdyMeasurePair
import GowdyPairPullback

/-! # Position covariance of an arbitrary countable family of rotations

A physical translation corresponds to a particular sequence of angles.
The product vacuum is invariant and its probability law is unchanged
by the coordinate rotations. Thus the unitary acts by inverse pullback
on all position waves, not only product vectors. -/
noncomputable section
namespace ADM.Gowdy
open MeasureTheory Set Filter Product Weyl
open scoped ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 195000

theorem Position.born_map {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Ω → Ω) (hp : MeasurePreserving T μ μ) (f g : Lp ℂ 2 μ)
    (he : ∀ᵐ x ∂μ, g (T x) = f x) : Position.born g = (Position.born f).map T := by
  ext s hs
  rw [Measure.map_apply hp.measurable hs,Position.born,Position.born,withDensity_apply _ hs,
    withDensity_apply _ (hp.measurable hs),← lintegral_indicator hs,
    ← lintegral_indicator (hp.measurable hs)]
  have hmap := lintegral_map (μ := μ)
    (((Lp.stronglyMeasurable g).measurable.norm.pow_const 2).ennreal_ofReal.indicator hs)
    hp.measurable
  rw [hp.map_eq] at hmap
  rw [hmap]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  by_cases hxs : T x ∈ s <;> simp [hxs,hx]

namespace Position₂

abbrev Config := ℕ → ℝ × ℝ

theorem rotation_vacuum (θ : ℝ) : ∀ᵐ x ∂volume.prod volume, vacuum₂ (rotation θ x) = vacuum₂ x := by
  have e := R_ae (-θ) vacuum₂
  rw [R_vacuum,neg_neg] at e
  exact e.symm

theorem rotation_vacuum_preserving (θ : ℝ) :
    MeasurePreserving (rotation θ) (born vacuum₂) (born vacuum₂) :=
  ⟨rotation_measurable θ,
    (Position.born_map _ (rotation_preserving θ) vacuum₂ vacuum₂ (rotation_vacuum θ)).symm⟩

def turn (θ : ℕ → ℝ) (x : Config) : Config := fun i => rotation (θ i) (x i)

theorem turn_measurable (θ : ℕ → ℝ) : Measurable (turn θ) :=
  measurable_pi_lambda _ fun i => (rotation_measurable _).comp (measurable_pi_apply i)

theorem turn_preserving (θ : ℕ → ℝ) : MeasurePreserving (turn θ) base base := by
  refine ⟨turn_measurable θ,?_⟩
  unfold turn base
  rw [Measure.infinitePi_map_pi _ (fun i => rotation_measurable (θ i))]
  congr 1
  funext i
  exact (rotation_vacuum_preserving _).map_eq

theorem turn_inverse (θ : ℕ → ℝ) (x : Config) : turn (-θ) (turn θ x) = x := by
  funext i
  change (rotation (-(θ i)) ∘ rotation (θ i)) (x i) = _
  rw [← rotation_add,neg_add_cancel,
    rotation_zero,id_eq]

def pull (θ : ℕ → ℝ) : Wave →ₗᵢ[ℂ] Wave :=
  Lp.compMeasurePreservingₗᵢ ℂ (turn (-θ)) (turn_preserving (-θ))

theorem pull_ae (θ : ℕ → ℝ) (f : Wave) :
    ⇑(pull θ f) =ᵐ[base] fun x => f (turn (-θ) x) :=
  Lp.coeFn_compMeasurePreserving f (turn_preserving (-θ))

theorem born_pull (θ : ℕ → ℝ) (f : Wave) : born (pull θ f) = (born f).map (turn θ) := by
  apply Position.born_map _ (turn_preserving θ)
  filter_upwards [(turn_preserving θ).quasiMeasurePreserving.ae_eq_comp (pull_ae θ f)] with x hx
  simpa only [Function.comp_apply,turn_inverse] using hx

theorem rotation_restricted (θ : ℕ → ℝ) : Restricted h (fun i => R (θ i)) := by
  refine Restricted.of_overlap (fun _ => 1) ?_ (fun _ => zero_le_one) (by simpa only [sub_self] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ))))
  intro i
  change ⟪vacuum₂,R (θ i) vacuum₂⟫_ℂ = _
  rw [R_vacuum,Complex.ofReal_one]
  exact vacuum_inner h

def rotated (θ : ℕ → ℝ) (f : Word h) : Word h :=
  ⟨fun i => R (θ i) (f.val i),level f,by
    intro i hi
    dsimp only
    rw [after_level f i hi]
    exact R_vacuum _⟩

theorem implement_rotated (θ : ℕ → ℝ) (hu : Restricted h (fun i => R (θ i))) (f : Word h) :
    implement h _ hu (ket f) = ket (rotated θ f) := by
  apply tendsto_nhds_unique (implement_tendsto h _ hu (ket f))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (level f)] with n hn
  rw [cutoff_ket]
  apply congrArg ket
  apply Subtype.ext
  funext i
  by_cases hi : i < n
  · rw [change_apply,if_pos (Finset.mem_range.mpr hi)]
    rfl
  · have he := after_level f i (hn.trans (le_of_not_gt hi))
    simp only [rotated,change_apply,Finset.mem_range,if_neg hi,he]
    exact R_vacuum _

theorem rotated_wave (θ : ℕ → ℝ) (f : Word h) :
    observe (ket (rotated θ f)) = pull θ (observe (ket f)) := by
  let s := Finset.range (level f)
  have hf (i : ℕ) (hi : i ∉ s) : f.val i = vacuum₂ :=
    after_level f i (le_of_not_gt (fun h' => hi (Finset.mem_range.mpr h')))
  have hg (i : ℕ) (hi : i ∉ s) : (rotated θ f).val i = vacuum₂ := by
    simp only [rotated,hf i hi,R_vacuum]
  have hp : ∀ᵐ x ∂base, ∀ i, (rotated θ f).val i (x i) = f.val i (turn (-θ) x i) :=
    ae_all_iff.mpr fun i => paired.coordinate_ae i (paired.vacuum_ac.ae_le (R_ae (θ i) (f.val i)))
  have hv : ∀ᵐ x ∂base, ∀ i, vacuum₂ (turn (-θ) x i) = vacuum₂ (x i) :=
    ae_all_iff.mpr fun i => paired.coordinate_ae i (paired.vacuum_ac.ae_le (rotation_vacuum (-(θ i))))
  apply Lp.ext
  filter_upwards [observe_ket_ae _ s hg,pull_ae θ (observe (ket f)),
    (turn_preserving (-θ)).quasiMeasurePreserving.ae_eq_comp (observe_ket_ae f s hf),hp,hv]
      with x hx hy hz hp' hv'
  simp only [Function.comp_apply] at hz
  rw [hx,hy,hz]
  exact Finset.prod_congr rfl fun i _ => by rw [hp',hv']

theorem observe_rotation (θ : ℕ → ℝ) (hu : Restricted h (fun i => R (θ i))) (ψ : Space h) :
    observe (implement h _ hu ψ) = pull θ (observe ψ) := by
  refine Product.induction (P := fun x => observe (implement h _ hu x) = pull θ (observe x)) ψ
    (isClosed_eq (observe.continuous.comp (implement h _ hu).continuous)
      ((pull θ).continuous.comp observe.continuous)) ?_ (by simp) ?_ ?_
  · intro f
    rw [implement_rotated,rotated_wave]
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro c x hx
    simp only [map_smul,hx]

theorem born_rotation (θ : ℕ → ℝ) (hu : Restricted h (fun i => R (θ i))) (ψ : Space h) :
    born (observe (implement h _ hu ψ)) = (born (observe ψ)).map (turn θ) := by
  rw [observe_rotation,born_pull]

#print axioms turn_preserving
#print axioms implement_rotated
#print axioms observe_rotation
#print axioms born_rotation
end Position₂
end ADM.Gowdy
