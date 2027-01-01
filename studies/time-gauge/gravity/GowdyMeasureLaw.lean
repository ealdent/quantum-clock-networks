import GowdyMeasureEmbedding

/-! # The joint Born measure of a countable tower

For every finite rectangle, all sufficiently large cutoffs give
the exact limiting answer. Continuity transfers that answer to the
strong limit. Rectangle uniqueness identifies the entire measure. -/
noncomputable section
namespace ADM.Gowdy.Position.Chart
open MeasureTheory ProbabilityTheory Set Filter Product
open scoped ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 200000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (r : Chart μ)

theorem box_measurable (s : Finset ℕ) (t : ℕ → Set Ω)
    (ht : ∀ i ∈ s, MeasurableSet (t i)) : MeasurableSet (Set.pi (↑s) t) :=
  MeasurableSet.pi s.countable_toSet ht

theorem packet_box (s : Finset ℕ) (f : ℕ → Lp ℂ 2 μ) (t : ℕ → Set Ω) (ht : ∀ i, MeasurableSet (t i)) :
    (∫⁻ x in Set.pi (↑s) t, ENNReal.ofReal (‖r.packet s f x‖^2) ∂r.base) =
    ∏ i ∈ s, born (f i) (t i) := by
  let F := fun i => (t i).indicator (fun y => ENNReal.ofReal (‖r.ratio (f i) y‖^2))
  have hm (i : ℕ) : Measurable (F i) :=
    ((r.ratio_measurable _).norm.pow_const 2).ennreal_ofReal.indicator (ht i)
  have he (x : ℕ → Ω) :
      (Set.pi (↑s) t).indicator (fun y => ENNReal.ofReal (‖r.packet s f y‖^2)) x =
        ∏ i ∈ s, F i (x i) := by
    by_cases hx : x ∈ Set.pi (↑s) t
    · rw [Set.indicator_of_mem hx,r.packet_density]
      refine Finset.prod_congr rfl fun i hi => ?_
      symm
      exact Set.indicator_of_mem (hx i hi) _
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi,Finset.mem_coe,not_forall] at hx
      obtain ⟨i,hi,hx⟩ := hx
      symm
      exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hx _)
  rw [← lintegral_indicator (box_measurable s t (fun i _ => ht i))]
  simp_rw [he]
  rw [r.factor_mass s F hm]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold F
  rw [lintegral_indicator (ht i),r.ratio_mass _ (ht i)]

theorem packet_event (n s : Finset ℕ) (hs : s ⊆ n) (f : ℕ → Lp ℂ 2 μ)
    (hn : ∀ i, ‖f i‖ = 1) (t : ℕ → Set Ω) (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    (∫⁻ x in Set.pi (↑s) t, ENNReal.ofReal (‖r.packet n f x‖^2) ∂r.base) =
    ∏ i ∈ s, born (f i) (t i) := by
  let a := fun i => if i ∈ s then t i else Set.univ
  have ha (i : ℕ) : MeasurableSet (a i) := by
    by_cases hi : i ∈ s
    · simpa only [a,if_pos hi] using ht i hi
    · simp [a,hi]
  have he : Set.pi (↑s) t = Set.pi (↑n) a := by
    ext x
    constructor
    · intro hx i _
      by_cases hi : i ∈ s
      · simpa only [a,if_pos hi] using hx i hi
      · simp [a,hi]
    · intro hx i hi
      simpa only [a,if_pos (show i ∈ s from hi)] using hx i (hs hi)
  rw [he,r.packet_box n f a ha]
  symm
  refine Eq.trans ?_ (Finset.prod_subset hs (f := fun i => born (f i) (a i)) ?_)
  · exact Finset.prod_congr rfl fun i hi => by simp [a,hi]
  · intro i _ hi
    simp [a,hi,born_univ,hn]

theorem cutoff_box (U : ℕ → Op (Lp ℂ 2 μ)) (n : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range n)
    (t : ℕ → Set Ω) (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    born (r.observe (cutoff r.h U n (ket (reference r.h)))) (Set.pi (↑s) t) =
    ∏ i ∈ s, born (U i r.h.val) (t i) := by
  let f := change (Finset.range n) U (reference r.h)
  have hf (i : ℕ) (hi : i ∉ Finset.range n) : f.val i = r.h.val := by
    rw [show f.val i = _ from change_apply _ _ _ _,if_neg hi]
    rfl
  have he : ⇑(r.observe (cutoff r.h U n (ket (reference r.h)))) =ᵐ[r.base]
      r.packet (Finset.range n) (fun i => U i r.h.val) := by
    rw [cutoff_ket,r.observe_ket]
    filter_upwards [r.wave_ae f _ hf] with x hx
    change r.wave f x = _
    rw [hx]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [show f.val i = _ from change_apply _ _ _ _,if_pos hi]
    rfl
  rw [born,withDensity_apply _ (box_measurable s t ht)]
  refine Eq.trans ?_ (r.packet_event _ s hs (fun i => U i r.h.val)
    (fun i => ((U i).norm_map _).trans r.h.property) t ht)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  simp only [hx]

theorem evolved_born (U : ℕ → Op (Lp ℂ 2 μ)) (hu : Restricted r.h U) :
    born (r.observe (implement r.h U hu (ket (reference r.h)))) =
    Measure.infinitePi (fun i => born (U i r.h.val)) := by
  apply Measure.eq_infinitePi
  intro s t ht
  have hl := (born_continuous (box_measurable s t ht)).continuousAt.tendsto.comp
    (r.observe.continuous.continuousAt.tendsto.comp (implement_tendsto r.h U hu (ket (reference r.h))))
  apply tendsto_nhds_unique hl
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
  exact (r.cutoff_box U n s (fun i hi =>
    Finset.mem_range.mpr ((Finset.le_sup (f := id) hi).trans_lt hn)) t ht).symm

#print axioms packet_box
#print axioms cutoff_box
#print axioms evolved_born
end ADM.Gowdy.Position.Chart

namespace ADM.Gowdy.Position
open MeasureTheory Weyl Product

def single : Chart (volume : Measure ℝ) := ⟨h,vacuum_ne⟩

abbrev Wave := Lp ℂ 2 base

def observe : Space h →ₗᵢ[ℂ] Wave := single.observe

theorem observe_ket_ae (f : Word h) (s : Finset ℕ) (hf : ∀ i ∉ s, f.val i = vacuum) :
    ⇑(observe (ket f)) =ᵐ[base] fun x => ∏ i ∈ s, f.val i (x i) / vacuum (x i) :=
  single.observe_ket_ae f s hf

theorem observe_reference :
    ⇑(observe (ket (reference h))) =ᵐ[base] fun _ => 1 :=
  single.observe_reference

theorem cutoff_box (U : ℕ → Op H) (n : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range n)
    (t : ℕ → Set ℝ) (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    born (observe (cutoff h U n (ket (reference h)))) (Set.pi (↑s) t) =
    ∏ i ∈ s, born (U i vacuum) (t i) :=
  single.cutoff_box U n s hs t ht

theorem evolved_born (U : ℕ → Op H) (hu : Restricted h U) :
    born (observe (implement h U hu (ket (reference h)))) =
    Measure.infinitePi (fun i => born (U i vacuum)) :=
  single.evolved_born U hu

#print axioms observe_ket_ae
#print axioms evolved_born
end ADM.Gowdy.Position
