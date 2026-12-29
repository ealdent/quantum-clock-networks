import GowdyMeasureLaw
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Completeness of the position representation

A ratio word represents the indicator of every finite rectangle. A
vector orthogonal to the image thus integrates to zero on a generating
π-system. It vanishes almost everywhere, and the image is closed. -/
noncomputable section
namespace ADM.Gowdy.Position.Chart
open MeasureTheory Set Filter Product
open scoped ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 180000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (r : Chart μ)

def boxes (Ω : Type) [MeasurableSpace Ω] : Set (Set (ℕ → Ω)) :=
  {B | ∃ (s : Finset ℕ) (t : ℕ → Set Ω), (∀ i, MeasurableSet (t i)) ∧ B = Set.pi (↑s) t}

theorem boxes_generate :
    (inferInstance : MeasurableSpace (ℕ → Ω)) = MeasurableSpace.generateFrom (boxes Ω) := by
  apply le_antisymm
  · rw [show (inferInstance : MeasurableSpace (ℕ → Ω)) =
      MeasurableSpace.generateFrom {B | ∃ (i : ℕ) (A : Set Ω), MeasurableSet A ∧
        (fun x : ℕ → Ω => x i) ⁻¹' A = B} from MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨i,A,ha,rfl⟩
    refine ⟨{i},fun _ => A,fun _ => ha,?_⟩
    ext x
    simp
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s,t,ht,rfl⟩
    exact box_measurable s t (fun i _ => ht i)

theorem boxes_inter : IsPiSystem (boxes Ω) := by
  rintro _ ⟨s,t,ht,rfl⟩ _ ⟨u,v,hv,rfl⟩ _
  let B := fun i => (if i ∈ s then t i else Set.univ) ∩ (if i ∈ u then v i else Set.univ)
  refine ⟨s ∪ u,B,?_,?_⟩
  · intro i
    unfold B
    apply MeasurableSet.inter <;> split <;> first | exact ht i | exact hv i | exact .univ
  · ext x
    constructor
    · rintro ⟨hx,hy⟩ i _
      constructor
      · split
        · exact hx i (by assumption)
        · trivial
      · split
        · exact hy i (by assumption)
        · trivial
    · intro hx
      constructor
      · intro i hi
        have e := (hx i (Finset.mem_union_left u hi)).1
        simpa only [if_pos (show i ∈ s from hi)] using e
      · intro i hi
        have e := (hx i (Finset.mem_union_right s hi)).2
        simpa only [if_pos (show i ∈ u from hi)] using e

theorem box_ket (s : Finset ℕ) (t : ℕ → Set Ω) (ht : ∀ i, MeasurableSet (t i)) :
    ∃ v : Space r.h, ⇑(r.observe v) =ᵐ[r.base] (Set.pi (↑s) t).indicator (fun _ => 1) := by
  let f : Word r.h := ⟨fun i => if i ∈ s then mask (ht i) r.h.val else r.h.val, by
    refine ⟨s.sup id + 1,fun i hi => ?_⟩
    exact if_neg (fun hmem => (Nat.not_succ_le_self _) (hi.trans (Finset.le_sup (f := id) hmem)))⟩
  have hm : ∀ᵐ x ∂r.base, ∀ i, mask (ht i) r.h.val (x i) = (t i).indicator ⇑r.h.val (x i) :=
    ae_all_iff.mpr fun i => r.coordinate_ae i (r.vacuum_ac.ae_le (mask_ae (ht i) r.h.val))
  have hn : ∀ᵐ x ∂r.base, ∀ i, r.h.val (x i) ≠ 0 :=
    ae_all_iff.mpr fun i => r.coordinate_ae i (r.vacuum_ac.ae_le r.full)
  refine ⟨ket f,?_⟩
  filter_upwards [r.observe_ket_ae f s (fun _ hi => if_neg hi),hm,hn] with x hx he hz
  rw [hx]
  by_cases hxt : x ∈ Set.pi (↑s) t
  · rw [Set.indicator_of_mem hxt]
    exact Finset.prod_eq_one fun i hi => by
      simp only [f,if_pos hi,he,Set.indicator_of_mem (hxt i hi),div_self (hz i)]
  · rw [Set.indicator_of_notMem hxt]
    simp only [Set.mem_pi,Finset.mem_coe,not_forall] at hxt
    obtain ⟨i,hi,he'⟩ := hxt
    exact Finset.prod_eq_zero hi (by simp only [f,if_pos hi,he,Set.indicator_of_notMem he',zero_div])

theorem observe_surjective : Function.Surjective r.observe := by
  let K := LinearMap.range r.observe
  have hclosed : IsClosed (K : Set r.Wave) := r.observe.isometry.isClosedEmbedding.isClosed_range
  haveI : CompleteSpace K := hclosed.completeSpace_coe
  apply LinearMap.range_eq_top.mp
  change K = ⊤
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro w hw
  have hi := (Lp.memLp w).integrable (by norm_num)
  have ht (B : Set (ℕ → Ω)) (hb : B ∈ boxes Ω) : (∫ x in B, w x ∂r.base) = 0 := by
    obtain ⟨s,t,ht,rfl⟩ := hb
    obtain ⟨v,hv⟩ := r.box_ket s t ht
    have e : ⟪r.observe v,w⟫_ℂ = 0 := (K.mem_orthogonal w).mp hw _ ⟨v,rfl⟩
    rw [← e,L2.inner_def,← integral_indicator (box_measurable s t (fun i _ => ht i))]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    by_cases hxt : x ∈ Set.pi (↑s) t <;> simp [hx,hxt]
  have hu : (∫ x, w x ∂r.base) = 0 := by
    have htop : (Set.univ : Set (ℕ → Ω)) ∈ boxes Ω :=
      ⟨∅,fun _ => Set.univ,fun _ => .univ,by ext; simp⟩
    simpa only [Measure.restrict_univ] using ht Set.univ htop
  have hz : ⇑w =ᵐ[r.base] 0 := by
    apply hi.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro B hb _
    refine MeasurableSpace.induction_on_inter (C := fun A _ => (∫ x in A, w x ∂r.base) = 0)
      boxes_generate boxes_inter (by simp) ht ?_ ?_ B hb
    · intro a ha ha'
      rw [setIntegral_compl ha hi,hu,ha',sub_zero]
    · intro a hd ha ha'
      rw [integral_iUnion ha hd hi.integrableOn]
      simp only [ha',tsum_zero]
  change w = 0
  exact Lp.ext (hz.trans (Lp.coeFn_zero ℂ 2 r.base).symm)

def realization : Space r.h ≃ₗᵢ[ℂ] r.Wave :=
  LinearIsometryEquiv.ofSurjective r.observe r.observe_surjective

#print axioms box_ket
#print axioms observe_surjective
#print axioms realization
end ADM.Gowdy.Position.Chart
