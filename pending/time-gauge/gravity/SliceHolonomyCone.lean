import SliceHolonomySurface
import SliceEventsHorizontal

/-! # Local comparisons through a common spacelike surface -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses periodic)
open LocalAction (ClassData Stays LawAt)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G C : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
  {x y : X} {P Q : X → ℝ} {l : Cov} {μ ν : V →L[ℝ] ℝ} {v : E}
variable {T : Transport E}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E}
  {k : ℂ} {h : ℝ} {p u : C(Ω,ℝ)}

open LocalAction.Torus (EU Periodic Deck spatial chord chord_le_one chord_nonneg chord_pos_iff)
open Events (SharpAt LocalAt)
variable {δ : Deck}

/-- The comparison along G → B → A. No identity with the direct path is
required. The two operators being compared come from different surfaces. -/
theorem Marks.via (r : Marks T (EU F δ) F M h) (H : SmoothFamily F)
    (hper : Periodic F δ) (hc : T.Coherent (EU F δ) M)
    (ξ₀ : Ω) (hh : h ≠ 0) (rp : Paired T (EU F δ) F M h)
    (hj : r.Central) (he : r.Exact) {B : Surface} (ha : A ∈ EU F δ) (hg : G ∈ EU F δ)
    (hb : B ∈ EU F δ) (hxy : SlopeSeparated x y)
    (hx : jet B x = jet A x) (hy : jet B y = jet G y)
    {f g : C(Ω,ℝ)} (hf : LocalAt F (jet A x) f) (hu : LocalAt F (jet G y) g) :
    Commute ((M A x).avg f) (T.across A B (T.across B G ((M G y).avg g))) := by
  rw [hc.eq hb hg (show B y = G y from congrArg Prod.fst hy),
    ← hc.eq ha hb (show A x = B x from congrArg Prod.fst hx.symm),T.across_commute]
  exact r.separated H hper hc ξ₀ hh rp hj he hb hxy (by rwa [hx]) (by rwa [hy])

/-- In one common anchor, only the two particular loop commutators for
the measurements of interest are needed. -/
theorem Marks.at_anchor (r : Marks T (EU F δ) F M h) (H : SmoothFamily F)
    (hper : Periodic F δ) (hc : T.Coherent (EU F δ) M)
    (ξ₀ : Ω) (hh : h ≠ 0) (rp : Paired T (EU F δ) F M h)
    (hj : r.Central) (he : r.Exact) {B : Surface} (ha : A ∈ EU F δ) (hg : G ∈ EU F δ)
    (hb : B ∈ EU F δ) (hxy : SlopeSeparated x y)
    (hx : jet B x = jet A x) (hy : jet B y = jet G y)
    {f g : C(Ω,ℝ)} (hf : LocalAt F (jet A x) f) (hu : LocalAt F (jet G y) g)
    (O : Surface) (hx' : Commute ((M A x).avg f) (T.loop O A B))
    (hy' : Commute ((M G y).avg g) (T.loop O G B)) :
    Commute (T.across O A ((M A x).avg f)) (T.across O G ((M G y).avg g)) := by
  have h₁ : A x = B x := congrArg Prod.fst hx.symm
  have h₂ : G y = B y := congrArg Prod.fst hy.symm
  rw [(hc.loop_iff ha hb h₁ O f).mpr hx',(hc.loop_iff hg hb h₂ O g).mpr hy',
    T.across_commute]
  exact r.separated H hper hc ξ₀ hh rp hj he hb hxy (by rwa [hx]) (by rwa [hy])

/-- The same witness B works simultaneously for every local metric
reading at the given events. -/
def ViaCone (F : Ω → Frame) (T : Transport E) (M : Surface → X → Readout Ω E)
    (b k : ℝ) : Prop :=
  ∀ x y : X, ∀ s t : ℝ, |s-b| < k → |t-s| < k * chord x y →
    horizontal s ∈ EU F spatial ∧ horizontal t ∈ EU F spatial ∧
      ∃ B ∈ EU F spatial, jet B x = jet (horizontal s) x ∧ jet B y = jet (horizontal t) y ∧
        ∀ {f g : C(Ω,ℝ)}, LocalAt F (jet (horizontal s) x) f →
          LocalAt F (jet (horizontal t) y) g →
          Commute ((M (horizontal s) x).avg f)
            (T.across (horizontal s) B (T.across B (horizontal t) ((M (horizontal t) y).avg g)))

theorem cone (H : SmoothFamily F) (hper : Periodic F spatial)
    {b : ℝ} (ha : horizontal b ∈ EU F spatial) :
    ∃ k : ℝ, 0 < k ∧ ∀ {T : Transport E} {M : Surface → X → Readout Ω E} {h : ℝ},
      T.Coherent (EU F spatial) M → Nonempty Ω → h ≠ 0 → Paired T (EU F spatial) F M h →
      ∀ r : Marks T (EU F spatial) F M h, r.Central → r.Exact → ViaCone F T M b k := by
  obtain ⟨a,h₀,h₁⟩ := EU.cone_near H hper ha
  obtain ⟨d,hd,hs⟩ := Metric.eventually_nhds_iff.mp (Events.horizontal_near H hper ha)
  let k := min a (d/2)
  have hk : 0 < k := lt_min h₀ (half_pos hd)
  refine ⟨k,hk,?_⟩
  rintro T M h hc ⟨ξ₀⟩ hh rp r hj he x y s t hsb hts
  have hx := (lt_min_iff.mp hsb).2
  have hu : |t-s| < d/2 := hts.trans_le ((mul_le_of_le_one_right hk.le (chord_le_one x y)).trans
    (min_le_right a (d/2)))
  have hS : horizontal s ∈ EU F spatial := hs (by rw [Real.dist_eq]; linarith)
  have hT : horizontal t ∈ EU F spatial := hs (by rw [Real.dist_eq]; linarith [abs_sub_le t s b])
  have hxy : SlopeSeparated x y :=
    chord_pos_iff.mp (pos_of_mul_pos_right ((abs_nonneg _).trans_lt hts) hk.le)
  obtain ⟨B,hB,hx,hy⟩ := h₁ x y s t (lt_min_iff.mp hsb).1
    (hts.trans_le (mul_le_mul_of_nonneg_right (min_le_left a _) (chord_nonneg _ _)))
  exact ⟨hS,hT,B,hB,hx,hy,fun hf hu =>
    r.via H hper hc ξ₀ hh rp hj he hS hT hB hxy hx hy hf hu⟩

#print axioms Marks.via
#print axioms Marks.at_anchor
#print axioms cone
end ADM.Slice.Holonomy
