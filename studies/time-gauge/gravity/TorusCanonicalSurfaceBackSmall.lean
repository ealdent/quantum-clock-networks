import TorusCanonicalSurfaceBackChange

/-! # A common non-vanishing denominator for the two characteristic readings -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}


variable {P : Apparatus ρ w D} {N : ℝ → ℕ} {b : Trial}
variable {h : ℝ} {n : ℕ} {r : ℝ} {x : Fock.Space} {y : ↥neutral}

private theorem tube {X : Type} [NormedAddCommGroup X] {Z : Set X}
    {u : ℝ → X → X} (hc : Continuous (fun p : ℝ × X => u p.1 p.2))
    (hz : ∀ x, u 0 x = x) (hK : IsCompact Z) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Z, ∀ l : ℝ, |l| ≤ d → ‖u l x - x‖ < ε := by
  let F (p : ℝ × X) := ‖u p.1 p.2 - p.2‖
  have hs : ({0} : Set ℝ) ×ˢ Z ⊆ F ⁻¹' Iio ε := by
    rintro ⟨l,x⟩ ⟨(rfl : l = 0),_⟩
    change ‖u 0 x - x‖ < ε
    rwa [hz,sub_self,norm_zero]
  have hf : Continuous F := (hc.sub continuous_snd).norm
  obtain ⟨U,V,hU,_,hu,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton hK
    (isOpen_Iio.preimage hf) hs
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (singleton_subset_iff.mp hu))
  refine ⟨d/2,half_pos hd,fun x hx l hl => ?_⟩
  have hh : l ∈ U := hb (by rw [Metric.mem_ball,Real.dist_eq,sub_zero]; exact hl.trans_lt (half_lt_self hd))
  exact hUV (mk_mem_prod hh (hv hx))

theorem Source.small (q : Source) (hK : IsCompact K) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, ∀ l : ℝ, |l| ≤ d → ‖q.ideal l x - x‖ < ε := by
  refine tube (u:= fun l x => q.ideal l x) q.ideal_joint (fun x => ?_) hK he
  have hz : q.ideal 0 = 1 := Fock.Pulse.U_zero q.sum q.zero
  change q.ideal 0 x = x
  rw [hz,ContinuousLinearMap.one_apply]

theorem Calibrated.near_id (hc : Calibrated P N b) (hK : IsCompact K) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ r : ℝ, |r| ≤ d →
      ‖(fire P b.detector (N h) h r).val (P.launched h β t x) - P.launched h β t x‖ < ε := by
  obtain ⟨Y,hY,hy⟩ := sweep s c a hK
  obtain ⟨d,hd,hs⟩ := b.detector.small hY (half_pos he)
  refine ⟨d,hd,?_⟩
  filter_upwards [hc.test d hY (half_pos he)] with h hh β hm t x hx r hr
  let z := Fock.flow (elapsed s c t) x
  have hz : z ∈ Y := (hy x hx t).1
  rw [← compare_input P h β t x]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (compareAt P h β t (b.detector.ideal r z)) _).trans_lt ?_
  rw [← map_sub,(compareAt P h β t).norm_map]
  exact (add_lt_add (hh β hm t z hz r hr) (hs z hz r hr)).trans_eq (add_halves ε)

/-- Settings for the follow-up tests use the same rounded tables. -/
def Built.U (W : Built P h n b) (r : ℝ) :=
  tableKick P h n (values P h W.A) r

def Built.V (W : Built P h n b) :=
  tableKick P h n (values P h W.B) b.strength

theorem Built.unitU (W : Built P h n b) (r : ℝ) : W.U r ∈ unitary End :=
  table_unitary _ _ _ _ _

theorem Built.unitV (W : Built P h n b) : W.V ∈ unitary End :=
  table_unitary _ _ _ _ _

def arrived (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) (y : ↥neutral) :=
  clockU (atPlanck β h) ρ w t.val y

theorem arrived_unit (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) (hy : ‖y‖ = 1) : ‖arrived ρ w h β t y‖ = 1 :=
  ((clockU (atPlanck β h) ρ w t.val).norm_map y).trans hy

theorem arrived_dist (P : Apparatus ρ w D) (h : ℝ) (β : ScaleTT.Frame) (t : Reading a)
    (y : ↥neutral) (x : Fock.Space) :
    ‖arrived ρ w h β t y - P.launched h β t x‖ = ‖y - P.initial h x‖ := by
  change ‖clockU (atPlanck β h) ρ w t.val y -
    clockU (atPlanck β h) ρ w t.val (P.initial h x)‖ = _
  rw [← map_sub,(clockU (atPlanck β h) ρ w t.val).norm_map]

theorem Back.denominator {U : End} {y : ↥neutral} (hy : ‖y‖ = 1) (hs : ‖U y - y‖ < 1/2) :
    1/2 < ‖characteristic U y‖ := by
  have e : characteristic U y - 1 = ⟪y,U y - y⟫_ℂ := by
    rw [inner_sub_right,inner_self_eq_norm_sq_to_K,hy,RCLike.ofReal_one,one_pow]
    rfl
  have h : ‖characteristic U y - 1‖ < 1/2 := by
    rw [e]
    exact (norm_inner_le_norm _ _).trans_lt (by rw [hy,one_mul];exact hs)
  have l := norm_le_norm_sub_add (1 : ℂ) (characteristic U y)
  rw [norm_one,norm_sub_rev] at l
  linarith only [h,l]

#print axioms Source.small
#print axioms Calibrated.near_id
#print axioms Back.denominator
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
