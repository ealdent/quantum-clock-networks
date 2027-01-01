import TorusCanonicalEffectsBorn

/-! # Uniform convergence of the whole outcome law, including failure -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllOcc neutral End momentum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
open Fock.Convention (convert)
open Pair.Sample (Positive ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E}
  {D : Layout J} (P : Apparatus ρ w D)
variable {K : Set Fock.Space} {ε : ℝ} {l : ℕ} {G : Fin l → Device}

def prob (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (G : Fin l → Device)
    (x : Fock.Space) (i : Fin (l+1)) : ℝ :=
  ev (P.launched h β t x) (P.effects h G i)

def target (s c t : ℝ) (G : Fin l → Device) (x : Fock.Space) : Fin (l+1) → ℝ :=
  Fin.cons 0 (fun i => ideal s c t (G i) x)

theorem prob_clock (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (G : Fin l → Device)
    (x : Fock.Space) (i : Fin (l+1)) :
    P.prob h β t G x i = ev (P.initial h x) (P.clockEffects h β t G i) := by
  rw [Pair.Sample.ev_eq,clockEffects,observe_apply,
    ← (clockU (atPlanck β h) ρ w t.val).inner_map_map,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem prob_nonneg (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (hG : RadiativePOVM G)
    (x : Fock.Space) (i : Fin (l+1)) :
    0 ≤ P.prob h β t G x i :=
  (P.povm h hG).positive i _

theorem prob_sum (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (hG : RadiativePOVM G)
    (x : Fock.Space) : ∑ i, P.prob h β t G x i = ‖x‖^2 := by
  unfold prob
  rw [← map_sum,(P.povm h hG).total,Pair.Sample.ev_one,launched_norm]

theorem target_nonneg (s c t : ℝ) (hG : RadiativePOVM G)
    (x : Fock.Space) (i : Fin (l+1)) : 0 ≤ target s c t G x i := by
  refine Fin.cases le_rfl (fun k => ?_) i
  simp only [target,Fin.cons_succ]
  exact hG.positive k _

theorem target_sum (s c t : ℝ) (hG : RadiativePOVM G)
    (x : Fock.Space) : ∑ i, target s c t G x i = ‖x‖^2 := by
  rw [Fin.sum_univ_succ]
  simp only [target,Fin.cons_zero,Fin.cons_succ,zero_add,ideal]
  rw [← Complex.re_sum,← inner_sum,← ContinuousLinearMap.sum_apply,hG.total]
  exact ideal_one s c t x

theorem outcome_limit (G : Fin l → Device) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ∀ i,
        |P.prob h β t G x i - target s c t G x i| < ε := by
  filter_upwards [P.failure_limit hK he,
    (Finset.eventually_all Finset.univ).mpr (fun i _ => P.born_limit (G i) hK he)]
      with h hh hh' β hm x hx t i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [prob,effects_zero,target,Fin.cons_zero,sub_zero,
      abs_of_nonneg (P.failure_positive h _)]
    exact hh β hm x hx t
  · simp only [prob,effects_succ,target,Fin.cons_succ]
    exact hh' k (Finset.mem_univ _) β hm x hx t

/-- Full ℓ¹ error. Every event is controlled with the same scale threshold. -/
theorem law_limit (G : Fin l → Device) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a,
        ∑ i, |P.prob h β t G x i - target s c t G x i| < ε := by
  have hl : 0 < ((l+1:ℕ) : ℝ) := by positivity
  filter_upwards [P.outcome_limit G hK (div_pos he hl)] with h hh β hm x hx t
  refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => hh β hm x hx t i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hl.ne']

theorem event_limit (G : Fin l → Device) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ∀ S : Finset (Fin (l+1)),
        |ev (P.launched h β t x) (∑ i ∈ S, P.effects h G i) -
          ∑ i ∈ S, target s c t G x i| < ε := by
  filter_upwards [P.law_limit G hK he] with h hh β hm x hx t S
  rw [map_sum,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ S).trans_lt
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => abs_nonneg _)).trans_lt (hh β hm x hx t))

#print axioms prob_clock
#print axioms prob_sum
#print axioms target_sum
#print axioms outcome_limit
#print axioms law_limit
#print axioms event_limit
end ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
