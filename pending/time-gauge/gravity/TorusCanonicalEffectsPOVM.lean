import TorusCanonicalEffectsCarrier

/-! # The finite apparatus with one explicit failure outcome -/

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
variable {l : ℕ} {G : Fin l → Device}

/-- A finite POVM on the radiative Hilbert space. -/
structure RadiativePOVM (G : Fin l → Device) : Prop where
  selfadjoint : ∀ i, IsSelfAdjoint (G i)
  positive : ∀ i x, 0 ≤ (⟪x,G i x⟫_ℂ).re
  total : ∑ i, G i = 1

def failure (h : ℝ) : End := 1 - (P.fixed h 1).val

theorem failure_positive (h : ℝ) : Positive (P.failure h) := by
  have hn : ‖(P.fixed h 1).val‖ ≤ 1 :=
    (P.fixed_norm h 1).trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => by rw [ContinuousLinearMap.one_apply,one_mul]))
  intro x
  rw [failure,map_sub,Pair.Sample.ev_one]
  exact sub_nonneg.mpr (abs_le.mp (Pair.Sample.ev_le hn x)).2

theorem failure_self (h : ℝ) : IsSelfAdjoint (P.failure h) := by
  have hsub {R : Type} [Ring R] [StarRing R] {Z : R} (hz : IsSelfAdjoint Z) :
      IsSelfAdjoint (1 - Z) := by
    rw [isSelfAdjoint_iff,star_sub,star_one,hz.star_eq]
  have h1 (R : Type) [Ring R] [StarRing R] : IsSelfAdjoint (1 : R) := by
    rw [isSelfAdjoint_iff,star_one]
  exact hsub (R:=End) (P.fixed_self h (h1 Device))

/-- Outcome zero reports compression failure. The other outcomes occur in the
same order as the original radiative POVM. -/
def effects (h : ℝ) (G : Fin l → Device) : Fin (l+1) → End :=
  Fin.cons (P.failure h) (fun i => (P.fixed h (G i)).val)

@[simp] theorem effects_zero (h : ℝ) (G : Fin l → Device) :
    P.effects h G 0 = P.failure h := rfl

@[simp] theorem effects_succ (h : ℝ) (G : Fin l → Device) (i : Fin l) :
    P.effects h G i.succ = (P.fixed h (G i)).val := by simp [effects]

theorem effects_support (h : ℝ) (G : Fin l → Device) (i : Fin (l+1)) :
    Supported (D.sites (P.level h) ∪ Pair.band (P.band h)) (P.effects h G i) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [effects_zero,failure,sub_eq_add_neg]
    have hs := (P.fixed_support h 1).scale (-1)
    have he : (-1:ℂ) • (P.fixed h 1).val = -(P.fixed h 1).val := by
      refine ContinuousLinearMap.ext fun x => ?_
      rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,neg_smul,one_smul]
    rw [he] at hs
    exact (unit_supported _).add hs
  · rw [effects_succ]
    exact P.fixed_support h _

theorem povm (h : ℝ) (hG : RadiativePOVM G) : IsPOVM (P.effects h G) := by
  constructor
  · intro i
    refine Fin.cases (P.failure_self h) (fun k => ?_) i
    rw [effects_succ]
    exact P.fixed_self h (hG.selfadjoint k)
  · intro i
    refine Fin.cases (P.failure_positive h) (fun k => ?_) i
    rw [effects_succ]
    exact P.fixed_positive h (hG.positive k)
  · rw [Fin.sum_univ_succ,effects_zero]
    simp only [effects_succ]
    change (1 - P.fixedLinear h 1) + ∑ i, P.fixedLinear h (G i) = 1
    rw [← map_sum,hG.total,sub_add_cancel]

def clockEffects (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (G : Fin l → Device)
    (i : Fin (l+1)) : End :=
  observe (clockU (atPlanck β h) ρ w t.val) (P.effects h G i)

theorem clock_povm (h : ℝ) (hG : RadiativePOVM G) (β : ScaleTT.Frame) (t : Reading a) :
    IsPOVM (P.clockEffects h β t G) :=
  Stationary.observe_povm _ (P.povm h hG)

#print axioms failure_positive
#print axioms effects_support
#print axioms povm
#print axioms clock_povm
end ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
