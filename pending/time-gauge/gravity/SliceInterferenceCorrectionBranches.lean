import SliceInterferenceCorrectionBands

/-! # Stability of a spectral separation under an entire commutant and intertwiners -/
noncomputable section
namespace ADM.Slice.Interference
open Filter Set MeasureTheory Shift Pair
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ξ ζ : H} {d r s t σ τ : ℝ}

open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
variable {s₀ c a T ε p : ℝ} {u : Atlas s₀ c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}
variable {A B M : Op H} {f : ℝ → ℝ}

/-- The two off-diagonal matrix elements vanish throughout the commutant of M. -/
def Blind (M : Op H) (ξ ζ : H) : Prop :=
  ∀ ⦃A : Op H⦄, Commute A M → ⟪ξ,A ζ⟫_ℂ = 0 ∧ ⟪ζ,A ξ⟫_ℂ = 0

variable {N : Op H}

/-- An intertwiner can transport the separating observable to a new one. -/
theorem Blind.transport (h : Blind M ξ ζ) (hm : IsSelfAdjoint M) (hn : IsSelfAdjoint N)
    (hb : B * M = N * B) : Blind N (B ξ) (B ζ) := by
  intro A ha
  have hs := congrArg star hb
  rw [star_mul,star_mul,hm,hn] at hs
  have hc : Commute (star B * A * B) M := by
    change _ * M = M * _
    rw [mul_assoc _ B M,hb,← mul_assoc _ N,← mul_assoc M,← mul_assoc M,hs,
      mul_assoc (star B) N,← ha.eq,← mul_assoc (star B) A]
  have he := h hc
  simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right] using he

theorem Blind.mean (h : Blind M ξ ζ) (hσ : σ^2 = 1) (ha : Commute A M) :
    ⟪join σ ξ ζ, A (join σ ξ ζ)⟫_ℂ = (⟪ξ,A ξ⟫_ℂ + ⟪ζ,A ζ⟫_ℂ)/2 := by
  obtain ⟨hx,hy⟩ := h ha
  rw [map_join,inner_join,hx,hy,← sq,← Complex.ofReal_pow,hσ]
  simp

theorem Blind.weight (h : Blind M ξ ζ) (hσ : σ^2 = 1) :
    ‖join σ ξ ζ‖^2 = (‖ξ‖^2 + ‖ζ‖^2)/2 := by
  have he := h.mean hσ (Commute.one_left _)
  simp only [ContinuousLinearMap.one_apply,inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  push_cast
  exact he

theorem Blind.branch (h : Blind M ξ ζ) (hm : IsSelfAdjoint M)
    (hb : Commute B M) (ha : Commute A M) (hσ : σ^2 = 1) :
    ⟪B (join σ ξ ζ), A (B (join σ ξ ζ))⟫_ℂ =
      (⟪B ξ,A (B ξ)⟫_ℂ + ⟪B ζ,A (B ζ)⟫_ℂ)/2 := by
  rw [map_join]
  exact (h.transport hm hm hb.eq).mean hσ ha

theorem list_commute (L : List (Op H)) (hL : ∀ B ∈ L, Commute B M) :
    Commute L.prod M := by
  induction L with
  | nil => exact Commute.one_left _
  | cons B L ih =>
    exact (hL B List.mem_cons_self).mul_left (ih fun A hA => hL A (List.mem_cons_of_mem _ hA))

/-- A selected finite branch. On evolution the reference reading is transported
by the same translation. Filters at a given step need only commute with that
step's reference. They need not be diagonal, nor commute with each other. -/
inductive Protocol (Y : ℝ → Op H) : ℝ → ℝ → Op H → Prop
  | start (t : ℝ) : Protocol Y t t 1
  | step {s t : ℝ} {B : Op H} (p : Protocol Y s t B) (δ : ℝ) :
      Protocol Y s (t-δ) (unitary δ * B)
  | select {s t : ℝ} {A B : Op H} (p : Protocol Y s t B) (h : Commute A (Y t)) :
      Protocol Y s t (A * B)

theorem shift_intertwines (f : ℝ → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C)
    (t δ : ℝ) :
    unitary δ * Shift.view t f hf hb = Shift.view (t-δ) f hf hb * unitary δ := by
  rw [Shift.view,Shift.view,← mul_assoc,← mul_assoc,← unitary_add,neg_sub,sub_eq_add_neg δ t,
    mul_assoc _ (unitary (t-δ)),← unitary_add,sub_add_cancel]

theorem Protocol.intertwines {Y : ℝ → Op H} (p : Protocol Y s t B)
    (hy : ∀ r δ, unitary δ * Y r = Y (r-δ) * unitary δ) : B * Y s = Y t * B := by
  induction p with
  | start => rw [one_mul,mul_one]
  | step _ _ ih => rw [mul_assoc,ih,← mul_assoc,hy,mul_assoc]
  | select _ h ih => rw [mul_assoc,ih,← mul_assoc,h.eq,mul_assoc]

#print axioms Blind.transport
#print axioms Blind.mean
#print axioms Blind.branch
#print axioms list_commute
#print axioms shift_intertwines
#print axioms Protocol.intertwines

end ADM.Slice.Interference
