import TorusQuadraticSequenceLetter

/-! # Ordered products of calibrated nonlinear readings from one launch -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c a C ε : ℝ} {u : Atlas s c} {A : Finset Site} {K : Set ↥neutral}

def observe (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral) (P : End) (t : ℝ) : End :=
  (U t).symm.toContinuousLinearEquiv.toContinuousLinearMap * P *
    (U t).toContinuousLinearEquiv.toContinuousLinearMap

theorem observe_apply (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral) (P : End) (t : ℝ)
    (x : ↥neutral) : observe U P t x = pull U P t t x := rfl

theorem observe_lip (U : ℝ → ↥neutral ≃ₗᵢ[ℂ] ↥neutral) (P : End) (t : ℝ)
    (x y : ↥neutral) : ‖observe U P t x - observe U P t y‖ ≤ ‖P‖ * ‖x-y‖ := by
  rw [observe_apply,observe_apply,pull,pull,← map_sub,LinearIsometryEquiv.norm_map,
    ← map_sub,← map_sub]
  exact (P.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

variable (ρ : TorusQuantum.Width) (w : Window u a)

/-- Factors appear in multiplication order, so the first listed operator
acts last on the vector. The times need not be ordered or distinct. -/
def actual (β : ScaleTT.Frame) : List (Letter ρ w) → (ℕ → Reading a) → End
  | [], _ => 1
  | L::Ls, τ => observe (clockU β ρ w) (L.source (τ 0)) (τ 0).val *
      actual β Ls (fun n => τ (n+1))

def ideal : List (Letter ρ w) → (ℕ → Reading a) → End
  | [], _ => 1
  | L::Ls, τ => L.target (τ 0) * ideal Ls (fun n => τ (n+1))

@[simp] theorem actual_nil (β : ScaleTT.Frame) (τ : ℕ → Reading a) :
    actual ρ w β [] τ = 1 := rfl

@[simp] theorem ideal_nil (τ : ℕ → Reading a) : ideal ρ w [] τ = 1 := rfl

theorem actual_cons (β : ScaleTT.Frame) (L : Letter ρ w) (Ls : List (Letter ρ w))
    (τ : ℕ → Reading a) :
    actual ρ w β (L::Ls) τ = observe (clockU β ρ w) (L.source (τ 0)) (τ 0).val *
      actual ρ w β Ls (fun n => τ (n+1)) := rfl

theorem ideal_cons (L : Letter ρ w) (Ls : List (Letter ρ w)) (τ : ℕ → Reading a) :
    ideal ρ w (L::Ls) τ = L.target (τ 0) * ideal ρ w Ls (fun n => τ (n+1)) := rfl

/-- The whole range of the limiting word on compact inputs lies in a
single compact set, allowing the next factor to see arbitrary earlier times. -/
theorem compact_outputs (Ls : List (Letter ρ w)) (hK : IsCompact K) :
    ∃ Q : Set ↥neutral, IsCompact Q ∧ ∀ x ∈ K, ∀ τ, ideal ρ w Ls τ x ∈ Q := by
  letI := compact_reading a
  induction Ls with
  | nil => exact ⟨K,hK,fun _ hx _ => hx⟩
  | cons L Ls ih =>
    obtain ⟨Q,hQ,hmem⟩ := ih
    refine ⟨_,(isCompact_univ.prod hQ).image L.joint,fun x hx τ => ?_⟩
    exact ⟨(τ 0,ideal ρ w Ls (fun n => τ (n+1)) x),⟨mem_univ _,hmem x hx _⟩,rfl⟩

/-- The same Planck threshold works for every independently selected list
of interrogation times, every input in a fixed compact set, and all matched frames. -/
theorem ordered_limit (Ls : List (Letter ρ w)) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ τ : ℕ → Reading a,
      ‖actual ρ w (atPlanck β h) Ls τ x - ideal ρ w Ls τ x‖ < ε := by
  induction Ls generalizing ε with
  | nil =>
    exact Eventually.of_forall fun _ _ _ _ _ _ => by
      rw [actual_nil,ideal_nil,sub_self,norm_zero]
      exact he
  | cons L Ls ih =>
    let η := ε / (|L.bound| + 1)
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨Q,hQ,hmem⟩ := compact_outputs ρ w Ls hK
    filter_upwards [ih hη,L.approx hQ hη] with h htail hhead β hm x hx τ
    let σ := fun n => τ (n+1)
    let y := ideal ρ w Ls σ x
    let z := actual ρ w (atPlanck β h) Ls σ x
    let U := clockU (atPlanck β h) ρ w
    let P := L.source (τ 0)
    have h₁ : ‖observe U P (τ 0).val z - observe U P (τ 0).val y‖ ≤ |L.bound| * η :=
      (observe_lip U P _ z y).trans
        (mul_le_mul ((L.bounded _).trans (le_abs_self _)) (htail β hm x hx σ).le
          (norm_nonneg _) (abs_nonneg _))
    have h₂ : ‖observe U P (τ 0).val y - L.target (τ 0) y‖ < η :=
      hhead β hm y (hmem x hx σ) (τ 0)
    have htri := dist_triangle (observe U P (τ 0).val z) (observe U P (τ 0).val y) (L.target (τ 0) y)
    simp only [dist_eq_norm] at htri
    refine htri.trans_lt ?_
    refine (add_lt_add_of_le_of_lt h₁ h₂).trans_eq ?_
    rw [← add_one_mul]
    exact mul_div_cancel₀ ε (by positivity : |L.bound| + 1 ≠ 0)

theorem ordered_tendsto (Ls : List (Letter ρ w)) {β : ScaleTT.Frame}
    (hm : Pair.Matched s β) (x : ↥neutral) (τ : ℕ → Reading a) :
    Tendsto (fun h => actual ρ w (atPlanck β h) Ls τ x) (𝓝[>] 0)
      (𝓝 (ideal ρ w Ls τ x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [ordered_limit ρ w Ls (isCompact_singleton (x:=x)) he] with h hh
  rw [dist_eq_norm]
  exact hh β hm x (mem_singleton x) τ

#print axioms compact_outputs
#print axioms ordered_limit
#print axioms ordered_tendsto

end ADM.Quantum.Osgood.Quadratic.Sequence
