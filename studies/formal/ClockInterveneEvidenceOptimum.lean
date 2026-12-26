import Formal.ClockInterveneEvidenceBenchmark

/-! The best stationary pass bound at fixed target power has order N to the minus one half. Explicit constants for integer budgets and no assumption of independent trials under the stationary hypothesis. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
open Renew Bridge

theorem as_event {O : Type} [Fintype A] [Fintype O] (rule : Question m → O → ℝ)
    (D : Detector A O) (H K : A → ℝ) (t : ℝ) (R : Table (Question m × A)) :
    tally (Filter.good rule) D H K t R = pass rule (play D H K t R) := by
  rw [tally,Filter.good,sum_filter]
  rfl

theorem size_choice {N m n : ℕ} (a : 0 < m) (t : 0 < n) (k : 4*n ≤ N) :
    attainable N (1-(m:ℝ)^2/(8*n*(strength bell bell upper lower)^2)) (ceiling m) := by
  obtain ⟨T,b⟩ := local_rate bellLaw Collective.BellLine.normalized
    Collective.BellLine.normalized matched
  letI : NeZero m := ⟨a.ne'⟩
  letI : NeZero n := ⟨t.ne'⟩
  let P := series (Places n) bell
  have e : State P := series_state (Places n) Collective.BellLine.normalized
  have v := reduction (Internal.fresh m true true (tensor P P))
  obtain ⟨y,z⟩ := b m n a t
  refine ⟨Places n, Places n → Pair,Fin n → Sheet,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    m,inferInstance,step m (gap bellLaw upper lower),energySum (Places n) bellLaw.meters,P,
    prepare m true true (tensor P P),scheduled bellLaw T n,
    Filter.good (rule bellLaw bell bell upper lower m n),?_,e,(prepared_state _ _ (tensor_state e e)).1,
    v,scheduled_fixed _ _ _,?_,?_⟩
  · rw [place_count]
    exact k
  · exact (y _ v).trans_eq (as_event _ (scheduled bellLaw T n) _ _ _ _).symm
  intro Y _ H K S j u D
  exact (as_event _ _ _ _ _ _).trans_le (z H K S j u D)

theorem bell_power {N r : ℕ} (p : 0 < r) (h : 32*r ≤ N) :
    attainable N (1-1/(r:ℝ)) (ceiling (grid N r)) := by
  obtain ⟨g,k,_⟩ := grid_size p h
  have a : 0 < grid N r := by omega
  rw [← parameters p a]
  exact size_choice a (by unfold rounds; positivity) k

theorem fixed_power {N r : ℕ} (p : 0 < r) (h : 32*r ≤ N) :
    (∀ f : ℝ, 0 ≤ f → attainable N (1-1/(r:ℝ)) f →
      1-1/(r:ℝ) ≤ 4 * Real.sqrt N * f) ∧
    ∃ f : ℝ, 0 ≤ f ∧ attainable N (1-1/(r:ℝ)) f ∧ 2*(N:ℝ)*f^2 ≤ 81*r := by
  obtain ⟨a,_,b⟩ := grid_size p h
  haveI : NeZero (grid N r) := ⟨by omega⟩
  exact ⟨fun _ d y => converse y d,
    ceiling _,(Filter.ceiling_positive _).le,bell_power p h,rate_bound (by omega) b⟩

theorem three_quarters {N : ℕ} (a : 128 ≤ N) :
    (∀ f : ℝ, 0 ≤ f → attainable N (3/4) f → 3/16 ≤ Real.sqrt N * f) ∧
    ∃ f : ℝ, 0 ≤ f ∧ attainable N (3/4) f ∧ Real.sqrt N * f < 13 := by
  have h := fixed_power (by decide : 0 < 4) a
  norm_num at h
  obtain ⟨l,f,p,b,k⟩ := h
  refine ⟨fun v g y => by linarith [l v g y],f,p,b,?_⟩
  have u : (Real.sqrt N * f)^2 ≤ 162 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  nlinarith
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
