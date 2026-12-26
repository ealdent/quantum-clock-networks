import Formal.ClockInterveneMenuProjection

/-! The nearest stationary table is unique even when the underlying state is not. The gap is positive exactly for an energy transition visible across the two sites. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable (H : A → ℝ) (K : B → ℝ)

theorem vanish (u v : Panel H K → ℝ) : gap H K u v = 0 ↔ u = v := by
  constructor
  · intro h
    funext ⟨p,q⟩
    have e := (sum_eq_zero_iff_of_nonneg (fun (b : Button K) _ => mul_nonneg
      (weight_pos b).le (sum_nonneg fun (a : Button H) _ => mul_nonneg (weight_pos a).le
        (sq_nonneg (u (a,b) - v (a,b)))))).mp h q (mem_univ _)
    have t := (mul_eq_zero.mp e).resolve_left (weight_pos q).ne'
    have b := (sum_eq_zero_iff_of_nonneg (fun (a : Button H) _ =>
      mul_nonneg (weight_pos a).le (sq_nonneg (u (a,q) - v (a,q))))).mp t p (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp b).resolve_left (weight_pos p).ne'))
  rintro rfl
  simp [gap]

theorem zero_distance {R S : Table (A × B)} (r : State R) (s : State S) :
    discrepancy H K R S = 0 ↔ allRecords H K R S := by
  rw [finite r s]
  change gap H K (table H K R) (table H K S) = 0 ↔ _
  rw [vanish]
  exact ⟨fun h p q => congrFun h (p,q),fun h => funext fun ⟨p,q⟩ => h p q⟩

variable (L : Laws A B C D) {ρ : Table (A × B)} {τ : Table (C × D)}

def separation (ρ : Table (A × B)) (τ : Table (C × D)) :=
  discrepancy L.firstSite L.secondSite (arrange (tensor ρ τ)) (baseline L ρ τ)

theorem nearest (r : State ρ) (s : State τ) {S : Table (Lab A B C D)}
    (u : State S) (h : quiet L S) :
    separation L ρ τ ≤ discrepancy L.firstSite L.secondSite (arrange (tensor ρ τ)) S ∧
    (discrepancy L.firstSite L.secondSite (arrange (tensor ρ τ)) S = separation L ρ τ ↔
      allRecords L.firstSite L.secondSite (baseline L ρ τ) S) := by
  rw [orthogonal L r s u h,separation,← zero_distance _ _ (admitted L r s).1 u]
  exact ⟨le_add_of_nonneg_right (gap_pos _ _ (table _ _ _) (table _ _ _)),add_eq_left⟩

theorem decisive (r : State ρ) (s : State τ) :
    0 < separation L ρ τ ↔ L.active ρ τ := by
  obtain ⟨t,i,j⟩ := admitted L r s
  have z : 0 ≤ separation L ρ τ :=
    gap_pos _ _ (table _ _ (arrange (tensor ρ τ))) (table _ _ (baseline L ρ τ))
  have k := zero_distance L.firstSite L.secondSite (arrange_state (tensor_state r s)) t
  constructor
  · intro g
    by_contra n
    obtain ⟨S,u,q,v,b⟩ := (separated L r s).mpr n
    have b' := (zero_distance _ _ (arrange_state (tensor_state r s)) u).mpr b
    exact g.not_ge ((nearest L r s u (product_quiet L q v)).1.trans b'.le)
  intro a
  exact z.lt_of_ne fun e => (separated L r s).mp ⟨_,t,i,j,k.mp e.symm⟩ a
end Menu

end ClockNetwork.Intervene.Visibility
