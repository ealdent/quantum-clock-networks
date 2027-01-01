import TorusQuadraticSingularHigh

/-! Transfer a vacuum bound to arbitrary fixed inputs for contractions
whose supports eventually avoid any prescribed finite collection of modes. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Singular
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Pair (left right restricted restricted_apply E_coord seated seated_cover down down_norm
  unitEntry state unit gain v Matched)
open Pair.Escape (project project_apply project_inner project_idem project_le project_distance
  mass_sum high high_injective high_bound floor_pos wave_floor approximate)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000

variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S A : Finset Site}


open AntiWick (basis)
open Fluct (E_norm seat seat_succ seats_cover E_basis)

/-- Moving one spectator through a genuine extension costs no norm. No
bound is needed on the extension away from the neutral sector. -/
private theorem outside_norm {F : Space →L[ℂ] Space}
    (hf : ∀ i : AllMode, (∀ j ∈ S, ∀ b : Bool, i ≠ .inr (j,b)) →
      ∀ n m : ℕ, Commute F (Fluct.E i n m))
    (hμ : μ ∈ quiet S) :
    ‖F (basis AllMode μ)‖ ≤ ‖F (basis AllMode 0)‖ := by
  induction μ using Multiset.induction_on with
  | empty => exact le_rfl
  | @cons i μ ih =>
    have hi : ∀ j ∈ S, ∀ b : Bool, i ≠ .inr (j,b) := by
      rintro j hj b rfl
      exact hμ j hj b (Multiset.mem_cons_self _ _)
    have hu := ih fun j hj b hb => hμ j hj b (Multiset.mem_cons_of_mem hb)
    obtain ⟨n,r,rfl⟩ := seats_cover i μ
    have he := E_basis i (n+1) n n r
    rw [if_pos rfl] at he
    rw [← seat_succ,← he,← ContinuousLinearMap.mul_apply,(hf i hi (n+1) n).eq,
      ContinuousLinearMap.mul_apply]
    exact ((Fluct.E i (n+1) n).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (E_norm _ _ _)).trans hu)

theorem finite_norm {P : End} (hp : Supported S P) (x : ↥neutral)
    (A : Finset AllOcc) (hA : ∀ μ ∈ A, μ ∈ quiet S)
    {y : ↥neutral} (hy : y.val = AntiWick.project A x.val) :
    ‖P y‖ ≤ (∑ μ ∈ A, ‖x.val μ‖) * ‖P vacuum‖ := by
  obtain ⟨F,hF,h⟩ := hp
  change ‖(P y).val‖ ≤ _ * ‖(P vacuum).val‖
  rw [hF,hF,hy,AntiWick.project_apply,map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ hμ => ?_)
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (outside_norm h (hA μ hμ)) (norm_nonneg _)

theorem Vacates.transfer {B : ℕ → Finset Site} (hB : Vacates B) (x : ↥neutral)
    (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ P : End, Supported (B n) P →
      ‖P‖ ≤ 1 → ‖P vacuum‖ < η → ‖P x‖ < ε := by
  have ht : Tendsto (fun A => AntiWick.project A x.val) atTop (𝓝 x.val) := by
    simp only [AntiWick.project_apply]
    exact (basis AllMode).hasSum_repr x.val
  obtain ⟨A,hA⟩ := (ht.eventually (Metric.ball_mem_nhds x.val (half_pos he))).exists
  have hy : AntiWick.project A x.val ∈ neutral := by
    intro μ hμ
    rw [AntiWick.project_coeff,x.property μ hμ,ite_self]
  let y : ↥neutral := ⟨_,hy⟩
  let C := ∑ μ ∈ A, ‖x.val μ‖
  have hc : 0 < C + 1 := by unfold C; positivity
  refine ⟨ε/2/(C+1),div_pos (half_pos he) hc,?_⟩
  have ho := (eventually_all_finset A).mpr (fun μ _ => hB.quiet μ)
  filter_upwards [ho] with n hn P hp hP hv
  have h₁ : ‖P y‖ < ε/2 :=
    (finite_norm hp x A hn (y:=y) rfl).trans_lt
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _)).trans_lt ((lt_div_iff₀' hc).mp hv))
  have h₂ : ‖P x - P y‖ < ε/2 := by
    rw [← map_sub]
    refine ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)).trans_lt ?_
    rw [← dist_eq_norm,dist_comm]
    exact hA
  exact (norm_le_norm_sub_add _ (P y)).trans_lt ((add_lt_add h₂ h₁).trans_eq (add_halves _))

#print axioms finite_norm
#print axioms Vacates.transfer
end ADM.Quantum.Osgood.Quadratic.Singular
