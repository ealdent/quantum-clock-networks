import TorusQuadraticSingularBase

/-! The downward pair shifts can feed the all-vacant event only from
mutually disjoint occupation sets. No independence hypothesis is used. -/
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


/-- One selected site can be occupied in the source. The remaining sites
of the window have an empty left slot. Outside S there is no restriction. -/
def input (S : Finset Site) (i : Site) : Set AllOcc :=
  {μ | left i ∈ μ ∧ ∀ j ∈ S, left j ∈ μ → j = i}

theorem seated_input {r : AllOcc} (h : seated (left i) (right i) n n r ∈ quiet S) :
    seated (left i) (right i) (n+1) (n+1) r ∈ input S i := by
  refine ⟨by simp [seated,Multiset.mem_replicate],?_⟩
  intro j hj hv
  have hu : left j ∉ r := by
    intro hm
    apply h j hj true
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inr hm)))
  unfold left at hu
  simp [seated,Multiset.mem_replicate,hu,left,right] at hv
  exact hv.elim id And.right

theorem unit_input (S : Finset Site) (i : Site) (n : ℕ) (x : ↥neutral) :
    clear S (restricted i n (n+1) x) =
      clear S (restricted i n (n+1) (project (input S i) x)) := by
  refine Subtype.ext (lp.ext (funext fun μ => ?_))
  obtain ⟨a,b,r,hl,hr,rfl⟩ := seated_cover (left i) (right i) μ
  rw [clear,project_apply,project_apply,restricted_apply,restricted_apply,E_coord hl hr,E_coord hl hr]
  by_cases h : a = n ∧ b = n
  · obtain ⟨rfl,rfl⟩ := h
    split
    · next hμ => rw [project_apply,if_pos (seated_input hμ)]
    · rfl
  rw [if_neg h,if_neg h]

theorem down_input (S : Finset Site) (i : Site) (M : ℕ) (x : ↥neutral) :
    clear S (down i M x) = clear S (down i M (project (input S i) x)) := by
  simp only [down,ContinuousLinearMap.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun n _ => unit_input S i n x

theorem source_test (S : Finset Site) (i : Site) (M : ℕ) (x : ↥neutral) (z : ℂ) :
    ‖z‖ * ‖clear S x‖ ≤ ‖down i M x - z • x‖ + ‖project (input S i) x‖ := by
  have h₁ := (clear S).le_opNorm (down i M x - z • x)
  rw [clear_norm,one_mul,map_sub,map_smul,norm_sub_rev] at h₁
  rw [← norm_smul]
  refine (norm_le_norm_sub_add _ (clear S (down i M x))).trans (add_le_add h₁ ?_)
  rw [down_input]
  exact (project_le (quiet S) _).trans (((down i M).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (down_norm _ _)))

theorem source_point (S : Finset Site) (x : ↥neutral) (μ : AllOcc) :
    ∑ i ∈ S, ‖(project (input S i) x).val μ‖ ^ 2 ≤ ‖x.val μ‖ ^ 2 := by
  have hcard : (S.filter fun i => μ ∈ input S i).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj =>
      (Finset.mem_filter.mp hj).2.2 i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2.1
  have he (i : Site) : ‖(project (input S i) x).val μ‖ ^ 2 =
      if μ ∈ input S i then ‖x.val μ‖ ^ 2 else 0 := by
    rw [project_apply]
    split <;> simp
  simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast hcard)

theorem source_mass (S : Finset Site) (x : ↥neutral) :
    ∑ i ∈ S, ‖project (input S i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h (A : Finset Site) : HasSum (fun μ => ∑ i ∈ A, ‖(project (input S i) x).val μ‖ ^ 2)
      (∑ i ∈ A, ‖project (input S i) x‖ ^ 2) := by
    induction A using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (hasSum_zero (α:=ℝ) (β:=AllOcc))
    | @insert i A hi ih =>
      simpa only [Finset.sum_insert hi] using (Pair.Escape.mass_sum (project (input S i) x)).add ih
  exact hasSum_le (source_point S x) (h S) (Pair.Escape.mass_sum x)

theorem clear_bound (S : Finset Site) (hx : ‖x‖ = 1) (hb : 0 < b) (hε : 0 < ε)
    (hS : 1 < (S.card:ℝ) * (b*ε/2)^2)
    (h : ∀ i ∈ S, ∃ M : ℕ, ∃ z : ℂ, b ≤ ‖z‖ ∧ ‖down i M x - z • x‖ ≤ b*ε/2) :
    ‖clear S x‖ < ε := by
  by_contra! hbad
  have h₀ : ∀ i ∈ S, (b*ε/2)^2 ≤ ‖project (input S i) x‖^2 := by
    intro i hi
    obtain ⟨M,z,hz,hd⟩ := h i hi
    have hf := (mul_le_mul hz hbad hε.le (norm_nonneg _)).trans (source_test S i M x z)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hf,hd]) 2
  have he := (Finset.sum_le_sum h₀).trans (source_mass S x)
  rw [Finset.sum_const,nsmul_eq_mul,hx,one_pow] at he
  exact (not_lt.mpr he) hS

#print axioms down_input
#print axioms source_test
#print axioms source_mass
#print axioms clear_bound
end ADM.Quantum.Osgood.Quadratic.Singular
