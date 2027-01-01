import SplitFlatGram
import SplitFlatResponse

/-! # Uniform fixed-polynomial bounds on separated packets at every grid size -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
variable {n : ℕ}

open Wave.Cube (Frequency frame)
open MvPolynomial Grid Wave

private theorem finite_modes (v : Repeat.State) (a : Slot) (I : Finset Frequency)
    (f : Frequency → ℂ) (b : Frequency × Slot → ℝ)
    (hb : ∀ k, 0 ≤ b k) (hz : ∀ k, (k,a) ∉ v.vars → f k = 0)
    (h : ∀ k, ‖f k‖ ≤ b (k,a)) : ‖∑ k ∈ I, f k‖ ≤ ∑ k ∈ v.vars, b k := by
  let S := I.filter (fun k => (k,a) ∈ v.vars)
  have e : ∑ k ∈ S, f k = ∑ k ∈ I, f k :=
    sum_subset (filter_subset _ _) fun k hk h' => hz k (fun ha => h' (mem_filter.mpr ⟨hk,ha⟩))
  have hs : S.image (fun k => (k,a)) ⊆ v.vars := by
    intro z hz'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz'
    exact (mem_filter.mp hk).2
  rw [←e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => h k).trans ?_)
  have hi : Function.Injective (fun k : Frequency => (k,a)) := fun _ _ e => congrArg Prod.fst e
  rw [←sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => hb z)

private theorem sample_limit (x : Cube.Point) (k : Frequency) :
    ‖(Cube.wave x k : ℂ)‖ ≤ 8 := by
  have h (a : ℝ) : |Cube.cas a| ≤ 2 :=
    (abs_add_le _ _).trans ((add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)).trans_eq
      (by norm_num))
  rw [Complex.norm_real,Real.norm_eq_abs,Cube.wave,Fin.prod_univ_three,abs_mul,abs_mul]
  calc
    _ ≤ 2 * 2 * (2:ℝ) := by gcongr <;> apply h
    _ = 8 := by norm_num

private theorem vac_prepend (v : Repeat.State) (a : Grid.Label Frequency Slot) (U : Repeat.End) :
    gram 1 (prepend Cube.scale a U v) =
      lowerCoeff Cube.scale a * gram 1 (U (pderiv (mode a) v)) := by
  rw [prepend_apply,gram_add_right,gram_smul_right,gram_smul_right,←gram_lower,pderiv_one]
  simp [gram]

/-- Only finitely many derivatives of a fixed external state contribute at each step. -/
theorem vacuum_word_bound (v : Repeat.State) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (l : List (Addr n Slot)), l.length ≤ d →
      ‖gram 1 ((Fock n).W l v)‖ ≤ C := by
  induction d generalizing v with
  | zero =>
    refine ⟨‖gram 1 v‖ + 1,by positivity,fun n l hl => ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl),Family.W_nil,Module.End.one_apply]
    exact le_add_of_nonneg_right zero_le_one
  | succ d ih =>
    choose c hc hc' using fun i => ih (pderiv i v)
    let b (i : Frequency × Slot) := 8 * (|Cube.scale| * c i)
    have hb (i) : 0 ≤ b i := by have := hc i; unfold b; positivity
    have hs : 0 ≤ ∑ i ∈ v.vars, b i := sum_nonneg fun i _ => hb i
    refine ⟨‖gram 1 v‖ + 1 + ∑ i ∈ v.vars, b i,by positivity,fun n L hL => ?_⟩
    cases L with
    | nil =>
      rw [Family.W_nil,Module.End.one_apply]
      exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right hs)
    | cons a l =>
      have hl := Nat.le_of_succ_le_succ hL
      let F := frame (n+1)
      change ‖gram 1 ((F.family Slot).W (a::l) v)‖ ≤ _
      rw [F.normal,gram_sum]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ ‖gram 1 v‖ + 1))
      refine finite_modes v a.2.1 _ _ b hb ?_ ?_
      · intro k hk
        rw [show F.s = Cube.scale from rfl,vac_prepend,show mode (k,a.2) = (k,a.2.1) from rfl,
          pderiv_eq_zero_of_notMem_vars hk,map_zero]
        simp
      intro k
      rw [show F.s = Cube.scale from rfl,vac_prepend,norm_mul,norm_mul]
      have hco : ‖lowerCoeff Cube.scale (k,a.2)‖ = |Cube.scale| := by
        cases hq : a.2.2 <;> simp [lowerCoeff,hq,Complex.norm_I]
      rw [hco]
      exact mul_le_mul (sample_limit _ _) (mul_le_mul_of_nonneg_left
        (hc' (k,a.2.1) n l hl) (abs_nonneg _)) (by positivity) (by norm_num)

#print axioms vacuum_word_bound
end ADM.Split.FlatPair
