import SplitCloudScale

/-! # A uniform matrix bound for one normalized Wick word -/
noncomputable section
namespace ADM.Split.Cloud
open SplitLimit SplitWick Grid Wave MvPolynomial
open Wave.Cube (side frame Frequency)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

private theorem sparse {α β : Type} [DecidableEq β] (s : Finset β)
    (c : β → ℝ) (hc : ∀ b, 0 ≤ c b) (p : α → β) (hp : Function.Injective p)
    (I : Finset α) (f : α → ℂ) (hz : ∀ a, p a ∉ s → f a = 0)
    (hf : ∀ a, ‖f a‖ ≤ c (p a)) : ‖∑ a ∈ I, f a‖ ≤ ∑ b ∈ s, c b := by
  let J := I.filter (fun a => p a ∈ s)
  have hJ : J ⊆ I := Finset.filter_subset _ _
  have he : ∑ a ∈ J, f a = ∑ a ∈ I, f a :=
    Finset.sum_subset hJ fun a ha hn => hz a (fun h => hn (Finset.mem_filter.mpr ⟨ha,h⟩))
  have hs : J.image p ⊆ s := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp ha).2
  rw [←he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => hf a).trans ?_)
  rw [←Finset.sum_image hp.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun b _ _ => hc b

private theorem wave_bound (x : Cube.Point) (k : Frequency) :
    ‖(Cube.wave x k : ℂ)‖ ≤ 8 := by
  have h (a : ℝ) : |Cube.cas a| ≤ 2 :=
    (abs_add_le _ _).trans ((add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)).trans_eq
      (by norm_num))
  rw [Complex.norm_real,Real.norm_eq_abs,Cube.wave,Fin.prod_univ_three,abs_mul,abs_mul]
  calc
    _ ≤ 2 * 2 * (2:ℝ) := by gcongr <;> apply h
    _ = 8 := by norm_num

variable {κ : Type}

private theorem prepend_bound (u v : Poly Frequency κ) (U : Op Frequency κ)
    (a : Label Frequency κ) :
    ‖gram u (prepend Cube.scale a U v)‖ ≤
      |Cube.scale| * (‖gram (pderiv (mode a) u) (U v)‖ +
        ‖gram u (U (pderiv (mode a) v))‖) := by
  rw [prepend_apply,gram_add_right,gram_smul_right,gram_smul_right,←gram_lower,mul_add]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,norm_mul]
  cases hb : a.2.2 <;> simp [raiseCoeff,lowerCoeff,hb,Complex.norm_I]

variable [DecidableEq κ]

private theorem prepend_zero (u v : Poly Frequency κ) (U : Op Frequency κ)
    (a : Label Frequency κ) (h : mode a ∉ u.vars ∪ v.vars) :
    gram u (prepend Cube.scale a U v) = 0 := by
  have hu : mode a ∉ u.vars := fun hu => h (Finset.mem_union_left _ hu)
  have hv : mode a ∉ v.vars := fun hv => h (Finset.mem_union_right _ hv)
  rw [prepend_apply,gram_add_right,gram_smul_right,gram_smul_right,←gram_lower,
    pderiv_eq_zero_of_notMem_vars hu,pderiv_eq_zero_of_notMem_vars hv,map_zero]
  simp [gram]

/-- Before rescaling, only modes appearing in the two external states can
contribute at the first slot. Derivatives keep the recursive tests finite. -/
theorem system_bound (u v : Poly Frequency κ) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (l : Word j κ), l.length ≤ d →
      ‖gram u (((W.system (W.index j) κ).W l) v)‖ ≤ C := by
  induction d generalizing u v with
  | zero =>
    refine ⟨‖gram u v‖ + 1,by positivity,fun j l hl => ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl),Family.W_nil,Module.End.one_apply]
    exact le_add_of_nonneg_right zero_le_one
  | succ d ih =>
    choose c hc hc' using fun i => ih (pderiv i u) v
    choose b hb hb' using fun i => ih u (pderiv i v)
    let B (i : Frequency × κ) := 8 * (|Cube.scale| * (c i + b i))
    have hB (i) : 0 ≤ B i := by
      have := hc i
      have := hb i
      unfold B
      positivity
    let T := u.vars ∪ v.vars
    have hT : 0 ≤ ∑ i ∈ T, B i := Finset.sum_nonneg fun i _ => hB i
    refine ⟨‖gram u v‖ + 1 + ∑ i ∈ T, B i,by positivity,fun j L hL => ?_⟩
    cases L with
    | nil =>
      rw [Family.W_nil,Module.End.one_apply]
      exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right hT)
    | cons a l =>
      have hl := Nat.le_of_succ_le_succ hL
      let F := frame (side j)
      change ‖gram u (((F.family κ).W (a::l)) v)‖ ≤ _
      rw [F.normal,gram_sum]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ ‖gram u v‖ + 1))
      apply sparse T B hB (fun k => (k,a.2.1)) (fun _ _ e => congrArg Prod.fst e)
      · intro k hk
        rw [show F.s = Cube.scale from rfl,prepend_zero u v _ (k,a.2) hk,mul_zero]
      intro k
      rw [norm_mul]
      apply mul_le_mul (wave_bound _ _) _ (norm_nonneg _) (by norm_num)
      refine (prepend_bound u v _ (k,a.2)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (add_le_add (hc' _ j l hl) (hb' _ j l hl)) (abs_nonneg _)

/-- Uniform over all sites, component labels, and cutoffs, with no
finiteness assumption on the component type. -/
theorem word_bound (u v : Poly Frequency κ) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (l : Word j κ), l.length ≤ d →
      ‖gram u (((S j κ).W l) v)‖ ≤ C * (t j)⁻¹ ^ l.length := by
  obtain ⟨C,hC,h⟩ := system_bound u v d
  refine ⟨C,hC,fun j l hl => ?_⟩
  rw [S_W,LinearMap.smul_apply,gram_smul_right,norm_mul,norm_pow,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (t_pos j),mul_comm]
  exact mul_le_mul_of_nonneg_right (h j l hl) (pow_nonneg (inv_nonneg.mpr (t_pos j).le) _)

#print axioms system_bound
#print axioms word_bound
end ADM.Split.Cloud
