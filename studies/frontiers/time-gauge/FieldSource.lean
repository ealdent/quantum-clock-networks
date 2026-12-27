import Frontiers.time_gauge.extensions.Outgoing

/-! Put the three solutions into actual orthonormal levels of the field
at rest. The superposition solves the field constraint with no amplitude
outside the selected levels. -/
namespace SizeIVP
open Complex Finset Modes SizeRead
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {k q m : ℝ} {x : Fin 3 → States ι}

def levelsAt (m : ℝ) (x : Fin 3 → States ι) :=
  ∀ i, calm m (x i) = (level (2*m) i : ℂ) • x i

def orthogonal (x : Fin 3 → States ι) :=
  ∀ i j, inner ℂ (x i) (x j) = if i = j then 1 else 0

theorem select (m0 : 0 < m) (count : 2 ≤ Fintype.card ι) :
    ∃ x : Fin 3 → States ι, levelsAt m x ∧ orthogonal x := by
  have ex (i : Fin 3) : ∃ z : States ι, ‖z‖ = 1 ∧
      calm m z = (level (2*m) i : ℂ) • z := by
    obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s:=univ (α:=ι)) (n:=i.val)
      (by rw [card_univ];omega)
    obtain ⟨y,ny,e⟩ := Modes.levels m S
    rw [sz] at e
    refine ⟨(‖y‖:ℂ)⁻¹ • y,?_,?_⟩
    · rw [norm_smul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr ny)]
    · rw [map_smul,e,smul_comm]
      rfl
  choose y u g using ex
  refine ⟨y,g,?_⟩
  intro i j
  by_cases e : i = j
  · subst j
    simp [inner_self_eq_norm_sq_to_K,u]
  rw [if_neg e]
  have d := calm_sym m (y i) (y j)
  change inner ℂ (calm m (y i)) (y j) = inner ℂ (y i) (calm m (y j)) at d
  rw [g,g,inner_smul_left,inner_smul_right,conj_ofReal] at d
  have ne : (level (2*m) i : ℂ) ≠ level (2*m) j := by
    intro h
    have a := ofReal_inj.mp h
    unfold level at a
    exact e (Fin.ext (by exact_mod_cast mul_left_cancel₀ (by positivity : 2*m ≠ 0) a))
  exact (mul_eq_zero.mp (by rw [sub_mul,d,sub_self] :
    ((level (2*m) i : ℂ)-level (2*m) j) * inner ℂ (y i) (y j) = 0)).resolve_left (sub_ne_zero.mpr ne)

def make (x : Fin 3 → States ι) (f : ℝ → Triple) (s : ℝ) := ∑ i, f s i • x i

theorem recover (h : orthogonal x) (f : ℝ → Triple) : sample x (make x f) = f := by
  funext s i
  simp [sample,make,inner_sum,inner_smul_right,h _ _]

def fieldEq (k q m : ℝ) (Ψ Ψ' : ℝ → States ι) :=
  (∀ s, 1 ≤ s → HasDerivAt Ψ (Ψ' s) s) ∧
    ∀ s, 1 ≤ s → HasDerivAt Ψ' (-((((k*s^q)^2:ℝ):ℂ) • Ψ s + calm m (Ψ s))) s

theorem rest {f g : ℝ → Triple} (h : evolves k q (2*m) f g)
    (ex : levelsAt m x) : fieldEq k q m (make x f) (make x g) := by
  constructor
  · intro s hs
    exact HasDerivAt.fun_sum (u:=univ) (A:=fun i t => f t i • x i)
      (A':=fun i => g s i • x i) (fun i _ => ((h i).1 s hs).smul_const (x i))
  intro s hs
  have a := HasDerivAt.fun_sum (u:=univ) (A:=fun i t => g t i • x i)
    (A':=fun i => (-((potential k q (level (2*m) i) s:ℂ) * f s i)) • x i)
    (fun i _ => ((h i).2 s hs).smul_const (x i))
  convert a using 1
  simp only [make,smul_sum,map_sum,map_smul,ex _,← sum_add_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [potential,ofReal_add,neg_smul,smul_smul,smul_smul,← add_smul]
  rw [add_mul,mul_comm (level (2*m) i : ℂ)]

theorem instantiate (hk : 0 < k) (hq : -1 < q) (hm : 0 < m)
    (count : 2 ≤ Fintype.card ι) (u : Triple) :
    ∃ (x : Fin 3 → States ι) (Ψ Ψ' : ℝ → States ι),
      levelsAt m x ∧ orthogonal x ∧ fieldEq k q m Ψ Ψ' ∧
      make x (sample x Ψ) = Ψ ∧ growing k q (2*m) u (sample x Ψ) := by
  obtain ⟨x,lev,ok⟩ := select hm count
  obtain ⟨f,g,r,w⟩ := realize hk hq (by positivity : 0 < 2*m) u
  refine ⟨x,make x f,make x g,lev,ok,rest r lev,?_,?_⟩
  · rw [recover ok]
  · rwa [recover ok]

end
end SizeIVP
