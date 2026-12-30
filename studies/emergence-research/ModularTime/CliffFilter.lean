import ModularTime.CliffLaw

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {I : Type*} {R : I → Op H} {C : I → I → ℝ} {g : H}
  {n : ℕ} {c : I → ℝ}

theorem mono {r : ℕ} (h : r ≤ n) : sector R g r ≤ sector R g n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,z,rfl⟩
  exact branch_mem (z.trans h)

theorem next_sector (i : I) {x : H} (h : x ∈ sector R g n) :
    R i x ∈ sector R g (n+1) := by
  have p : sector R g n ≤ (sector R g (n+1)).comap (R i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,z,rfl⟩
    have b : branch R g (i::l) ∈ sector R g (n+1) := branch_mem (by simpa)
    rw [branch,yes_apply] at b
    apply Submodule.mem_comap.mpr
    have k := (sector R g (n+1)).smul_mem (2:ℂ) b
    rw [smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul] at k
    exact (Submodule.add_mem_iff_right _ (branch_mem (z.trans (by omega)))).mp k
  exact p h

variable [Fintype I]

def combine (R : I → Op H) (c : I → ℝ) : Op H :=
  ∑ i, (c i:ℂ) • R i

theorem value (R : I → Op H) (c : I → ℝ) (x : H) :
    combine R c x = ∑ i, (c i:ℂ) • R i x := by
  simp [combine,LinearMap.sum_apply]

theorem combine_sym (a : ∀ i, Bit (R i)) (x y : H) :
    ⟪combine R c x,y⟫_ℂ = ⟪x,combine R c y⟫_ℂ := by
  rw [value,value,sum_inner,inner_sum]
  simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal,Bit.sym (a _)]

theorem anticomm (h : ∀ i j x, x ∈ sector R g n → defect (R i) (R j) (C i j) x=0)
    (z : ∀ j, ∑ i, c i*C i j=0)
    (j : I) {x : H} (b : x ∈ sector R g n) :
    combine R c (R j x) + R j (combine R c x) = 0 := by
  rw [value,value,map_sum,← Finset.sum_add_distrib]
  calc
    _ = ∑ i, ((2:ℂ)*((c i*C i j:ℝ):ℂ)) • x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have u := h i j x b
      rw [vector,sub_eq_zero] at u
      rw [map_smul,← smul_add,u,smul_smul,Complex.ofReal_mul]
      module
    _ = 0 := by rw [← Finset.sum_smul,← Finset.mul_sum,← Complex.ofReal_sum,z]; simp

theorem null (a : ∀ i, Bit (R i))
    (h : ∀ i j x, x ∈ sector R g n → defect (R i) (R j) (C i j) x=0)
    (z : ∀ j, ∑ i, c i*C i j=0)
    {x : H} (b : x ∈ sector R g n) : combine R c x = 0 := by
  have u : combine R c (combine R c x) + combine R c (combine R c x) = 0 := by
    conv_lhs =>
      lhs
      arg 2
      rw [value]
    conv_lhs =>
      rhs
      rw [value]
    rw [map_sum,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun i _ => by rw [map_smul,← smul_add,anticomm h z i b,smul_zero])
  rw [← two_smul ℂ] at u
  have v := (smul_eq_zero.mp u).resolve_left (by norm_num)
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [combine_sym a,v,inner_zero_right]

/-- A zero row combination of the real Gram vanishes one step beyond the
prefix sector where the algebra has already been established. -/
theorem one_more (a : ∀ i, Bit (R i))
    (h : ∀ i j x, x ∈ sector R g n → defect (R i) (R j) (C i j) x=0)
    (z : ∀ j, ∑ i, c i*C i j=0)
    (x : H) (b : x ∈ sector R g (n+1)) : combine R c x=0 := by
  apply vanish _ x b
  rintro (_|⟨i,l⟩) k
  · exact null a h z (branch_mem (Nat.zero_le _))
  have m : l.length ≤ n := by simpa using k
  have t := null a h z (branch_mem m)
  have w := anticomm h z i (branch_mem m)
  rw [t,map_zero,add_zero] at w
  rw [branch,yes_apply,map_smul,map_add,t,w,add_zero,smul_zero]

end ModularTime.Clifford

