import ModularTime.CliffDepth

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {I : Type*} {R : I → Op H} {C : I → I → ℝ} {g : H}
  {n : ℕ} {A B : Op H} {z : ℂ}

def difference (A B : Op H) (z : ℂ) := B - z • A

theorem difference_apply (A B : Op H) (z : ℂ) (x : H) :
    difference A B z x = B x - z • A x := by simp [difference]

theorem reduce (u : AlgebraOn R g C n) (i j k : I) {x : H}
    (w : x ∈ sector R g n) :
    difference (R i) (R j) z (R k x) =
        ((2:ℂ)*C j k-z*((2:ℂ)*C i k)) • x - R k (difference (R i) (R j) z x) := by
  have p := u i k x w
  have q := u j k x w
  rw [vector,sub_eq_zero,← eq_sub_iff_add_eq] at p q
  rw [difference_apply,difference_apply,p,q,map_sub,map_smul]
  module

/-- A complex dependence among two first vectors lowers the length
filtration, even when the same dependence of operators is false. -/
theorem shorten (u : AlgebraOn R g C n) {i j : I} (p : z • R i g=R j g)
    (l : List I) (w : l.length ≤ n+1) :
    difference (R i) (R j) z (branch R g l) ∈ sector R g (l.length-1) := by
  let D := difference (R i) (R j) z
  have dg : D g = 0 := by rw [difference_apply,p,sub_self]
  induction l with
  | nil =>
    change D g ∈ _
    rw [dg]
    exact Submodule.zero_mem _
  | cons k l ih =>
    have h : l.length ≤ n := by simpa using w
    have v := ih (h.trans (Nat.le_succ n))
    have r : R k (D (branch R g l)) ∈ sector R g l.length := by
      cases l with
      | nil =>
        rw [branch,dg,map_zero]
        exact Submodule.zero_mem _
      | cons j' l =>
        exact next_sector k v
    rw [branch,yes_apply,map_smul,map_add,reduce u i j k (branch_mem h),
      List.length_cons,Nat.add_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (mono (Nat.sub_le _ _) v)
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ (branch_mem le_rfl)) r))

theorem parallel_identity (a : Bit A) (b : Bit B)
    {x : H} (p : z • A x=B x) (c : ℝ) :
    z • defect A B c x = (1+z^2-z*((2:ℂ)*c)) • x := by
  have v : z • B (A x)=x := by rw [← map_smul,p,b.inv]
  rw [vector,← p,map_smul,a.inv,smul_sub,smul_add,v]
  module

theorem defect_sym (a : Bit A) (b : Bit B) (c : ℝ) (x y : H) :
    ⟪defect A B c x,y⟫_ℂ = ⟪x,defect A B c y⟫_ℂ := by
  simp only [vector,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,map_mul,map_ofNat,Complex.conj_ofReal,a.sym,b.sym]
  ring

theorem raise_parallel (a : ∀ i, Bit (R i)) (e : g≠0)
    (u : AlgebraOn R g C n) {i j : I} (p : z • R i g=R j g) :
    Kills R g (n+1) (defect (R i) (R j) (C i j)) := by
  have b : z≠0 := by
    rintro rfl
    rw [zero_smul] at p
    exact e (by rw [← (a j).inv g,← p,map_zero])
  have t := parallel_identity (a i) (a j) p (C i j)
  rw [u i j g (branch_mem (l := []) (Nat.zero_le _)),smul_zero,eq_comm] at t
  have coeff := (smul_eq_zero.mp t).resolve_right e
  intro x y
  apply vanish _ x y
  intro l w
  have v := u i j _ (mono (show l.length-1 ≤ n by omega) (shorten u p l w))
  rw [difference_apply,map_sub,map_smul,left (a i),right (a j),sub_eq_zero] at v
  have s := parallel_identity (a i) (a j) v.symm (C i j)
  rw [coeff,zero_smul] at s
  have h := (smul_eq_zero.mp s).resolve_left b
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [defect_sym (a i) (a j),h,inner_zero_right]

end ModularTime.Clifford

