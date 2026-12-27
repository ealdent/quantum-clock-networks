import Frontiers.programmable_measurements.extensions.Exclusion

/-! Closed form trine measurement and its simulable approximation.
Choose one of three unordered pairs, then do one projective test. -/
namespace ProgMenu.Trine
open Matrix ProgMeas Finset
open scoped ComplexOrder
noncomputable section

theorem idem (i : Fin 3) : proj i * proj i = proj i := by
  ext a b
  have e : (∑ c, star (v i c) * v i c) = 1 := by
    simpa only [dotProduct, Pi.star_apply] using unit i
  simp only [proj,ketBra,Matrix.mul_apply,of_apply]
  calc
    _ = v i a * (∑ c, star (v i c) * v i c) * star (v i b) := by
      rw [Finset.mul_sum,Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [e,mul_one]

theorem adj (i : Fin 3) : (proj i)ᴴ = proj i := (proj_state i).1.1

theorem compl (i : Fin 3) : ((1:Op)-proj i).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self ((1:Op)-proj i)
  simpa only [conjTranspose_sub,conjTranspose_one,adj,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
    Matrix.mul_one,idem,sub_self,sub_zero] using h

def target : Target 2 3 := fun i => (2/3:ℝ) • ((1:Op) - proj i)

theorem legitimate : IsPOVM target := by
  refine ⟨fun i => (compl i).smul (show (0:ℝ) ≤ 2/3 by norm_num),?_⟩
  simp only [target,← Finset.smul_sum,Finset.sum_sub_distrib,tight,sum_const,card_univ,Fintype.card_fin]
  module

theorem forbidden (i : Fin 3) : read (target i) (v i) = 0 := by
  rw [read,← trace_mul_ketBra]
  change (target i * proj i).trace.re = 0
  simp [target,Matrix.sub_mul,idem]

theorem gap : (2-r)/6 > 0 := by linarith [r_lt]

def Near (P : Target 2 3) (δ : ℝ) :=
  ∀ ρ : Op, IsState ρ →
    tvDist (fun i => (P i * ρ).trace.re) (fun i => (target i * ρ).trace.re) ≤ δ

theorem need {P : Target 2 3} {δ : ℝ} (p : P ∈ simulable 2 3) (s : Near P δ) :
    (2-r)/6 ≤ δ := by
  have each (i : Fin 3) : read (P i) (v i) ≤ δ := by
    have e := effect_expectation_close (physical p).2 legitimate.2 s i (v i)
      (by simpa only [dotProduct, Pi.star_apply] using unit i)
    change |read (P i - target i) (v i)| ≤ δ at e
    have z : read (P i - target i) (v i) = read (P i) (v i) - read (target i) (v i) := by
      rw [read,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]; rfl
    rw [z,forbidden,sub_zero] at e
    exact le_trans (le_abs_self _) e
  have h := (floor p).trans (sum_le_sum (s := univ) (fun i _ => each i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith

theorem outside : target ∉ simulable 2 3 := by
  intro h
  apply (not_le.mpr gap)
  exact need h (fun ρ _ => by simp [tvDist])

/-- The first outcome of the binary test separating two signals. -/
def arm (i j : Fin 3) : Op := (1/2:ℝ) • (1:Op) + (r/3) • (proj j - proj i)

theorem arm_sum (i j : Fin 3) : arm i j + arm j i = 1 := by
  unfold arm
  module

theorem arm_sq {i j k : Fin 3} (s : proj i + proj j + proj k = (3/2:ℝ) • (1:Op)) :
    arm i j * arm i j = arm i j := by
  have hs : proj i + proj j = (3/2:ℝ) • (1:Op) - proj k := eq_sub_of_add_eq s
  have hd : (proj j - proj i)*(proj j - proj i) = (3/4:ℝ) • (1:Op) := by
    calc
      _ = (2:ℝ) • (proj i + proj j) - (proj i + proj j)*(proj i + proj j) := by
        simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,idem]
        module
      _ = _ := by
        rw [hs]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.one_mul,Matrix.mul_one,idem]
        module
  have a : (r/3)*(r/3) = 1/3 := by nlinarith [r_sq]
  unfold arm
  simp only [Matrix.mul_add,Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,hd,smul_smul]
  rw [smul_add (r/3),smul_smul (r/3) (r/3*(3/4)),← mul_assoc, a]
  module

theorem arm_herm (i j : Fin 3) : (arm i j).IsHermitian := by
  unfold IsHermitian arm
  simp only [conjTranspose_add,conjTranspose_smul,conjTranspose_sub,adj,star_trivial,
    conjTranspose_one]

theorem arm_trace (i j : Fin 3) : (arm i j).trace = 1 := by
  norm_num [arm,trace_add,trace_smul,trace_sub,(proj_state i).2,(proj_state j).2,
    trace_one,Complex.real_smul]

def branch (i j : Fin 3) := relabel ![i,j] (![arm i j,arm j i] : Target 2 2)

theorem branch_ok {i j k : Fin 3} (s : proj i + proj j + proj k = (3/2:ℝ) • (1:Op)) :
    branch i j ∈ allSharp 2 3 := by
  have a := arm_sq s
  have b := arm_sq (i := j) (j := i) (k := k) (by rw [add_comm (proj j),s])
  have e : arm i j * arm j i = 0 := by
    have h := congrArg (arm i j * ·) (arm_sum i j)
    simpa [Matrix.mul_add,a] using h
  have f : arm j i * arm i j = 0 := by
    have h := congrArg (arm j i * ·) (arm_sum j i)
    simpa [Matrix.mul_add,b] using h
  apply relabel_mem
  refine ⟨fun _ => 1,by simp,?_,?_,?_,?_,?_⟩
  · intro l; fin_cases l <;> exact arm_herm _ _
  · intro l; fin_cases l
    · exact a
    · exact b
  · intro l t ne
    fin_cases l <;> fin_cases t <;> first | exact (ne rfl).elim | exact e | exact f
  · simpa [Fin.sum_univ_two] using arm_sum i j
  · intro l; fin_cases l <;> simp [arm_trace]

def best : Target 2 3 :=
  fun j => (1/3:ℝ) • (1:Op) + (r/6) • ((1:Op) - (2:ℝ) • proj j)

theorem best_mem : best ∈ simulable 2 3 := by
  let B : Fin 3 → Target 2 3 := ![branch 0 1,branch 1 2,branch 2 0]
  have e : proj 0 + proj 1 + proj 2 = (3/2:ℝ) • (1:Op) := by
    simpa [Fin.sum_univ_succ,add_assoc] using tight
  have ok (i : Fin 3) (_ : i ∈ univ) : B i ∈ simulable 2 3 := by
    apply subset_convexHull
    fin_cases i
    · exact branch_ok e
    · exact branch_ok (i:=1) (j:=2) (k:=0) (by rw [← e]; abel)
    · exact branch_ok (i:=2) (j:=0) (k:=1) (by rw [← e]; abel)
  have h := (convex_convexHull ℝ (allSharp 2 3)).sum_mem
    (w := fun _ => (1/3:ℝ)) (fun _ _ => by norm_num) (by norm_num) ok
  suffices best = ∑ i, (1/3:ℝ) • B i by rwa [this]
  funext j
  have h₂ : proj 2 = (3/2:ℝ) • (1:Op) - proj 0 - proj 1 := by rw [← e]; abel
  simp only [Finset.sum_apply,Pi.smul_apply]
  have h0 : (2:Fin 3) ≠ 0 := by decide
  have h1 : (2:Fin 3) ≠ 1 := by decide
  have h2 : (⟨2,by decide⟩:Fin 3) = 2 := rfl
  fin_cases j <;> norm_num [B,Fin.sum_univ_succ,branch,relabel,best,arm,h₂,h0,h1,h2,h0.symm,h1.symm] <;>
    module

end
end ProgMenu.Trine
