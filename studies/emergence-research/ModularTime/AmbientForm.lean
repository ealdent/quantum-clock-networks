import ModularTime.MinimumFour

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Ambient
variable {p B s : ℝ} {x q u d : I → ℝ}

def capital (x q : I → ℝ) (B : ℝ) := ∑ i, q i / (B-x i)

def cap (x d : I → ℝ) (p B : ℝ) :=
  ∀ u : I → ℝ, ∑ i, x i*(u i)^2 ≤ B*((∑ i, (u i)^2)-p*(∑ i, d i*u i)^2)

def demand (x d : I → ℝ) (B : ℝ) (i : I) := d i/(B-x i)
def pops (d : I → ℝ) (i : I) := d i ^ 2

omit [DecidableEq I] in
theorem rearrange :
    cap x d p B ↔ ∀ u : I → ℝ, p*B*(∑ i, d i*u i)^2 ≤ ∑ i, (B-x i)*(u i)^2 := by
  unfold cap
  apply forall_congr'
  intro v
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  constructor <;> intro h <;> linarith

omit [DecidableEq I] in
theorem needed (a : ∀ i, x i < B) (h : cap x d p B) :
    p*B*capital x (pops d) B ≤ 1 := by
  have u := rearrange.mp h (demand x d B)
  have e (i) : d i*demand x d B i = pops d i/(B-x i) := by
    rw [demand,pops,sq,mul_div_assoc]
  have g (i) : (B-x i)*(demand x d B i)^2 = pops d i/(B-x i) := by
    have v := sub_pos.mpr (a i)
    rw [demand,pops]
    field_simp
  simp only [e,g] at u
  let L := capital x (pops d) B
  have k : p*B*L^2 ≤ L := u
  have y : 0 ≤ L := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (sub_nonneg.mpr (a i).le)
  change p*B*L ≤ 1
  rcases y.eq_or_lt with z|z
  · rw [← z];norm_num
  apply le_of_mul_le_mul_right _ z
  linarith

omit [DecidableEq I] in
theorem enough (a : ∀ i, x i < B) (h : 0 ≤ p) (v : 0 ≤ B)
    (m : p*B*capital x (pops d) B ≤ 1) : cap x d p B := by
  apply rearrange.mpr
  intro y
  let r := fun i => √(B-x i)
  have t (i) : 0 < B-x i := sub_pos.mpr (a i)
  have e (i) : d i/r i * (r i*y i) = d i * y i :=
    by rw [← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr (t i)).ne']
  have w (i) : r i^2 = B-x i := sq_sqrt (t i).le
  have g := sum_mul_sq_le_sq_mul_sq univ (fun i => d i/r i) (fun i => r i*y i)
  simp only [e,div_pow,mul_pow,w] at g
  refine (mul_le_mul_of_nonneg_left g (mul_nonneg h v)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left
    (sum_nonneg fun i _ => mul_nonneg (t i).le (sq_nonneg _)) m

omit [DecidableEq I] in
theorem test (a : ∀ i, x i < B) (h : 0 ≤ p) (v : 0 ≤ B) :
    cap x d p B ↔ p*B*capital x (pops d) B ≤ 1 :=
  ⟨needed a,enough a h v⟩

end Ambient

end Bandwidth

end ModularTime.Krylov
end
