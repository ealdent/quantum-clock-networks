import SplitConformal
import SplitSqueezeGenerator

/-! # Four local data sets seeing the top curvature coefficient -/
noncomputable section
namespace ADM.Split.Squeeze.Eighth
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}
open scoped InnerProductSpace

def plateau (x y : Cell n) : ℝ := if y ∈ ball 3 x then 1 else 0

theorem walk_in (x : Cell n) (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ 3) :
    Within 3 x (walk x k) := by
  intro i
  exact ⟨if i = 0 then k else 0, by split <;> omega, by split <;> omega, rfl⟩

def data (x : Cell n) (a b : ℝ) : Raw n :=
  line (line (conformal (plateau x) 0) (pulse (jump x)) b) (pulse x) a

theorem data_positional (x : Cell n) (a b : ℝ) (i : Addr n Slot) (hi : data x a b i ≠ 0) :
    i.2.2 = false := by
  by_contra! h
  apply hi
  simp [data,line,conformal,pulse,h]

theorem data_inside (x : Cell n) (a b : ℝ) (i : Addr n Slot) (hi : data x a b i ≠ 0) :
    Within 3 x i.1 := by
  by_contra h
  have h₀ : i.1 ≠ x := fun e => h (e.symm ▸ Within.refl 3 x)
  have h₃ : i.1 ≠ jump x := fun e => h (e.symm ▸ (show Within 3 x (jump x) from
    walk_in x 3 (by decide) le_rfl))
  apply hi
  have hm : i.1 ∉ ball 3 x := mt mem_ball.mp h
  simp [data,line,conformal,plateau,pulse,h₀,h₃,hm]

theorem data_bound (x : Cell n) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (i : Addr n Slot) : |data x a b i| ≤ 3 := by
  have hp (y : Cell n) : |pulse y i| ≤ 1 := by
    unfold pulse pol
    split_ifs <;> norm_num
  have hq : |conformal (plateau x) 0 i| ≤ 1 := by
    simp only [conformal, Pi.zero_apply, plateau, delta]
    split_ifs <;> norm_num
  have hA := mul_le_mul ha (hp x) (abs_nonneg _) zero_le_one
  have hB := mul_le_mul hb (hp (jump x)) (abs_nonneg _) zero_le_one
  rw [←abs_mul,one_mul] at hA hB
  unfold data line
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add hq hB)) hA).trans_eq (by norm_num))

def capMass := ((7^3:ℕ):ℝ) * (Fintype.card (Slot × Bool) : ℝ) * 3

theorem capMass_pos : 0 < capMass := by unfold capMass; positivity

theorem data_mass (x : Cell n) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ∑ i, |data x a b i| ≤ capMass := by
  let s := ball 3 x ×ˢ (univ : Finset (Slot × Bool))
  have he : ∑ i, |data x a b i| = ∑ i ∈ s, |data x a b i| := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ h
    by_cases hi : data x a b i = 0
    · simp [hi]
    have hx : i.1 ∈ ball 3 x := mem_ball.mpr (data_inside x a b i hi)
    simp only [s,Finset.mem_product,hx,mem_univ,and_self,not_true_eq_false] at h
  rw [he]
  refine (sum_le_sum (s:=s) (fun i _ => data_bound x ha hb i)).trans ?_
  rw [sum_const,nsmul_eq_mul,capMass]
  unfold s
  rw [card_product,card_univ,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show ((ball 3 x).card:ℝ) ≤ ((7^3:ℕ):ℝ) by
      exact_mod_cast (show (ball 3 x).card ≤ 7^3 from card_ball 3 x)) (by positivity)) (by norm_num)

#print axioms walk_in
#print axioms data_positional
#print axioms data_inside
#print axioms data_bound
#print axioms capMass_pos
#print axioms data_mass

end ADM.Split.Squeeze.Eighth
