import ClockFlow.SectorEnergy

/-! One untouched spectator distinguishes two restrictions of total
energy on the laboratory and its apparatus. No stationarity or rank
condition on the apparatus is needed. -/
noncomputable section
namespace ClockFlow.Cells
open Matrix Finset
variable {A : Type*} [Fintype A] [DecidableEq A]

def mark (s : A → Bool) : Local A := diagonal fun a => if s a then 1 else 0

def defect (U H : Local A) := U*H-H*U

theorem two_sectors (U H : Local A) (s : A → Bool) :
    defect U (H+mark s) - defect U H = defect U (mark s) := by
  simp only [defect,mul_add,add_mul]
  abel

theorem remote_exact (U H : Local A) (s : A → Bool)
    (h : U*H=H*U) (g : U*(H+mark s)=(H+mark s)*U) (j i : A) (u : s j ≠ s i) :
    U j i = 0 := by
  have e := two_sectors U H s
  unfold defect at e
  rw [g,h,sub_self,sub_self,sub_self] at e
  have w := congrArg (fun M : Local A => M j i) e
  simp only [mark,sub_apply,mul_diagonal,diagonal_mul,zero_apply] at w
  cases a : s j <;> cases b : s i <;> simp_all

def sizeSq (v : A → ℂ) := ∑ i, ‖v i‖^2

def leaves (s : A → Bool) (v : A → ℂ) :=
  ∑ i, if s i then 0 else ‖v i‖^2

theorem crossing (U : Local A) (s : A → Bool) (v : A → ℂ) (h : mark s *ᵥ v = v) :
    leaves s (U *ᵥ v) = sizeSq (defect U (mark s) *ᵥ v) := by
  rw [defect,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,h]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply,mark,mulVec_diagonal]
  cases w : s i <;> simp

theorem remote_approx (U H : Local A) (s : A → Bool) (v : A → ℂ)
    (h : mark s *ᵥ v = v) :
    leaves s (U *ᵥ v) ≤
      2*(sizeSq (defect U H *ᵥ v) + sizeSq (defect U (H+mark s) *ᵥ v)) := by
  rw [crossing U s v h,← two_sectors U H,sub_mulVec]
  unfold sizeSq
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply]
  generalize (defect U (H+mark s) *ᵥ v) i = a
  generalize (defect U H *ᵥ v) i = b
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2,
    sq_nonneg (‖a‖-‖b‖)]

theorem no_write (U H : Local A) (s : A → Bool) (v : A → ℂ)
    (h : mark s *ᵥ v = v) (g : U*H=H*U) (q : U*(H+mark s)=(H+mark s)*U) :
    leaves s (U *ᵥ v) = 0 := by
  rw [crossing U s v h,← two_sectors U H]
  simp [defect,g,q,sizeSq]

end ClockFlow.Cells
