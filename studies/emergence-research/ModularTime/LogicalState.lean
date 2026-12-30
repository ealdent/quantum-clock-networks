import ModularTime.DirectPrice

/-! Real exchange states. v is twice the modulus of the off-diagonal
entry, w is the gap of the two middle eigenvalues. A separable state
necessarily obeys the extra determinant constraint ppt. -/
namespace ModularTime.Coordination
open Real
noncomputable section

structure State (v : ℝ) where
  r : ℝ
  a : ℝ
  b : ℝ
  s : ℝ
  w : ℝ
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  unit : r+a+b+s = 1
  gap0 : 0 ≤ w
  square : w^2 = (a-b)^2+v^2
  semidefinite : w ≤ a+b

namespace State
variable {v : ℝ} (ρ : State v)

def ppt : Prop := v^2 ≤ 4*ρ.r*ρ.s
def R := (ρ.r+ρ.a)*(ρ.r+ρ.b)
def A := (ρ.r+ρ.a)*(ρ.a+ρ.s)
def B := (ρ.b+ρ.s)*(ρ.r+ρ.b)
def S := (ρ.b+ρ.s)*(ρ.a+ρ.s)

def info := information ρ.r ρ.a ρ.b ρ.s ρ.w ρ.R ρ.A ρ.B ρ.S

theorem total : ρ.R+ρ.A+ρ.B+ρ.S = 1 := by
  unfold R A B S
  linear_combination (ρ.r+ρ.a+ρ.b+ρ.s+1)*ρ.unit

theorem product : ρ.A*ρ.B = ρ.R*ρ.S := by unfold R A B S; ring

theorem gap : v ≤ ρ.w := by
  apply le_of_sq_le_sq _ ρ.gap0
  nlinarith [ρ.square, sq_nonneg (ρ.a-ρ.b)]

theorem diagonal (hv : 0 < v) : 0 < ρ.R ∧ 0 < ρ.S ∧ 0 < ρ.A ∧ 0 < ρ.B := by
  have h : (ρ.a-ρ.b)^2 < (ρ.a+ρ.b)^2 := by
    nlinarith [ρ.square, ρ.gap0, ρ.semidefinite, sq_pos_of_pos hv]
  have g := ρ.gap0.trans ρ.semidefinite
  have x : 0 < ρ.a := by
    by_contra! z
    have b : 0 ≤ ρ.b := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg z b]
  have y : 0 < ρ.b := by
    by_contra! z
    nlinarith [mul_nonpos_of_nonneg_of_nonpos x.le z]
  have hr := ρ.r0
  have hs := ρ.s0
  unfold R S A B
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem price (hv : 0 < v) (h : v < 1) : 2*binary v ≤ ρ.info := by
  obtain ⟨p,q,u,b⟩ := ρ.diagonal hv
  exact unrestricted ρ.r0 ρ.s0 ρ.unit ρ.gap0 ρ.square ρ.semidefinite p q u b
    ρ.product ρ.total hv h

theorem outside (hp : ρ.ppt) : v ≤ ρ.r+ρ.s := by
  unfold ppt at hp
  apply le_of_sq_le_sq _ (add_nonneg ρ.r0 ρ.s0)
  nlinarith [sq_nonneg (ρ.r-ρ.s)]

theorem ceiling (hp : ρ.ppt) : v ≤ 1/2 := by
  linarith [ρ.outside hp, ρ.gap, ρ.semidefinite, ρ.unit]

theorem boundary (hp : ρ.ppt) (h : v = 1/2) :
    ρ.r = 1/4 ∧ ρ.a = 1/4 ∧ ρ.b = 1/4 ∧ ρ.s = 1/4 ∧ ρ.w = 1/2 := by
  have x := ρ.outside hp
  have y := ρ.gap
  have z := ρ.semidefinite
  have u := ρ.unit
  have p : ρ.r+ρ.s = 1/2 := by linarith
  have q : ρ.a+ρ.b = 1/2 := by linarith
  have t : ρ.w = 1/2 := by linarith
  have eq : ρ.r = ρ.s := by
    unfold ppt at hp
    nlinarith [congrArg (fun r : ℝ => r^2) p, h, congrArg (fun r : ℝ => r^2) h]
  have rs : ρ.a = ρ.b := by
    have b := ρ.square
    rw [t, congrArg (fun s : ℝ => s^2) h] at b
    nlinarith
  exact ⟨by linarith,by linarith,by linarith,by linarith,t⟩

end State
end
end ModularTime.Coordination
