import ModularTime.GowInterference

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
/-- Strong derivatives in a common picture. The local Weyl groups
can vary with area. Only their action on the given vector is needed. -/
structure ModeState (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (h : ℝ) where
  hp : 0 < h
  A : ℝ → E
  B : ℝ → E
  dA : ∀ z : ℝ, 0 < z → HasDerivAt A ((1/h) • B z) z
  dB : ∀ z : ℝ, 0 < z → HasDerivAt B ((-q h z/h) • A z) z
  test : ∀ z : ℝ, 0 < z → Probe E
  state : ∀ z : ℝ, ∀ p : 0 < z, Input (test z p)
  a : ∀ z p, (state z p).A=A z
  b : ∀ z p, (state z p).B=B z

namespace ModeState
variable (s : ModeState E h) {z : ℝ}

def power (z : ℝ) := 2*‖s.A z‖^2
def kinetic (z : ℝ) := 2*‖s.B z‖^2
def corr (z : ℝ) := 2*(⟪s.A z,s.B z⟫_ℂ).re

theorem power_eq (p : 0 < z) : (s.state z p).xx=s.power z := by rw [Input.xx,s.a,power]
theorem kinetic_eq (p : 0 < z) : (s.state z p).pp=s.kinetic z := by rw [Input.pp,s.b,kinetic]
theorem corr_eq (p : 0 < z) : (s.state z p).xp=s.corr z := by rw [Input.xp,s.a,s.b,corr]

theorem dp (p : 0 < z) :
    HasDerivAt s.power (2*s.corr z/h) z := by
  letI := InnerProductSpace.rclikeToReal ℂ E
  convert (s.dA z p).norm_sq.const_mul 2 using 1
  rw [inner_smul_right,real_inner_eq_re_inner ℂ]
  change 2*s.corr z/h=2*(2*(1/h*(⟪s.A z,s.B z⟫_ℂ).re))
  unfold corr
  ring

theorem dq (p : 0 < z) :
    HasDerivAt s.kinetic (-2*q h z*s.corr z/h) z := by
  letI := InnerProductSpace.rclikeToReal ℂ E
  convert (s.dB z p).norm_sq.const_mul 2 using 1
  rw [inner_smul_right,real_inner_comm,real_inner_eq_re_inner ℂ]
  change -2*q h z*s.corr z/h=2*(2*(-q h z/h*(⟪s.A z,s.B z⟫_ℂ).re))
  unfold corr
  ring

theorem dr (p : 0 < z) :
    HasDerivAt s.corr ((s.kinetic z-q h z*s.power z)/h) z := by
  letI := InnerProductSpace.rclikeToReal ℂ E
  have e : s.corr = fun u => 2*⟪s.A u,s.B u⟫_ℝ := by
    funext u
    rw [real_inner_eq_re_inner ℂ]
    rfl
  rw [e]
  convert ((s.dA z p).inner ℝ (s.dB z p)).const_mul 2 using 1
  rw [inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  unfold power kinetic
  ring

def mode : Moments h where
  P := s.power
  Q := s.kinetic
  R := s.corr
  hp := s.hp
  pos z p := by rw [← s.power_eq p]; exact (s.state z p).xx_pos
  heis z p := by
    rw [← s.power_eq p,← s.kinetic_eq p,← s.corr_eq p]
    exact (s.state z p).uncertainty
  dp _ := s.dp
  dq _ := s.dq
  dr _ := s.dr

end ModeState
end ModularTime.Gowdy

