import GowdyVolumeSubtractPin

/-! # Exact two-step matrix element of the regulated interaction

Only the first momentum square contributes at the probe. Its coefficient
is independent of the log area and both nonlinear weights.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open VolumeRotor VolumeGraph VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 310000
set_option maxRecDepth 3200

variable {N m : ℕ} [NeZero N] [NeZero m]

variable (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "v" => pin N m

private theorem M_off (j : ZMod N) (x : Space N m)
    (i : ZMod N) (h : ∀ c : Config N m, (c i).1 ≠ 0 → x c = 0)
    (c : Config N m) (hc : (c i).1 ≠ 0) : (A).M j x c = 0 := by
  have hk : ((kick j (0,1) : Config N m) i).1 = 0 := by
    rw [kick_apply]; split <;> rfl
  rw [M_apply,h _ (by rw [Pi.add_apply,Prod.fst_add,hk,add_zero]; exact hc),
    h _ (by rw [Pi.sub_apply,Prod.fst_sub,hk,sub_zero]; exact hc),sub_self,mul_zero]

private theorem second_off (hm : 5 ≤ m) (i j : ZMod N) :
    square ((A).down j * (A).M j) v (probe i) = 0 := by
  have hd := (down_sa (N := N) (m := m) δ η hbar j).star_eq
  have ht : ((probe i : Config N m) i).1 ≠ 0 := by
    rw [probe_at]
    intro h
    have h₁ : ((2:ℕ) : ZMod m) = 0 := by simpa using h
    have he := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) ((ZMod.natCast_eq_zero_iff _ _).mp h₁)
    omega
  rw [square,star_mul,hd,(M_sa δ η hbar j).star_eq,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  apply M_off δ η hbar j _ i _ _ ht
  intro c hc
  rw [ContinuousLinearMap.mul_apply,down_apply,down_apply,
    M_off δ η hbar j v i (fun _ he => pin_vanish he) c hc,mul_zero,mul_zero]

theorem pin_momentum_square (hm : 5 ≤ m) (i j : ZMod N) :
    square ((A).p j) v (probe i) = if j = i then -((factor N δ hbar:ℂ)^2) else 0 := by
  obtain ⟨ha,hb⟩ := pin_double hm i j
  rw [square,(p_sa δ η hbar j).star_eq,ContinuousLinearMap.mul_apply,
    p_apply,p_apply,p_apply,add_sub_cancel_right,sub_add_cancel,ha,hb,pin_probe hm i]
  split
  · ring_nf
    simp [Complex.I_sq]
  simp

theorem pin_cell (hm : 5 ≤ m) (b : ℝ) (i j : ZMod N) :
    cell A b j v (probe i) = if j = i then -((factor N δ hbar:ℂ)^2) else 0 := by
  rw [cell,staticPart,movingPart,weighted_edge,diff_q,square_diagonal,square_diagonal,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ← Complex.coe_smul,PiLp.add_apply,PiLp.smul_apply,PiLp.add_apply,PiLp.add_apply,
    smul_eq_mul,diagonal_apply,diagonal_apply,pin_probe hm i,
    second_off δ η hbar hm i j,pin_momentum_square δ η hbar hm i j]
  simp only [mul_zero,add_zero]

theorem pin_P (hm : 5 ≤ m) (i : ZMod N) : P A v (probe i) = 0 := by
  rw [VolumeRotor.P_apply]
  suffices hs : ∀ j : ZMod N, pin N m (probe i + kick j (1,0)) -
      pin N m (probe i - kick j (1,0)) = 0 by
    simp only [hs,Finset.sum_const_zero,mul_zero]
  intro j
  rw [(pin_single hm i j).1,(pin_single hm i j).2,sub_self]

/-- Magnitude of each two-step transition out of the pinned state. -/
def rate (N : ℕ) (δ hbar : ℝ) := (N:ℝ) * (hbar/(2*δ))^2

theorem pin_C (hm : 5 ≤ m) (b : ℝ) (i : ZMod N) :
    C A b v (probe i) = -(rate N δ hbar:ℂ) := by
  rw [C,ContinuousLinearMap.smul_apply,← Complex.coe_smul,PiLp.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sum_apply,VolumeRotor.sum_apply]
  simp only [pin_cell δ η hbar hm,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_neg]
  have he : 2*Real.pi*spacing N * factor N δ hbar ^ 2 = rate N δ hbar := by
    have hs := (spacing_pos N).ne'
    have hn : (N : ℝ)*spacing N = 2*Real.pi := by
      rw [spacing,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
    rw [rate,factor,← div_div hbar (2*δ) (spacing N),← hn]
    field_simp
  simp only [← he,Complex.ofReal_mul,Complex.ofReal_pow]

#print axioms pin_momentum_square
#print axioms pin_cell
#print axioms pin_P
#print axioms rate
#print axioms pin_C

end ADM.Gowdy.VolumeSubtract
