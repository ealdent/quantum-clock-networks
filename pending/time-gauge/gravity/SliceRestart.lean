import SliceRestartBounds
import SliceNeutralPoint

/-! # Unequal-time obstruction from one specified spatial metric component -/
noncomputable section
namespace ADM.Slice.Restart
open Quantum Filter Set
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (turn Invariant)
open AntiWick.Infinite (neutral AllMode End embed vacuum vacuum_unit)
open AntiWick.Infinite.Packet (Labels Localized vacuum_localized)
open LatticeCharge (Site)
open TorusQuantum (Mode)
open Motion (Launch WaveBounds label)
open Motion.Readout (meter speed speed_pos)
open Osgood (Detector Probe BddTwo expect expect_centered expect_le atPlanck atPlanck_pos
  atPlanck_width atPlanck_limit unitFrame classicalRate fullBracket classicalRate_bound
  fullBracket_joint physical_bracket shearDetector_lifts shearProbe_smooth shearX)
open Sharp.Free (path)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000
variable {s c a T p ε η δ h r t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {j : Fin 5} {γ : ℝ → TorusAtlas.State} {α : Labels} {ψ : ℝ → ↥neutral}
open TorusSpace (Point)
open NeutralPoint (gain gain_pos gain_bound maxGain evolved evolved_entry_eq)
open Kick (future)

section Scaling
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (A B : E →L[ℂ] E) {d b : ℝ}

private theorem scale_bracket (hd : 0 < d) (hb : 0 < b) :
    ‖((d:ℂ) • A) * ((b:ℂ) • B) - ((b:ℂ) • B) * ((d:ℂ) • A)‖ =
      d*b*‖A*B-B*A‖ := by
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,
    mul_comm (b:ℂ),← smul_sub,norm_smul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hd,abs_of_pos hb]

private theorem scale_error (hd : 0 < d) :
    ‖(d:ℂ) • A - (d:ℂ) • B‖ = d * ‖A-B‖ := by
  rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]

private theorem scale_commute (h : Commute A B) (d b : ℝ) :
    Commute ((d:ℂ) • A) ((b:ℂ) • B) := by
  change _ * _ = _ * _
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,
    mul_comm (b:ℂ),h.eq]

end Scaling

/-- A fixed off-diagonal entry at any two points, with any sufficiently close pair
    of times. Neither time has to be the reference time. -/
theorem entry_floor (q : Launch u a 2 p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < 2 * speed u a 2 p) :
    Near (fun h r t => ∀ x y : Point,
      let A := evolved β ρ w h r x 0 1
      let B := evolved β ρ w h t y 0 1
      L * |t-r| * h ≤ (a * |p| * maxGain s a ^ 2) * ‖A*B-B*A‖) := by
  refine (pairs q w hb β ρ hL).mono fun h r t he x y => ?_
  have hw := w.pos
  dsimp only at he ⊢
  rw [← evolved_entry_eq β ρ w h r x,← evolved_entry_eq β ρ w h t y,
    scale_bracket _ _ (gain_pos _ _ hw) (gain_pos _ _ hw),← mul_assoc] at he
  have hs : gain s a r * gain s a t ≤ maxGain s a ^ 2 := by
    rw [sq]
    exact mul_le_mul (gain_bound _ _ hw) (gain_bound _ _ hw) (gain_pos _ _ hw).le
      ((gain_pos s r hw).le.trans (gain_bound _ _ hw))
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (mul_nonneg hw.le (abs_nonneg _))) (norm_nonneg (E:=End) _))

/-- A macroscopic gap if the first operator is kept exact. -/
theorem entry_commuting (q : Launch u a 2 p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < 2 * speed u a 2 p) :
    Near (fun h r t => ∀ x y : Point, ∀ B : End,
      Commute (evolved β ρ w h r x 0 1) B →
        L * |t-r| ≤ (2 * maxGain s a) * ‖B - evolved β ρ w h t y 0 1‖) := by
  refine (commuting q w hb β ρ hL).mono fun h r t he x y B hc => ?_
  have hC := scale_commute _ _ hc (gain s a r) (gain s a t)
  rw [evolved_entry_eq] at hC
  specialize he _ hC
  rw [← evolved_entry_eq β ρ w h t y,scale_error _ _ (gain_pos _ _ w.pos),← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gain_bound _ _ w.pos) (by norm_num)) (norm_nonneg (E:=End) _))

/-- No supplied trajectory is needed. A nonstationary vacuum launch exists, and
    furnishes one positive lower coefficient for the whole two-time square. -/
theorem entry_uniform (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ C : ℝ, 0 < C ∧ Near (fun h r t => ∀ x y : Point,
      let A := evolved β ρ w h r x 0 1
      let B := evolved β ρ w h t y 0 1
      C * h * |t-r| ≤ ‖A*B-B*A‖) := by
  obtain ⟨p,T,ε,γ,_,q⟩ := Motion.launch w 2 zero_lt_one
  have hp := speed_pos w.pos q.clock
  have hg : 0 < maxGain s a := (gain_pos s 0 w.pos).trans_le (gain_bound _ _ w.pos)
  have hd := mul_pos (mul_pos w.pos (abs_pos.mpr q.nonzero)) (sq_pos_of_pos hg)
  have hL : speed u a 2 p < 2 * speed u a 2 p := by linarith only [hp]
  refine ⟨_,div_pos hp hd,(entry_floor q w hb β ρ hL).mono fun h r t he x y => ?_⟩
  dsimp only at he ⊢
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀' hd,mul_right_comm]
  exact he x y

theorem entry_conflict (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ D → |t| ≤ D → r ≠ t →
      ∀ x y : Point, ¬ Commute (evolved β ρ w h r x 0 1) (evolved β ρ w h t y 0 1) := by
  obtain ⟨C,hC,D,hD,he⟩ := entry_uniform w hb β ρ
  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with h hh hB r t hr ht hne x y hxy
  have h₁ := hB r t hr ht x y
  dsimp only at h₁
  rw [hxy.eq,sub_self,@norm_zero End _] at h₁
  exact (mul_pos (mul_pos hC (show 0 < h from hh))
    (abs_pos.mpr (sub_ne_zero.mpr hne.symm))).not_ge h₁

#print axioms entry_floor
#print axioms entry_commuting
#print axioms entry_uniform
#print axioms entry_conflict
end ADM.Slice.Restart
