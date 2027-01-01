import SliceKickPhase
import SliceKickObstruction

/-! # A physical unequal-time test using a single launch pulse on the vacuum -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End neutral vacuum)
open Motion.Readout (meter detector hermitian contraction)
variable {a h r p : ℝ} {j : Fin 5} {ρ : TorusQuantum.Width}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (Launch WaveBounds)
open Motion.Readout (pointer speed speed_pos)
open AntiWick.Infinite (vacuum_unit)
open AntiWick.Infinite.Packet (vacuum_localized)
open Sharp.Free (path U_eq_packet)
open Osgood (expect UniformZero)
variable {s c T ε δ t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}


def contrast (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) :=
  expect B (pulse a ρ j h p vacuum) - expect B vacuum

theorem contrast_identity (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) :
    let V := pulse a ρ j h p
    contrast a ρ j h p B = (⟪V vacuum,(B*V-V*B) vacuum⟫_ℂ).re := by
  dsimp only
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_sub_right,pulse_inner,Complex.sub_re]
  rfl

theorem contrast_bound (ha : 0 < a) (ρ : TorusQuantum.Width) (j : Fin 5)
    (hh : 0 < h) (p : ℝ) (B : End) :
    let Y := meter a ρ j h
    |contrast a ρ j h p B| ≤ a*|p|/h * ‖Y*B-B*Y‖ := by
  rw [contrast_identity]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [pulse_norm,vacuum_unit,one_mul]
  exact (pulse_bound ha ρ j hh p B vacuum).trans_eq (by rw [vacuum_unit,mul_one])

/-- The late-time difference in two expectations is the signed geometric
reading. One of the two inputs is simply the vacuum for all h. -/
theorem contrast_limit (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      contrast a ρ j h p (future β ρ w j h t) - pointer u a γ j t) := by
  intro η hη
  filter_upwards [vacuum_commutator q w hb β ρ η hη] with h he t ht
  let v := pulse a ρ j h p vacuum
  let V := pulse a ρ j h p
  let B := future β ρ w j h t
  let d := pointer u a γ j t
  have hv : ‖v‖ = 1 := (pulse_norm _ _ _ _ _ _).trans vacuum_unit
  have hi : contrast a ρ j h p B - d = (⟪v,(B*V-V*B) vacuum - (d:ℂ) • v⟫_ℂ).re := by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv,contrast_identity]
    rw [RCLike.ofReal_one,one_pow,mul_one,Complex.sub_re,Complex.ofReal_re]
  change |contrast a ρ j h p B - d| < η
  rw [hi]
  refine (Complex.abs_re_le_norm _).trans_lt ((norm_inner_le_norm _ _).trans_lt ?_)
  rw [hv,one_mul]
  exact lt_of_abs_lt (he t ht)

/-- No bound on the approximating operator. Even h-dependent replacements that
merely preserve these two expectations have to pay in their commutator. -/
theorem vacuum_obstruction (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t, |t| ≤ T → ∀ B : End,
      let R := future β ρ w j h t
      let Y := meter a ρ j h
      let v := pulse a ρ j h p vacuum
      |pointer u a γ j t| - δ ≤
        |expect B v - expect R v| + |expect B vacuum - expect R vacuum| +
        a*|p|/h * ‖Y*B-B*Y‖ := by
  filter_upwards [self_mem_nhdsWithin,contrast_limit q w hb β ρ δ hδ] with h hh he t ht B
  let R := future β ρ w j h t
  let v := pulse a ρ j h p vacuum
  have hR : |pointer u a γ j t| - δ ≤ |contrast a ρ j h p R| := by
    have hh := abs_sub_abs_le_abs_sub (pointer u a γ j t) (contrast a ρ j h p R)
    rw [abs_sub_comm] at hh
    exact sub_le_comm.mp (hh.trans (he t ht).le)
  have hd : |contrast a ρ j h p R| - |contrast a ρ j h p B| ≤
      |expect B v - expect R v| + |expect B vacuum - expect R vacuum| := by
    refine (abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_sub_comm,contrast,contrast,sub_sub_sub_comm]
    exact abs_sub _ _
  exact hR.trans ((sub_le_iff_le_add.mp hd).trans
    (add_le_add_left (contrast_bound w.pos ρ j hh p B) _))

/-- No norm restriction on B. The tested inputs are independent of t. -/
theorem vacuum_floor (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t, |t| ≤ T → ∀ B : End,
      Commute (meter a ρ j h) B →
        |pointer u a γ j t| - δ ≤ 2 * ‖B - future β ρ w j h t‖ := by
  filter_upwards [vacuum_obstruction q w hb β ρ hδ] with h he t ht B hB
  have hx := he t ht B
  dsimp only at hx
  rw [hB.eq,sub_self,@norm_zero End _,mul_zero,add_zero] at hx
  rw [two_mul]
  exact hx.trans (add_le_add
    (Osgood.expect_le ((pulse_norm _ _ _ _ _ _).trans vacuum_unit).le le_rfl)
    (Osgood.expect_le vacuum_unit.le le_rfl))

/-- Nonvacuity. Every sufficiently narrow chart and every marked shear
admits arbitrarily small nonzero launches with the same test at all times. -/
theorem realized (u : Atlas s c) (j : Fin 5) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ w : Window u a, ∀ d : ℝ, 0 < d →
      ∃ (p T ε : ℝ) (γ : ℝ → TorusAtlas.State), |p| < d ∧ Launch u a j p T ε γ ∧
        0 < speed u a j p ∧ ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (τ : ℝ), 0 < τ →
          ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t, τ ≤ |t| → |t| ≤ T →
            let Y := meter a ρ j h
            let B := future β ρ w j h t
            speed u a j p * |t| / (2*a*|p|) * h ≤ ‖Y*B-B*Y‖ ∧
            ∀ C : End, Commute Y C → speed u a j p * |t| / 4 ≤ ‖C-B‖ := by
  filter_upwards [Motion.small_windows u] with a ha
  obtain ⟨w,hb⟩ := ha
  refine ⟨w,fun d hd => ?_⟩
  obtain ⟨p,T,ε,γ,hp,q⟩ := Motion.launch w j hd
  have hs := speed_pos w.pos q.clock
  refine ⟨p,T,ε,γ,hp,q,hs,fun β ρ τ hτ => ?_⟩
  filter_upwards [fixed_lower q w hb β ρ hτ,vacuum_floor q w hb β ρ
    (half_pos (mul_pos hs hτ))] with h he hv t hl ht
  refine ⟨he t hl ht,fun C hC => ?_⟩
  have hx := hv t ht C hC
  linarith only [hx,pointer_lower q w.pos ht,mul_le_mul_of_nonneg_left hl hs.le]

#print axioms contrast_limit
#print axioms vacuum_obstruction
#print axioms vacuum_floor
#print axioms realized
end ADM.Slice.Kick
