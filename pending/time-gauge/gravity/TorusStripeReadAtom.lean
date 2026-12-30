import TorusStripeReadSmear

/-! # Polynomial cost of projecting the actual balanced stripe packet -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)
open AntiWick.Infinite
variable {α : Labels} {D : Detector} {P : Probe (Mode S)}
  {f : Labels → ℝ} {g : (Mode S → ℂ) → ℝ} {r : ℝ}

variable {ψ : Preparation}

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {B : ℝ → Detector} {L : ℝ} {τ η : ℝ → ℝ} {v : ↥AntiWick.Infinite.neutral}

namespace Atom
open AntiWick (coherent coherent_apply phi_squared)
open Packet (rounded charge defect defect_eq)

theorem paired (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (s H p : ℝ)
    (i : Site) :
    ‖center β ρ s H p (.inr (i,true))‖^2 = ‖center β ρ s H p (.inr (i,false))‖^2 := by
  apply sub_eq_zero.mp
  rw [center,Packet.Chart.sign_difference]
  simp [data,LatticeCharge.angular,LatticeAtlas.coefficient]

theorem rounded_zero (z : Mode S → ℂ)
    (hp : ∀ i : ↥S, ‖z (.inr (i,true))‖^2 = ‖z (.inr (i,false))‖^2) :
    TorusQuantum.momentum (Packet.raw z 1) = 0 := by
  funext j
  rw [← Packet.charge_cast,← show defect z 1 j = charge S j (Packet.raw z 1) from rfl,Pi.zero_apply,
    ← div_one ((defect z 1 j:ℤ):ℝ),← Nat.cast_one (R:=ℝ),defect_eq,
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [rounded,TorusQuantum.component,ScaleTT.component,hp]

theorem weight (z : Mode S → ℂ) (h : ℝ) (hh : 0 < h) (hu : h ≤ 1) :
    h ^ Fintype.card (Mode S) ≤
      (Packet.premium 1 * (4 * (‖z‖^2+1))) ^ Fintype.card (Mode S) *
        ‖coherent (Packet.center z h) (Packet.raw (Packet.center z h) 1)‖ ^ 2 := by
  let y := Packet.center z h
  have step (i : Mode S) : h ≤ Packet.premium 1 * (4 * (‖z‖^2+1)) *
      (Real.exp (-(‖y i‖^2)) * ((‖y i‖^2)^((Packet.raw y 1).count i) /
        (((Packet.raw y 1).count i).factorial:ℝ))) := by
    let m := ⌊‖y i‖^2⌋₊
    have hp := Packet.poisson 1 m (x:=‖y i‖^2)
      (by simpa only [Nat.cast_one,mul_one] using Nat.floor_le (sq_nonneg ‖y i‖))
      (by simpa only [Nat.cast_one,mul_one] using (Nat.lt_floor_add_one (‖y i‖^2)).le)
    rw [Nat.mul_one] at hp
    have hx : h * ((m:ℝ)+1) ≤ ‖z‖^2+1 := by
      have ht : (m:ℝ) ≤ h⁻¹ * ‖z i‖^2 := by
        have he := Nat.floor_le (sq_nonneg ‖y i‖)
        simpa only [m,y,Packet.center,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
          inv_pow,Real.sq_sqrt hh.le] using he
      rw [mul_add,mul_one]
      refine add_le_add ?_ hu
      exact (mul_le_mul_of_nonneg_left ht hh.le).trans
        (by rw [mul_inv_cancel_left₀ hh.ne']; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2)
    have he := mul_le_mul_of_nonneg_left hp hh.le
    rw [mul_one,← mul_assoc] at he
    rw [Packet.count_raw,rounded,Nat.cast_one,one_mul]
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [mul_left_comm h,mul_left_comm h]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by norm_num))
      (Packet.premium_pos _).le
  have he := Finset.prod_le_prod (s:=Finset.univ) (fun _ _ => hh.le) (fun i _ => step i)
  simp only [Finset.prod_const,Finset.prod_mul_distrib,← Real.exp_sum,Finset.card_univ,
    Finset.sum_neg_distrib] at he
  rw [coherent_apply,phi_squared]
  exact he

theorem cost (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (s H p : ℝ) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      h ^ Fintype.card (Mode stripeSites) ≤
        C * Packet.Fixed.success (center β ρ s H p) (center_summable _ _ _ _ _) h := by
  let z := center β ρ s H p ∘ embed stripeSites
  let C := (Packet.premium 1 * (4 * (‖z‖^2+1))) ^ Fintype.card (Mode stripeSites)
  have hC : 0 < C := by have := Packet.premium_pos 1; unfold C; positivity
  refine ⟨C,hC,fun h hh hu => ?_⟩
  have hz : TorusQuantum.momentum (Packet.raw (Packet.center z h) 1) = 0 := by
    apply rounded_zero
    intro i
    simp only [Packet.center,Pi.smul_apply,norm_smul,mul_pow]
    exact congrArg (_ * ·) (paired β ρ s H p i.val)
  have hpow : Packet.power (center β ρ s H p) = ∑ i, ‖z i‖^2 := by
    unfold Packet.power
    rw [tsum_eq_sum (s:=Finset.univ.map (embed stripeSites)),Finset.sum_map]
    · rfl
    rintro (g|⟨i,b⟩) hn
    · exact (hn (Finset.mem_map.mpr ⟨.inl g,Finset.mem_univ _,rfl⟩)).elim
    · have hi : i ∉ stripeSites := fun m =>
        hn (Finset.mem_map.mpr ⟨.inr (⟨i,m⟩,b),Finset.mem_univ _,rfl⟩)
      simp [center_support β ρ s H p hi]
  have he := Packet.Fixed.compare (z:=z) (center_summable β ρ s H p) (fun i => le_rfl) hh hz
  rw [hpow,sub_self,zero_div,Real.exp_zero,one_mul] at he
  exact (weight z h hh hu).trans (mul_le_mul_of_nonneg_left he hC.le)

end Atom

#print axioms Atom.paired
#print axioms Atom.cost

end ADM.Quantum.TorusAtlas.Stripe
