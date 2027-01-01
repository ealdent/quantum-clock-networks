import TorusGravitonRadius
import TorusGravitonUniform
import TorusGravitonLevel

/-! # The nonlinear evolution transports each pair's initial vacuum probability -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

open AntiWick.Infinite (vacuum_unit)
variable {n l : ℕ} {h C D : ℝ} {ψ : ℝ → Hilbert}

def Budget (h : ℝ) (n : ℕ) : Prop :=
  exp (8 * (n:ℝ)^5) * h ^ ((1:ℝ)/16) ≤ (1/2:ℝ)^n

theorem Controlled.loss (hc : c ≠ 0) (hC : 0 ≤ C) (hh : 0 < h)
    (hf : Controlled s c a C h ψ) (hn : Budget h n)
    (hu : ∀ t : ℝ, ‖ψ t‖ = 1)
    (hi : siteFreq i ≤ 4 * (n:ℝ)^5) (hv : ∀ t, |t| ≤ a → ‖v (gain s c i) t‖ ≤ r)
    (hr : r < 1) (ht : |t| ≤ a) :
    ‖overlap (n+1) (v (gain s c i) t) (unitEntry i (ψ t).val) - 1‖ ≤
      lossBound a C (velocityBound s c a) r n / 4 +
        ‖unitEntry i (ψ 0).val 0 0 - 1‖ := by

  let V := fun (j l : ℕ) (r : ℝ) => unitEntry i (ψ r).val j l
  let δ := C * ((n:ℝ)+1)^2 * (1/2:ℝ)^n
  have hd (j l : ℕ) (hj : j < n+1) (hl : l < n+1) (b : ℝ) (hb : |b| ≤ a) :
      ∃ z : ℂ, HasDerivAt (V j l) z b ∧
        ‖z - rhs (gain s c i) b (fun p q => V p q b) j l‖ ≤ δ := by
    obtain ⟨z,hz,hb'⟩ := hf i (n+1) j l hj hl b hb
    refine ⟨z,hz,hb'.trans ?_⟩
    rw [Nat.cast_add,Nat.cast_one,mul_right_comm C, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hn) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [hi])) (Real.rpow_nonneg hh.le _)
  have ho := overlap_transport (R:=V) (v_squeeze (gain_ne hc s i))
    (Nat.succ_le_succ (Nat.zero_le n)) hr hv (fun _ ha => B_upper s c hi ha)
    (fun l m b _ => unitEntry_bound i (x:=(ψ b).val) (hu b).le l m) hd ht
  rw [Nat.cast_succ,Nat.succ_sub_one] at ho
  refine (norm_sub_le_norm_sub_add_norm_sub _ (unitEntry i (ψ 0).val 0 0) _).trans
    (add_le_add (ho.trans_eq ?_) le_rfl)
  unfold lossBound δ
  ring

theorem Controlled.residual (hc : c ≠ 0) (hC : 0 ≤ C) (hh : 0 < h)
    (hf : Controlled s c a C h ψ) (hn : Budget h n)
    (hu : ∀ t : ℝ, ‖ψ t‖ = 1)
    (hi : siteFreq i ≤ 4 * (n:ℝ)^5) (hv : ∀ t, |t| ≤ a → ‖v (gain s c i) t‖ ≤ r)
    (hr : r < 1) (ht : |t| ≤ a) :
    ‖down i n (ψ t) - v (gain s c i) t • ψ t‖^2 ≤
      lossBound a C (velocityBound s c a) r n +
        4 * ‖unitEntry i (ψ 0).val 0 0 - 1‖ := by
  refine (fidelity_residual_sq i n (hu t) ((hv t ht).trans hr.le)).trans ?_
  exact (mul_le_mul_of_nonneg_left (hf.loss hc hC hh hn hu hi hv hr ht)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

#print axioms Controlled.loss
#print axioms Controlled.residual

end ADM.Quantum.Osgood.Pair
