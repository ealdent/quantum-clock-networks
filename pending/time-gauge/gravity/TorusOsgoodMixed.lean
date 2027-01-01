import TorusOsgoodCharge

/-! # Transfer of expected derivative costs across occupied spectator sectors -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 750000
variable {κ ι : Type} {e : ι ↪ κ}
  {B C : Fock ι →L[ℂ] Fock ι} {U V : Fock κ →L[ℂ] Fock κ}

open TorusAtlas.Uncertainty (Expectation)

theorem Spectator.forms (h : Spectator e B U) (x : Fock κ) :
    HasSum (fun a : Tail e => expect B (slice a x)) (expect U x) :=
  Complex.reCLM.hasSum (h.sum x x)

theorem spectator_order {D : Fock ι →L[ℂ] Fock ι} {Z : Fock κ →L[ℂ] Fock κ}
    (hb : Spectator e B U) (hc : Spectator e C V) (hd : Spectator e D Z)
    (hB : ∀ x, 0 ≤ expect B x) (hC : ∀ x, 0 ≤ expect C x)
    (he : ∀ x, ‖⟪x,D x⟫_ℂ‖ ≤ 2 * (Real.sqrt (expect B x) * Real.sqrt (expect C x)))
    (x : Fock κ) :
    ‖⟪x,Z x⟫_ℂ‖ ≤ 2 * (Real.sqrt (expect U x) * Real.sqrt (expect V x)) := by
  have hs : HasSum (fun a : Tail e => (1/2:ℂ) * ⟪slice a x,D (slice a x)⟫_ℂ)
      ((1/2:ℂ)*⟪x,Z x⟫_ℂ) := (hd.sum x x).mul_left _
  have hq (y : Fock ι) : ‖(1/2:ℂ) * ⟪y,D y⟫_ℂ‖ ≤ Real.sqrt (expect B y) * Real.sqrt (expect C y) := by
    rw [norm_mul,norm_div,norm_one,Complex.norm_ofNat]
    linarith [he y]
  have r := sum_bound (hb.forms x) (hc.forms x) hs (fun _ => hB _) (fun _ => hC _) (fun _ => hq _)
  rw [norm_mul,norm_div,norm_one,Complex.norm_ofNat] at r
  linarith

variable [Fintype ι] [DecidableEq ι] [DecidableEq κ]

theorem tower_mixed {F G : Symbol2 ι} {S : Finset ι} {h : ℝ} {high : Bool}
    (hh : 0 < h) (ha : high = false → Cyl S G) (e : ι ↪ κ) (σ : Expectation (Fock κ)) :
    |σ.read (bracket h (F.extend e).op (G.extend e).op - ((poisson h F G).extend e).op)| ≤
      2 * (Real.sqrt (σ.read ((costProbe S high F h).extend e).op) *
        Real.sqrt (σ.read ((costProbe S high G h).extend e).op)) := by
  have hb := spectator_extend e (costProbe S high F h)
  have hc := spectator_extend e (costProbe S high G h)
  have pb := fun x => cost_probe_positive S high F x hh
  have pc := fun x => cost_probe_positive S high G x hh
  apply positive_bound σ _ _ _ (hb.positive pb) (hc.positive pc)
  intro x
  refine (Complex.abs_re_le_norm _).trans
    (spectator_order hb hc (spectator_error e F.toProbe G.toProbe (poisson h F G) h)
      pb pc ?_ x)
  intro y
  refine (packet_commutator (F:=F) hh ha y).trans (le_of_eq ?_)
  rw [cost_probe_mean,cost_probe_mean,Real.sqrt_div' _ hh.le,Real.sqrt_div' _ hh.le,
    div_mul_div_comm,Real.mul_self_sqrt hh.le]
  ring

#print axioms spectator_order
#print axioms tower_mixed
end ADM.Quantum.Osgood
