import Formal.ClockBandClockInterpolate

/-!
Full diagonal uncertainty forces r+1 preparations for
this rank-r input. The result applies to any nonconstant
injective ladder on the matched labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}


theorem fails {F : Site d → ℝ} (a : Function.Injective (fun i => F (i,i)))
    (p : 0 < r) (h : r < d) : Fails F (band d r) univ := by
  intro k
  have g : Covers (band d r) (FlatClock.matched (Fin d)) := by
    intro w
    let u (t : ℝ) := ∑ j : Fin d, if t = F (j,j) then (r:ℂ) * w (j,j) else 0
    have z (i : Fin d) : u (F (i,i)) = (r:ℂ) * w (i,i) := by
      unfold u
      rw [sum_eq_single_of_mem i (mem_univ _),if_pos rfl]
      exact fun j _ b => if_neg (fun e => b (a e).symm)
    let m : Fin r := ⟨0,p⟩
    obtain ⟨v,b⟩ := k u (atom d m.val)
    refine ⟨v,?_⟩
    rintro ⟨i,j⟩ c
    have e : i = j := FlatClock.selected.mp c
    subst j
    have t : (r:ℂ) ≠ 0 := by exact_mod_cast p.ne'
    have q := b (i,i) (mem_univ _)
    dsimp only at q
    rw [z,eigen h.le m,Pi.smul_apply,smul_eq_mul,diagonal,show m.val = 0 by rfl,
      pow_zero,mul_one,mul_right_comm,mul_inv_cancel₀ t,one_mul] at q
    exact q
  have e := CircuitRead.full.mp g
  rw [FlatClock.labels,Fintype.card_fin] at e
  have b : (rows (band d r) (FlatClock.matched (Fin d))).rank ≤ (band d r).rank :=
    Matrix.rank_submatrix_le (fun j : FlatClock.matched (Fin d) => j.val)
      (Equiv.refl _) _
  exact h.not_ge (e ▸ b.trans (upper _ _))

theorem threshold {F : Site d → ℝ} (a : Function.Injective (fun i => F (i,i)))
    (p : 0 < r) (h : r < d) (n : ℕ) : Enough F (band d r) n ↔ r+1 ≤ n := by
  constructor
  · rintro ⟨S,u,g⟩
    exact Nat.succ_le_of_lt (lt_of_not_ge fun b => g (stable F h.le (u.trans b)))
  intro k
  obtain ⟨S,u,g⟩ := capped.mpr (fails a p h)
  exact ⟨S,u.trans ((Nat.add_le_add_right (upper _ _) 1).trans k),g⟩

theorem local_inj (d : ℕ) : Function.Injective (fun i => localClock d (i,i)) := by
  intro i j e
  change (i.val:ℝ) = j.val at e
  exact Fin.ext (by exact_mod_cast e)

theorem rank (p : 0 < r) (h : r < d) : (band d r).rank = r := by
  have g := (threshold (local_inj d) p h _).mp (capped.mpr (fails (local_inj d) p h))
  exact le_antisymm (upper _ _) (Nat.le_of_succ_le_succ g)

theorem cost (p : 0 < r) (h : r < d) (n : ℕ) :
    Achievable (total d) (localClock d) (band d r) n ↔ r+1 ≤ n :=
  (classification (source p h.le) (stationary _ _)).trans (threshold (local_inj d) p h n)

end ClockNetwork.BandClock
