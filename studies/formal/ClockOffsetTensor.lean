import Formal.ClockOffsetStability

/-!
Lift commutation relations to independent registers.
Finite expansions allow an arbitrary linear map on the
first index to pass one acting on the second.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {D R : Type} [Fintype D] [Fintype R]

open Witness

variable (U F : Operator D) (V H : Operator R)
theorem entries (u : D → ℂ) (x : D) : U u x = ∑ i, U (Meter.ket i) x * u i := by
  conv_lhs => rw [← sum_kets u,expand_eq,map_sum,sum_apply]
  exact sum_congr rfl fun i _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem interchange (f : D → R → ℂ) (x : D) (y : R) :
    U (fun i => V (f i) y) x = V (fun j => U (fun i => f i j) x) y := by
  rw [entries,entries V]
  simp only [entries V (f _),entries U (fun i => f i _),mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

omit [Fintype D] in
theorem commute_apply (h : Commute U F) (u : D → ℂ) : U (F u) = F (U u) :=
  DFunLike.congr_fun h.eq u

theorem lift_commute (a : Commute U F) (b : Commute V H) :
    Commute (joined U V) (joined F H) := by
  apply LinearMap.ext
  intro w
  funext z
  simp only [Module.End.mul_apply,joined,LinearMap.coe_mk,AddHom.coe_mk]
  rw [show (fun i => F (fun j => w (j,z.2)) i + H (fun y => w (i,y)) z.2) =
    F (fun j => w (j,z.2)) + (fun i => H (fun y => w (i,y)) z.2) from rfl,map_add]
  rw [show (fun i => F (fun j => w (j,i)) z.1 + H (fun y => w (z.1,y)) i) =
    (fun i => F (fun j => w (j,i)) z.1) + H (fun y => w (z.1,y)) from rfl,map_add]
  rw [show (fun i => U (fun j => w (j,z.2)) i + V (fun y => w (i,y)) z.2) =
    U (fun j => w (j,z.2)) + (fun i => V (fun y => w (i,y)) z.2) from rfl,map_add]
  rw [show (fun i => U (fun j => w (j,i)) z.1 + V (fun y => w (z.1,y)) i) =
    (fun i => U (fun j => w (j,i)) z.1) + V (fun y => w (z.1,y)) from rfl,map_add]
  simp only [Pi.add_apply,commute_apply U F a,commute_apply V H b]
  rw [interchange U H (fun x y => w (x,y)),interchange F V (fun x y => w (x,y))]
  abel

end ClockNetwork.Offset
