import GowdyCrossGlobal
import GowdyCrossADM

/-! # Invert both areal momenta on a single slice -/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Cauchy Real Set
open ArealCanonical (Q P)
open ArealForm (u)
open ArealReduction (piAt original)
variable {L R ε m : ℝ} {φ ψ γ φ' ψ' γ' : Field} {d j : Data}

/-- Invert the second canonical momentum to obtain T ψ_T. -/
def secondOriginal (ε L R : ℝ) (d j : Data) : Data where
  g := j.g
  p x := ((R/L)^2 * j.p x / (ε*L)) / exp (2 * (original ε L R d).g x)
  g2 := j.g2
  p1 := ((contDiff_const.mul j.p1).div_const _).div
    (contDiff_const.mul ((original ε L R d).g2.of_le (by norm_num))).exp
    (fun _ => (exp_pos _).ne')

theorem second_circle (ε L R : ℝ) (hd : d.Circle) (hj : j.Circle) :
    (secondOriginal ε L R d j).Circle := by
  have he := ArealReduction.original_circle ε L R hd
  exact ⟨hj.1,fun x => by simp only [secondOriginal,hj.2 x,he.1 x]⟩

theorem slice_trace (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) :
    Slice ε L R φ ψ d j ↔
      Char.Trace (R/L) (original ε L R d) (secondOriginal ε L R d j) φ ψ := by
  have hn : ε ≠ 0 := fun e => by simp [e] at hε
  have hp := sqrt_pos.mpr hR
  have ht := div_pos hR hL
  let e := original ε L R d
  have h1 (x : ℝ) : d.g x = Q R (e.g x) :=
    (congrArg (fun y : Data => y.g x) (ArealReduction.invert hε hL hR d).2).symm
  have h2 (x : ℝ) : d.p x = P ε L R (e.g x) (e.p x) :=
    (congrArg (fun y : Data => y.p x) (ArealReduction.invert hε hL hR d).2).symm
  have h3 (x : ℝ) (hx : φ (R/L,x) = e.g x) :
      j.p x = M ε L φ ψ (R/L,x) ↔
      R/L * dt ψ (R/L,x) = (secondOriginal ε L R d j).p x := by
    simp only [M,v,secondOriginal,hx,e]
    field_simp
    constructor <;> intro h <;> linear_combination -h
  constructor
  · intro h x
    have hv := (h.q x).symm.trans (h1 x)
    have hx := mul_left_cancel₀ hp.ne' (show √R * φ (R/L,x) = √R * e.g x from hv)
    have hu := (h.p x).symm.trans (h2 x)
    rw [hx] at hu
    unfold P at hu
    have he := mul_left_cancel₀ (show ε * L / √R ≠ 0 by positivity) hu
    exact ⟨hx,add_right_cancel he,(h.y x).symm,(h3 x hx).mp (h.m x)⟩
  · intro h
    refine ⟨fun x => ?_,fun x => ?_,fun x => (h x).2.2.1.symm,
      fun x => (h3 x (h x).1).mpr (h x).2.2.2⟩
    · rw [(h x).1]
      exact h1 x
    · simp only [u,(h x).1,(h x).2.1]
      exact h2 x

#print axioms second_circle
#print axioms slice_trace

end ADM.Gowdy.Cross.Canonical
