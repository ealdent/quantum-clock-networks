import Formal.ClockSelectorFloor

/-!
A cell outside the designated modes can save at most the
single excitation spacing. This is an operator form bound,
including coherences and all entanglement with the other cells.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

variable (C : Family Bool Y) (F : Operator Y) (δ : ℝ)
    (p : ∀ b, Eigen F (2+δ) (C.vec b))
include p

theorem supported (u : Y → ℂ) : Eigen F (2+δ) (accept C u) := by
  rw [Eigen,accept,LinearMap.add_apply,bit,bit,outer_apply,outer_apply,map_add,
    map_smul,map_smul,show F _ = _ from p false,show F _ = _ from p true,smul_add]
  rw [smul_comm (dot _ _),smul_comm (dot (C.vec true) _)]

theorem cell_mode (u : ArraySpace m Y → ℂ) (i : Fin m) :
    Eigen (onSite F i) (2+δ) (onSite (accept C) i u) := by
  funext x
  change F (fun z => accept C (fun a => u (Function.update (Function.update x i z) i a))
      ((Function.update x i z) i)) (x i) = _
  simp only [Function.update_self,Function.update_idem]
  exact congrFun (supported C F δ p (fun z => u (Function.update x i z))) (x i)

variable (s : SymmetricOp F) (k : Lower F 2)
include s k

theorem discount (u : ArraySpace m Y → ℂ) (i : Fin m) :
    (2+δ)*weight u - δ*(leakage C i).cost u ≤ (dot u (onSite F i u)).re := by
  let v := onSite (accept C) i u
  have a : dot v u = (weight v:ℂ) := by
    rw [← dot_self]
    exact ((onSite_sym _ (accept_sym C) i v u).trans
      (congrArg (fun y => dot y u) (twice C i u))).symm
  have b : dot u v = (weight v:ℂ) := by rw [← dual,a,Complex.conj_ofReal]
  have r := lower_site F 2 k i (u-v)
  have l := cell_mode C F δ p u i
  change Eigen (onSite F i) (2+δ) v at l
  rw [map_sub,dot_sub_r,dot_sub_l,dot_sub_l,
    dot_after (onSite_sym _ s i) (2+δ) v l u,show onSite F i v = _ from l,
    dot_scale_r,dot_scale_r,a,b,dot_self] at r
  simp only [← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re] at r
  change 2 * (leakage C i).cost u ≤ _ at r
  have h : weight v + (leakage C i).cost u = weight u := loss_one C i u
  rw [← h]
  linarith only [r]

theorem all_pairs (u : ArraySpace m Y → ℂ) :
    ((m:ℝ)*(2+δ))*weight u - δ*∑ i, (leakage C i).cost u ≤
      (dot u (copies F (Fin m) u)).re := by
  have h := sum_le_sum (s:=univ) fun i _ => discount C F δ p s k u i
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,← mul_assoc] at h
  rw [copies,LinearMap.sum_apply,dot_sum_r,Complex.re_sum]; exact h

end ClockNetwork.Selection
