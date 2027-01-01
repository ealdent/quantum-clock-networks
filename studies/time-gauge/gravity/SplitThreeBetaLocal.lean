import SplitThreeBetaVacuum

/-! # Restriction of the classical symbol suffices for local vacuum tests -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

namespace BetaTest
variable {n : ℕ} {x : Cell n}
open scoped Classical


def Supported (x : Cell n) (u : Raw n) : Prop := ∀ a, a.1 ≠ x → u a = 0

private def mask (x : Cell n) (u : Raw n) : Raw n := fun a => if a.1 = x then u a else 0

private theorem mask_mono (u : Raw n) (l : List (Addr n Slot)) :
    mono (mask x u) l = if central x l then mono u l else 0 := by
  induction l with
  | nil => simp [central,mono]
  | cons a l ih =>
    rw [mono_cons,mono_cons,ih]
    by_cases ha : a.1 = x
    · have hc : central x (a::l) ↔ central x l := by simp [central,ha]
      simp [hc,mask,ha]
    · have hc : ¬central x (a::l) := fun h => ha (h a List.mem_cons_self)
      simp [hc,mask,ha]

private def clip (x : Cell n) (P : Chart n Slot) : Chart n Slot :=
  { P with c := fun i => if central x (P.w i) then P.c i else 0 }

private theorem clip_eval (x : Cell n) (P : Chart n Slot) (u : Raw n) :
    (clip x P).eval u = P.eval (mask x u) := by
  simp only [Block.eval,clip,mask_mono,ite_mul,mul_ite,zero_mul,mul_zero]

private theorem local_word (l : List (Addr n Slot)) (hl : central x l) (P : Chart n Slot)
    (hP : ∀ u, Supported x u → P.eval u = 0) :
    vacuum (Repeat.act ((Fock n).W l) (P.wick (Fock n))) = 0 := by
  have h : (clip x P).wick (Fock n) = 0 :=
    wick_zero _ (fun u => (clip_eval x P u).trans (hP _ (fun a ha => if_neg ha)))
  suffices vacuum (Repeat.act ((Fock n).W l) (P.wick (Fock n))) =
      vacuum (Repeat.act ((Fock n).W l) ((clip x P).wick (Fock n))) by
    rwa [h,map_zero,map_zero] at this
  simp only [Block.wick,clip,map_sum,map_smul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : central x (P.w i)
  · rw [if_pos hi]
  rw [if_neg hi,away_word _ _ hl hi,smul_zero,smul_zero]

theorem local_vacuum {Q P : Chart n Slot} (hQ : Q.On (central x))
    (hP : ∀ u, Supported x u → P.eval u = 0) :
    vacuum (Repeat.act (Q.wick (Fock n)) (P.wick (Fock n))) = 0 := by
  rw [act_flip,map_neg,neg_eq_zero]
  change vacuum (Repeat.act (P.wick (Fock n))
    (∑ i ∈ Q.terms, (Q.c i:ℂ) • (Fock n).W (Q.w i))) = 0
  rw [map_sum,map_sum]
  apply sum_eq_zero
  intro i hi
  by_cases hc : Q.c i = 0
  · rw [hc,Complex.ofReal_zero,zero_smul,map_zero,map_zero]
  rw [map_smul,map_smul,act_flip,map_neg,local_word _ (hQ i hi hc) P hP,neg_zero,smul_zero]

theorem flat_local (x : Cell n) : (flatBlock x).On (central x) := by
  have ha (i j : I) : (axisBlock x true i j).On (central x) := by
    unfold axisBlock
    apply Block.On.scale
    exact Block.On.plus (Block.on_atom _ (by simp [central])) (Block.on_atom _ (by simp [central]))
  unfold flatBlock
  refine Block.on_collect _ fun i _ => Block.on_collect _ fun j _ => ?_
  exact Block.On.plus ((ha i j).prod (ha i j) (fun _ _ a b => a.join b))
    (Block.On.scale _ ((ha i i).prod (ha j j) (fun _ _ a b => a.join b)))

#print axioms Supported
#print axioms local_vacuum
#print axioms flat_local
end BetaTest
end ADM.Split.Three
