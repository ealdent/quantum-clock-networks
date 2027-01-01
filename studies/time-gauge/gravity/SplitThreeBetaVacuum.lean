import SplitThreeCurv
import SplitThreeTurn

/-! # A vacuum matrix element with a local Wick word probes only that site -/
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


private theorem keep_defect (d : Addr n Slot → ℂ) (hd : ∀ a, a.1 ≠ x → d a = 0)
    (f : List (Addr n Slot) → ℂ) (hf : ∀ l, ¬ central x l → f l = 0)
    (m : List (Addr n Slot)) (hm : ¬ central x m) : SplitWick.contract d f m = 0 := by
  rw [SplitWick.contract,←slots_zero m]
  apply slots_congr
  intro a r hr
  by_cases ha : a.1 = x
  · have hh : ¬ central x r := by
      intro he
      obtain ⟨p,s,rfl,rfl⟩ := cut_iff.mp hr
      apply hm
      intro b hb
      rw [List.mem_append,List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact he b (List.mem_append_left _ hb)
      · exact ha
      · exact he b (List.mem_append_right _ hb)
    rw [hf _ hh,smul_zero]
  rw [hd a ha,zero_smul]

private theorem vacuum_contract (d : Addr n Slot → ℂ) (f : List (Addr n Slot) → End)
    (m : List (Addr n Slot)) :
    vacuum (SplitWick.contract d f m) = SplitWick.contract d (fun r => vacuum (f r)) m := by
  simp only [SplitWick.contract,slots_index,map_sum,map_smul]

private theorem away_expand (D : Addr n Slot → Addr n Slot → ℂ)
    (hD : ∀ a b, a.1 ≠ b.1 → D a b = 0)
    (l p m : List (Addr n Slot)) (hl : central x l) (hm : ¬ central x m) :
    vacuum ((Fock n).expand D l p m) = 0 := by
  induction l generalizing p m with
  | nil =>
    have he : p ++ m ≠ [] := by
      intro hz
      obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp hz
      exact hm (by simp [central])
    rw [Family.expand]
    cases h : p ++ m with
    | nil => exact (he h).elim
    | cons a l => rw [vact,Fock,W.system,Wave.Frame.vacuum]
  | cons a l ih =>
    have ht : central x l := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    rw [Family.expand,map_add,ih _ _ ht hm,zero_add,vacuum_contract]
    exact keep_defect _ (fun b hb => hD a b (by rw [hl a List.mem_cons_self]; exact Ne.symm hb))
      _ (fun r hr => ih p r ht hr) m hm

theorem away_word (l m : List (Addr n Slot)) (hl : central x l) (hm : ¬ central x m) :
    vacuum (Repeat.act ((Fock n).W l) ((Fock n).W m)) = 0 := by
  have hc (a b : Addr n Slot) (h : a.1 ≠ b.1) : (Fock n).C a b = 0 := by
    rw [Fock,W.system,Wave.Frame.family_C]
    exact Grid.C_other _ h
  rw [act_def,Family.commutator,map_smul,map_sub,away_expand _ hc _ _ _ hl hm,
    away_expand (flip (Fock n).C) (fun a b h => hc b a h.symm) _ _ _ hl hm,sub_zero,smul_zero]

#print axioms away_word
end BetaTest
end ADM.Split.Three
