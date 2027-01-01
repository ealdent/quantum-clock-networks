import ScalarWardDuo

/-!
# Arbitrarily many earlier insertions

Induct on the active labels around the marked slot. If its partner lies
outside, use contact. If just the pair lies inside, use scalar covariance
in a two-plane. Otherwise a third active slot lets us trade the whole pair.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

variable {j : ι} {S : Finset ι}

omit [DecidableEq ι] in
theorem apart_of_split {f : ι → R} (h : Split S b f) (ho : o ∈ S) (hi : i ∉ S) :
    Apart (f o) (f i) := by
  apply Commutator.reverse
  refine ⟨b,0,1,zero_lt_one,?_,?_⟩
  · intro x hx
    have e := congrArg (eval x) (h.2 i hi)
    rw [map_mul,map_zero] at e
    rw [(mul_eq_zero.mp e).resolve_right hx,abs_zero]
  · intro x hx
    have e : eval x b = 1 := by
      apply mul_right_cancel₀ hx
      rw [← map_mul,h.1 o ho,one_mul]
    rw [e,abs_one]

variable [Fintype ι]

theorem group_gone (hio : i ≠ o) (hc : Caps T) (hr : Lower T)
    (hs : Tracks 1 T) (hx : Rows o T) (hd : Contact o i T)
    (he : Trade o i T) (S : Finset ι) : Gone o T S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro ho b f h
    by_cases hi : i ∈ S
    · by_cases hm : ∃ j ∈ S, j ≠ o ∧ j ≠ i
      · obtain ⟨j,hj,hjo,hji⟩ := hm
        have ht := he.blocked ho hi (shrink 1 b) f
        have hsp : Tracks (shrink 2 b) (block T S (shrink 1 b) f) :=
          block_tracks hs (shrink_next 1 b) (fun j hj => shrink_zero (h.2 j hj) 1)
        have hl := blocked_leg ih ho h
        have ht' := ht.center (j:=⟨j,hj⟩) (block_caps hc _ _ _) hl
          (fun e => hio (congrArg Subtype.val e)) (fun e => hjo (congrArg Subtype.val e))
          (fun e => hji (congrArg Subtype.val e))
        have hv := on_patch ⟨o,ho⟩ hsp ht' hl
          (block_caps hc _ _ _) (block_lower hr _ _ _) (shrink_next 2 b)
          (f:=f ∘ Subtype.val) (fun k => shrink_fix (h.1 _ k.property) (by decide))
        simpa only [Vanish,block_apply,h.realizes] using hv
      · exact hx.pair hio f (fun j hjo hji => h.2 j (fun hj => hm ⟨j,hj,hjo,hji⟩)) (h.1 o ho)
    · exact hd f (apart_of_split h ho hi)

theorem group_vanish (hio : i ≠ o) (hc : Caps T) (hr : Lower T)
    (hs : Tracks 1 T) (hx : Rows o T) (hd : Contact o i T)
    (he : Trade o i T) (f : ι → R) : Fades (fun n => T n f) :=
  group_gone hio hc hr hs hx hd he Finset.univ (Finset.mem_univ _) 1 f
    ⟨fun _ _ => one_mul _, fun _ hj => (hj (Finset.mem_univ _)).elim⟩

#print axioms group_gone
#print axioms group_vanish
end ADM.Quantum.ScalarWard.Depth
