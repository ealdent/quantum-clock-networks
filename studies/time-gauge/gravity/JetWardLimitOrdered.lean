import JetWardLimitCluster

/-!
# Arbitrary spectators to an alternating local pair

Only one pair of slots obeys the contact hypothesis. Other slots are
arbitrary. No contact, permutation or factorization law involving one
of them is used.
-/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Ordered
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1750000

variable {ι : Type} [DecidableEq ι] {o i : ι}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E} {S : Finset ι} {b : R} {f : ι → R}

theorem Split.block (h : Split S b f) (v : ↥S → R) :
    Split S (shrink 0 b) (plug S (shrink 1 b) f v) := by
  constructor
  · intro k hk
    rw [plug,dif_pos hk,mul_left_comm,shrink_next 0]
  · intro k hk
    rw [plug_off _ _ _ _ hk]
    exact shrink_zero (h.2 _ hk) 0

theorem Split.realizes (h : Split S b f) : plug S (shrink 1 b) f (f ∘ Subtype.val) = f := by
  funext k
  by_cases hk : k ∈ S
  · rw [plug,dif_pos hk,Function.comp_apply,mul_comm]
    exact shrink_fix (h.1 _ hk) (by decide)
  · exact plug_off _ _ _ _ hk

theorem split_collar (hd : Contact o i T) (ih : ∀ K ⊂ S, Dead o i T K)
    (ho : o ∈ S) (hi : i ∈ S) (h : Split S b f) :
    Localizes ⟨o,ho⟩ (block T S (shrink 1 b) f) := by
  apply collar_of_separation
  intro j _ u v hn hf
  have hn' := (hn.mul (shrink 1 b))
  have hf' := (hf.mul (shrink 1 b))
  apply cluster (j:=j.val) (u:=u) hd ih ho hi j.property (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (1:ℝ) < 5/2) (h.block v)
  · exact (plug_mem _ _ f v ⟨o,ho⟩).symm ▸ hn'
  · rw [plug_mem]
    exact hf'

variable [Fintype ι]

theorem dead (hne : o ≠ i) (hd : Contact o i T) (ht : Caps T) (hr : Lower T)
    (hs : FullSpatial T) (halt : Alternating o i T) (S : Finset ι) :
    Dead o i T S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro ho hi b f h
    have he : (⟨o,ho⟩ : ↥S) ≠ ⟨i,hi⟩ := fun e => hne (congrArg Subtype.val e)
    have hsp : SpatialOn (shrink 2 b) (block T S (shrink 1 b) f) :=
      block_spatial hs (shrink_next 1 b) (fun j hj => shrink_zero (h.2 j hj) 1)
    have hv := group_on he (block_caps ht _ _ _) (block_lower hr _ _ _)
      (split_collar hd ih ho hi h) hsp (block_alternating halt ho hi _ _)
      (shrink_next 2 b) (f:=f ∘ Subtype.val) (fun k => shrink_fix (h.1 _ k.property) (by decide))
    simpa only [block_apply,h.realizes] using hv

/-- A norm second moment needs only its own scalar spatial law,
its own per-tuple bound and regularity, and contact on the first pair. -/
theorem vanish (hne : o ≠ i) (hd : Contact o i T) (ht : Caps T) (hr : Lower T)
    (hs : FullSpatial T) (halt : Alternating o i T) (f : ι → R) :
    Fades (fun n => T n f) :=
  dead hne hd ht hr hs halt Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) 1 f
    ⟨fun _ _ => one_mul _,fun j hj => (hj (Finset.mem_univ j)).elim⟩

#print axioms split_collar
#print axioms dead
#print axioms vanish
end ADM.Quantum.JetWard.Regulated.Ordered
