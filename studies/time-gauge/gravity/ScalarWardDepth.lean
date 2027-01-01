import ScalarWardCollapse

/-!
# All finite arities with one exchange test

Induct on active slots. At every step only the original midpoint is
exchanged. In particular no lower-order regulator tests are needed.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] [Fintype ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

theorem block_response {S : Finset ι} {g : ι → R}
    (hq : b*q=q) (hg : ∀ j ∉ S, b*g j=0) (n : ℕ) (u : R)
    {f : ↥S → R} (hf : fixed q f) :
    response (fun _ => 0) u (block T S b g n) f =
    response (fun _ => 0) (u*b) (T n) (plug S b g f) := by
  let v := plug S b g f
  let row (j : ι) := T n (Function.update v j ((u*b)*d (v j)))
  have h₀ : ∑ j ∈ S, row j = ∑ j, row j := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    apply MultilinearMap.map_coord_zero (T n) j
    rw [Function.update_self,mul_assoc,show v j = g j from plug_off S b g f hj,
      kill_d (hg j hj),mul_zero]
  simp only [response,zero_smul,add_zero]
  change (∑ i, block T S b g n (Function.update f i (u*d (f i)))) = ∑ j, row j
  rw [← h₀,← Finset.sum_coe_sort S row]
  apply Finset.sum_congr rfl
  intro i _
  have h : b*f i=f i := fix_extend hq (hf i)
  have hi : v i = f i := by rw [show v i = _ from plug_mem S b g f i,mul_comm,h]
  unfold row
  rw [block_apply,plug_update,hi]
  congr 2
  ring

theorem block_tracks (hs : Tracks 1 T) {S : Finset ι} {g : ι → R}
    (hq : b*q=q) (hg : ∀ j ∉ S, b*g j=0) : Tracks q (block T S b g) := by
  intro u f f' hf hf'
  simp only [block_response (T:=T) hq hg _ u hf,block_response (T:=T) hq hg _ u hf',
    block_apply]
  exact hs _ _ _ (fun _ => one_mul _) (fun _ => one_mul _)

theorem gone (hc : Caps T) (hr : Lower T)
    (hs : Tracks 1 T) (he : Center o T) (S : Finset ι) : Gone o T S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro ho b f h
    have hsp : Tracks (shrink 2 b) (block T S (shrink 1 b) f) :=
      block_tracks hs (shrink_next 1 b) (fun j hj => shrink_zero (h.2 j hj) 1)
    have hv := on_patch ⟨o,ho⟩ hsp (center_block he ho _ _) (blocked_leg ih ho h)
      (block_caps hc _ _ _) (block_lower hr _ _ _) (shrink_next 2 b)
      (f:=f ∘ Subtype.val) (fun k => shrink_fix (h.1 _ k.property) (by decide))
    simpa only [Vanish,block_apply,h.realizes] using hv

theorem vanish (hc : Caps T) (hr : Lower T)
    (hs : Tracks 1 T) (he : Center o T) (f : ι → R) : Fades (fun n => T n f) :=
  gone hc hr hs he Finset.univ (Finset.mem_univ _) 1 f
    ⟨fun _ _ => one_mul _,fun j hj => (hj (Finset.mem_univ j)).elim⟩

#print axioms block_tracks
#print axioms vanish
end ADM.Quantum.ScalarWard.Depth
