import SplitRepairTrace
import SplitSpatial

/-! # Corrected spatial generators on arbitrary vector fields -/
noncomputable section
namespace ADM.Split.W
open SplitLimit SplitWick TorusSpace Finset
open SplitWick.Domain.Spatial (Translation)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Filter
open Wave (BoundedColumn)
open SplitWick.Domain (States)
open SplitWick.Domain.Spatial (generator)
open scoped Topology

/-- The corrected cutoff still has the same domain obstruction. -/
theorem shiftFix_iff (X : Vec R) (v : States) :
    BoundedColumn (form (shiftFix X)) v ↔ v = 0 ∨ Translation X := by
  rw [shiftFix_form,SplitWick.Domain.Spatial.shift_iff]

theorem shiftFix_generator {X : Vec R} (hx : Translation X) (u v : States) :
    form (shiftFix X) u v = Grid.gram u (generator hx v) := by
  rw [shiftFix_form,SplitWick.Domain.Spatial.generator_matrix hx]

private theorem zero_normal (j : ℕ) : action (normal 0) j = 0 := by
  apply Repeat.wick_zero
  intro x
  simp only [grid,Block.eval_scale,Block.eval_collect,eval_expand]
  change _ * ∑ s, Repeat.read x s (normal 0) = 0
  simp [normal,Repeat.read_mul,Repeat.read_coeff]

theorem zero_normal_form : form (normal 0) = 0 := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have h0 : Grid.gram u 0 = 0 := by
    simpa only [zero_smul,zero_mul] using Grid.gram_smul_right u v 0
  apply tendsto_nhds_unique (converges (normal 0) u v)
  simp only [zero_normal,LinearMap.zero_apply,h0]
  exact tendsto_const_nhds

private theorem static_lapse {xs : List (Vec R)} (hx : ∀ Y ∈ xs, Translation Y) (hn : xs ≠ []) :
    xs.foldr lapseRate 1 = 0 := by
  induction xs with
  | nil => contradiction
  | cons X xs ih =>
    rw [List.foldr_cons]
    by_cases he : xs = []
    · have h := hx X List.mem_cons_self
      simp [he,lapseRate,Electric.Chart.dir,Electric.Chart.div,h.d]
    rw [ih (fun Y hY => hx Y (List.mem_cons_of_mem _ hY)) he]
    simp [lapseRate,Electric.Chart.dir]

/-- All fixed matrix elements of any nonempty sequence of corrected
constant translations acting on the uniform lapse tend to zero. -/
theorem translations_uniform {xs : List (Vec R)} (hx : ∀ Y ∈ xs, Translation Y) (hn : xs ≠ []) :
    Wave.Converges (fun j => quantum j (wrap DFix xs (C 1))) 0 := by
  simpa only [static_lapse hx hn,zero_normal_form] using translations_normal xs hx 1

theorem repaired_triple {X Y : Vec R} (hx : Translation X) (hy : Translation Y) :
    Wave.Converges (fun j => quantum j (.fork (DFix X) (.fork (DFix Y) (C 1)))) 0 := by
  apply translations_uniform (xs:=[X,Y]) _ (by simp)
  intro Z h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> assumption

#print axioms shiftFix_iff
#print axioms shiftFix_generator
#print axioms zero_normal_form
#print axioms translations_uniform
#print axioms repaired_triple
end ADM.Split.W
