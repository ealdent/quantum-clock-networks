import ScalarWardFollows
/-! # Leading words and bounds on the regulated common domain -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000


variable {x : V} {j : ℕ}

theorem edge0 (f : R) (h : Low 0 x) :
    rise 0 f x = mk 0 (bottom x • f, 0, 0) 0 0 := by
  simp only [rise,b₀_apply,start,(h.one (by decide)).1,mul_zero,map_zero]

theorem edge1 (f : R) (h : Low 1 x) :
    rise 1 f x = mk 0 (0,(blend x).1 • grad f,0) 0 0 := by
  simp only [rise,b₁_apply,first,(h.two (by decide)).1,map_zero]
  rfl

theorem edge2 (f : R) (h : Low 2 x) :
    rise 2 f x = mk 0 (0,0,crossMap (grad f) (blend x).2.1) 0 0 := by
  simp only [rise,b₂_apply,second,(h.three (by decide)).1,map_zero,neg_zero]
  rfl

theorem edge3 (f : R) (h : Low 3 x) :
    rise 3 f x = top (avg (dotMap (grad f) (blend x).2.2)) := by
  simp only [rise,b₃_apply,finish,h.four (by decide),zero_smul]
  rfl

theorem Low.next (h : Low j x) (hj : j < 4) (f : R) : Low (j+1) (Four.rise j f x) := by
  interval_cases j
  · exact ⟨by omega,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  · exact h.first f
  · exact h.second f
  · exact h.finish f

theorem Low.clean (h : Low j x) (hj : j < 4) (f : R) : lower (Four.rise j f x) = 0 := by
  interval_cases j
  · rw [edge0 f h]; rfl
  · rw [edge1 f h]; rfl
  · rw [edge2 f h]; rfl
  · rw [edge3 f h]; rfl

def chief : List R → V
  | [] => vac
  | f::w => rise w.length f (chief w)

theorem level (w : List R) (hw : w.length ≤ 4) : Low w.length (chief w) := by
  induction w with
  | nil => exact low_vac
  | cons f w ih =>
    simp only [List.length_cons] at hw
    exact (ih (by omega)).next (by omega) f

theorem clean (w : List R) (hw : w.length ≤ 4) : lower (chief w) = 0 := by
  cases w with
  | nil => rfl
  | cons f w =>
    simp only [List.length_cons] at hw
    exact (level w (by omega)).clean (by omega) f

theorem follows (w : List R) (hw : w.length ≤ 4) :
    Follows w.length (fun n => (A n).word w) (chief w) := by
  induction w with
  | nil =>
    refine ⟨fun _ => low_vac,?_⟩
    simp only [List.length_nil,show ∀ n, scale n 0 = 1 from fun _ => rfl,one_smul]
    exact Strong.const _
  | cons f w ih =>
    simp only [List.length_cons] at hw
    exact (ih (by omega)).next (by omega) f

theorem word_limit (w : List R) (hw : w.length ≤ 4) :
    ∃ u, Strong (fun n => (A n).word w) u := by
  by_cases h : w.length = 0
  · rw [List.length_eq_zero_iff.mp h]
    exact ⟨_,Strong.const vac⟩
  have hw' := follows w hw
  by_cases he : w.length = 4
  · rw [he] at hw'
    exact ⟨_,hw'.full⟩
  exact ⟨_,hw'.short (by omega) (by omega)⟩

theorem wordCap (hj : j ≤ 4) : WordCap A j := by
  intro w hw
  obtain ⟨u,hu⟩ := word_limit w (by omega)
  obtain ⟨C,hC⟩ := hu.limit.norm.bddAbove_range
  exact ⟨C, (norm_nonneg _).trans (hC (Set.mem_range_self 0)),
    fun n => hC (Set.mem_range_self n)⟩

#print axioms follows
#print axioms wordCap
end ADM.Quantum.ScalarWard.Four
