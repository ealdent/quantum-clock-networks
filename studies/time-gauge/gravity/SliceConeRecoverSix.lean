import SliceConeRecover

/-! # A fixed list of six directions detects every spatial metric difference -/
noncomputable section
namespace ADM.Slice.Cone

variable {f g : Frame} {z : Jet}

def axisCov (i : Fin 3) : Cov := ContinuousLinearMap.proj i

/-- The three diagonal choices give twice the corresponding coordinate covector. -/
def ray (i j : Fin 3) : Cov := axisCov i + axisCov j

theorem ray_ne (i j : Fin 3) : ray i j ≠ 0 := by
  intro h
  have he := congrArg (fun l : Cov => l (fun _ => (1:ℝ))) h
  norm_num [ray,axisCov] at he

/-- A common normal plus the six scalar readings in the upper triangle is complete. -/
theorem recover_six (hz : z ∈ f.dom) (hz' : z ∈ g.dom) (hn : f.n z = g.n z)
    (h : ∀ i j : Fin 3, i ≤ j → ray i j (f.up z (ray i j)) = ray i j (g.up z (ray i j))) :
    f.g z.1 = g.g z.1 := by
  have hq (i j : Fin 3) : ray i j (f.up z (ray i j)) = ray i j (g.up z (ray i j)) := by
    rcases le_total i j with hij | hji
    · exact h i j hij
    · rw [show ray i j = ray j i by rw [ray,ray,add_comm]]
      exact h j i hji
  have hd (i : Fin 3) : axisCov i (f.up z (axisCov i)) = axisCov i (g.up z (axisCov i)) := by
    have hs := hq i i
    simp only [ray,map_add,ContinuousLinearMap.add_apply] at hs
    linarith only [hs]
  have ha (i : Fin 3) : f.up z (axisCov i) = g.up z (axisCov i) := by
    funext j
    change axisCov j (f.up z (axisCov i)) = axisCov j (g.up z (axisCov i))
    have hs := hq i j
    simp only [ray,map_add,ContinuousLinearMap.add_apply,up_symm hz (axisCov i) (axisCov j),
      up_symm hz' (axisCov i) (axisCov j)] at hs
    linarith only [hs,hd i,hd j]
  apply recover_normal hz hz' hn
  intro l _
  have he : f.up z l = g.up z l := by
    funext i
    change axisCov i (f.up z l) = axisCov i (g.up z l)
    rw [up_symm hz,up_symm hz',ha]
  rw [he]

theorem detect_six (hz : z ∈ f.dom) (hz' : z ∈ g.dom) (hn : f.n z = g.n z)
    (hne : f.g z.1 ≠ g.g z.1) :
    ∃ i j : Fin 3, i ≤ j ∧ ray i j ≠ 0 ∧
      ray i j (f.up z (ray i j)) ≠ ray i j (g.up z (ray i j)) := by
  by_contra! h
  exact hne (recover_six hz hz' hn fun i j hij => h i j hij (ray_ne i j))

#print axioms ray_ne
#print axioms recover_six
#print axioms detect_six

end ADM.Slice.Cone
