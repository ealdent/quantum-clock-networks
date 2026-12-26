import Formal.RingSixPlace
import Formal.RingAssemble

/-!
Two checks used for the short cases. A constant color on each Bell
link can name a sensing edge missed by that entire component. For the
other easy cases a grouping will give a uniform gap directly.
-/
noncomputable section
namespace RingSix
open RingGraph RingObservation RingStation RingAffine RingGap RingBundle RingRows
open scoped Fin.CommRing

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {R : RingHaar.Ring E} {X : Links E J} {w : Wiring}

theorem away_from_near (many : 2 ≤ Fintype.card E) {δ : ℝ} (d : 0 < δ)
    (gap : ∀ {V : Type} {T : History V} {H : V → States E (Input J)}
      {s : V → ℝ} {o : V}, Trial (RingStation.basis R X) R T H s o →
      s o ≤ RingScore.optimum (Fintype.card E) - δ) :
    ¬Near (RingStation.basis R X) R := by
  intro n
  have p : 0 < coeffScore E (Input J) := mul_pos (by norm_num)
    (RingScore.scale_pos (Fintype.card_pos (α := E)) (base_ok E (Input J)).1)
  obtain ⟨V,T,H,s,o,t,h⟩ := n _ (mul_pos p d)
  rw [t.loss_root many] at h
  exact (mul_lt_mul_iff_right₀ p).mp h |>.not_ge (le_sub_comm.mp (gap t))

theorem grouped_gap (many : 2 ≤ Fintype.card E) {m : Mode}
    (b : Nonempty (Grouping (RingStation.basis R X) m RingPort.small)) :
    ¬Near (RingStation.basis R X) R := by
  obtain ⟨δ,d,h⟩ := Grouping.transfer.{0} (Classical.choice b) many
  exact away_from_near many d (fun t => h t)

omit [Nonempty E] [Fintype E] [DecidableEq E] in
theorem monochrome {C : Finset E} (conn : Connected X C) (g : E → Z)
    (c : ∀ j, g (X j).1 = g (X j).2) {x y : E} (a : x ∈ C) (b : y ∈ C) : g x = g y := by
  let W := C.filter fun i => g x = g i
  by_contra n
  have out : y ∉ W := fun t => n (Finset.mem_filter.mp t).2
  obtain ⟨u,h,v,k,e,j,q⟩ := conn W ⟨x,Finset.mem_filter.mpr ⟨a,rfl⟩⟩
    (Finset.filter_subset _ _) (fun r => out (r.symm ▸ b))
  have d := c j
  have z : g u = g v := by
    rcases q with q|q <;> rw [q] at d
    · exact d
    exact d.symm
  exact e (Finset.mem_filter.mpr ⟨k,(Finset.mem_filter.mp h).2.trans z⟩)

def misses (w : Wiring) (g : Z → Z) :=
  (∀ j, g (w j).1 = g (w j).2) ∧ ∀ i, g i ≠ i ∧ g i ≠ i-1

instance (w : Wiring) (g : Z → Z) : Decidable (misses w g) := by unfold misses; infer_instance

theorem missing_good (g : Z → Z) (q : misses w g) : Good w := by
  intro E _ _ _ R X c
  have size := c.size
  apply show (¬∃ C, Covers R C ∧ Connected X C) → ¬Near (RingStation.basis R X) R from
    fun none => by
      obtain ⟨δ,d,h⟩ := RingUncovered.uncovered_gap.{0} (by omega) none
      exact away_from_near (by omega) d h
  rintro ⟨C,cov,conn⟩
  let a := g ∘ c.site.symm
  have same (j) : a (X j).1 = a (X j).2 := by
    obtain ⟨j,rfl⟩ := c.idx.surjective j
    rcases c.join j with h|h <;> simp [a,h,q.1]
  obtain ⟨b⟩ := naming c.cyc
  obtain ⟨x,hx⟩ : C.Nonempty := by
    rcases cov (c.site 0) with t|t <;> exact ⟨_,t⟩
  have diff (i) (h : c.site i ∈ C) : a x ≠ i ∧ a x ≠ i-1 := by
    rw [monochrome conn a same hx h]
    simpa [a] using q.2 i
  have r : c.site (a x) ∈ C ∨ c.site (a x+1) ∈ C := by
    have z := cov (b.edge (a x))
    rcases b.path (a x) with h|h <;> obtain ⟨u,v⟩ := Prod.mk.inj h <;> rw [v,u] at z
    · exact z
    exact z.symm
  rcases r with h|h
  · exact (diff _ h).1 rfl
  exact (diff _ h).2 (add_sub_cancel_right _ _).symm

end RingSix
