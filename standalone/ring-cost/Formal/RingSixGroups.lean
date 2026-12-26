import Formal.RingSixPrivate

/-!
An incidence certificate gives an actual grouping in the earlier
four-bit theorem, including all unused Bell indices.
-/
noncomputable section
namespace RingSix
open RingGraph RingStation RingWiring RingLocal RingTensor RingGrid RingRouting
open RingBundle RingRows RingSignal RingCode RingPort RingAssemble

variable {E : Type} {X : Links E J} {R : RingHaar.Ring E} {w : Wiring}
    {m : Mode} {a : Labs} {b : Digits}

theorem Placed.inside (c : Placed R X w) (h : mapsTo m a b) {out : Finset J}
    (rest : ∀ j, c.idx j ∉ out → a (w j).1 = a (w j).2) :
    RingSix.inside X (h.group c.site) out := by
  intro i
  obtain ⟨j,rfl⟩ := c.idx.surjective i
  intro t
  have e := c.ends a j
  rw [rest j t] at e
  apply Subtype.ext
  rcases e with e|e <;> exact (congrArg Prod.fst e).trans (congrArg Prod.snd e).symm

theorem single_good (a : Labs) (b : Digits) (l : J) (h : mapsTo .single a b)
    (edge : unordered (a (w l).1,a (w l).2) .endA .endC)
    (rest : ∀ j, j ≠ l → a (w j).1 = a (w j).2) : Good w := by
  intro E _ _ _ R X c
  obtain ⟨q⟩ := naming c.cyc
  have x : joins (assist X (Home (h.group c.site)) (c.idx l)) .endA .endC :=
    (c.ends a l).trans edge
  have r : inside X (h.group c.site) {c.idx l} :=
    c.inside h (fun j n => rest _ (by simpa using n))
  apply grouped_gap (m := .single) (by rw [c.size]; decide)
  apply assemble (h.group c.site) _ (h.onto q.edge) (split_one X (h.group c.site) (c.idx l))
  intro p u v f y z t
  change See p.val (route R (a ∘ c.site.symm)) (fun i => digit u v (b (q.edge.symm i)))
      (fun i => digit y z (b (q.edge.symm i))) ∧
    See p.val (assist X (Home (h.group c.site))) f t ↔ _
  rw [h.sees q,single_reads,single_private x r,← and_assoc]
  exact and_congr_left' (one_label _ p.property u v y z (f (c.idx l)) (t (c.idx l)))

theorem double_good (a : Labs) (b : Digits) (l r : J) (h : mapsTo .double a b) (n : l ≠ r)
    (edgeA : unordered (a (w l).1,a (w l).2) .endA .hubB)
    (edgeC : unordered (a (w r).1,a (w r).2) .endC .hubB)
    (rest : ∀ j, j ≠ l → j ≠ r → a (w j).1 = a (w j).2) : Good w := by
  intro E _ _ _ R X c
  obtain ⟨q⟩ := naming c.cyc
  have x : joins (assist X (Home (h.group c.site)) (c.idx l)) .endA .hubB :=
    (c.ends a l).trans edgeA
  have z : joins (assist X (Home (h.group c.site)) (c.idx r)) .endC .hubB :=
    (c.ends a r).trans edgeC
  have e : inside X (h.group c.site) {c.idx l,c.idx r} := by
    apply c.inside
    intro j hj
    simp at hj
    exact rest _ hj.1 hj.2
  have ne := c.idx.injective.ne n
  apply grouped_gap (m := .double) (by rw [c.size]; decide)
  apply assemble (h.group c.site) _ (h.onto q.edge) (split_two X (h.group c.site) _ _ ne)
  intro p u v f y w t
  change See p.val (route R (a ∘ c.site.symm)) (fun i => digit u v (b (q.edge.symm i)))
      (fun i => digit y w (b (q.edge.symm i))) ∧
    See p.val (assist X (Home (h.group c.site))) f t ↔ _
  rw [h.sees q,double_reads,double_private ne x z e,← and_assoc]
  exact and_congr_left' (two_label _ u v y w (f (c.idx l)) (t (c.idx l))
    (f (c.idx r)) (t (c.idx r)))

end RingSix
