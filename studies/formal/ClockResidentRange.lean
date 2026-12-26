import Formal.ClockResidentStaticBit

/-! A commutation check in the physical bits. In the static output
device each local comparison can still be written in the same five-cell
neighbourhood. Bond and mark costs require only distance one. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Axes
open StillGround
variable {n m : ℕ}

def close (i j : Fin n) := ∃ k, Near i k ∧ Near k j

theorem away (i j : Fin n) (h : ¬ close i j) : ¬ Near i j :=
  fun g => h ⟨i,Or.inl rfl,g⟩

theorem equal_all (z w : Point n) (h : ∀ j, equalCell z w j) : z = w := by
  refine Prod.ext (funext fun i => (h i).1.1) (Prod.ext ?_ (funext fun i => (h i).2))
  exact Prod.ext
    (Prod.ext (funext fun i => (h i).1.2.1) (funext fun i => (h i).1.2.2.1))
    (Prod.ext (funext fun i => (h i).1.2.2.2.1) (funext fun i => (h i).1.2.2.2.2))

theorem target_untouched (z : Point n) (i j : Fin n) (b : Bool) (ne : j ≠ i) :
    equalCell ((fixed i).target b z) z j := by
  cases b <;> simp [equalCell,Same,Port.target,fixed,StillGround.flip,ne]

theorem target_same (z w : Point n) (i j : Fin n) (b : Bool) (h : equalCell z w j) :
    equalCell ((fixed i).target b z) ((fixed i).target b w) j := by
  obtain ⟨⟨a,x,y,l,r⟩,d⟩ := h
  cases b <;> simp [equalCell,Same,Port.target,fixed,StillGround.flip,a,x,y,l,r,d]

variable {A : RecordRule n} (h : 2 ≤ n)

theorem distant (ha : Within A) (p : Term n) (j : Fin n) (far : ¬ close p.1 j)
    (b : Bool) (z : Point n) :
    (law A h).move p ((fixed j).target b z) = (fixed j).target b ((law A h).move p z) := by
  apply equal_all
  intro k
  by_cases e : Near p.1 k
  · have ne : k ≠ j := by intro g; subst k; exact away _ _ far e
    have u := radius_two h ha ((fixed j).target b z) z p
      (fun r hr t ht => target_untouched z _ _ _ (by
        intro g
        subst t
        exact far ⟨r,hr,ht⟩)) k e
    have v := target_untouched ((law A h).move p z) j k b ne
    simp only [equalCell,Same] at u v ⊢
    grind
  · have u := outside h ha ((fixed j).target b z) p k e
    have v := target_same _ _ j k b (outside h ha z p k e)
    simp only [equalCell,Same] at u v ⊢
    grind

theorem projector_commutes (ha : Within A) (p : Term n) (j : Fin n)
    (far : ¬ close p.1 j) (f : V n) :
    (law A h).P p (rotate j f) = rotate j ((law A h).P p f) := by
  funext z
  obtain ⟨⟨a,_,_,l,r⟩,d⟩ := outside h ha z p j (away _ _ far)
  have v : (fixed j).parity ((law A h).move p z) = (fixed j).parity z := by
    simp [Port.parity,fixed,l,r,d]
  simp only [Law.P,rotate,Z,Port.O,v,a,distant h ha p j far]
  ring

theorem diagonal_commutes (i : Fin n) (g : Point n → ℂ)
    (localRule : ∀ z w, (∀ k, Near i k → equalCell z w k) → g z = g w)
    (j : Fin n) (far : ¬ Near i j) (f : V n) :
    (fun z => g z * rotate j f z) = rotate j (fun z => g z * f z) := by
  funext z
  have eq (b : Bool) : g ((fixed j).target b z) = g z :=
    localRule _ _ (fun k hk => target_untouched _ _ _ _ (by intro e; subst k; exact far hk))
  simp only [rotate,Port.O,Z,eq]
  ring

open scoped Classical in
theorem localized (B : RecordRule (2*m)) (hb : Within B) (h' : 2 ≤ 2*m) (p : Term (2*m))
    (f : V (2*m)) :
    let t := (Finset.univ : Finset (Fin m)).toList.filter fun i => decide (close p.1 (site i))
    readAll ((law B h').P p (readAll f)) = block t ((law B h').P p (block t f)) := by
  apply omit_outside
  intro i e g
  exact projector_commutes h' hb p _ (by simpa using e) g

end ClockNetwork.Resident.Ring.Axes
