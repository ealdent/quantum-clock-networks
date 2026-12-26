import Formal.ClockResidentPassage
import Formal.ClockResidentMaterial

/-! A comparison using a separately frozen notebook would see the
choice of direction. But its entire joint output, down to the complex
amplitudes, is also a unique ground state with a local record rule.
If the record is part of the state, its interpretation as frozen and
authentic still needs physical justification. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Trace
open StillGround
variable {n : ℕ}

def prior (e : Mask n ≃ Mask n) (z : Point n) : Cube (Wire n) :=
  pack (report (along plain e z))

theorem prior_flag (e : Mask n ≃ Mask n) (z : Point n) (j : Fin n) :
    prior e z (j,false,false) = e z.1 j := rfl

theorem near_prior (e : Mask n ≃ Mask n) (he : Direction e) (z w : Point n) (p : Wire n)
    (h : ∀ j, Near p.1 j → equalCell z w j) : prior e z p = prior e w p := by
  obtain ⟨⟨a,x,_,l,r⟩,d⟩ := h _ (Or.inl rfl)
  have f := (h _ (Or.inr (Or.inl rfl))).1.1
  have g := (h _ (Or.inr (Or.inr rfl))).1.1
  have eq : e z.1 p.1 = e w.1 p.1 := by
    rcases he with rfl|rfl
    · change (seam _ ^^ _) = (seam _ ^^ _)
      rw [f]
    · change (seam _ ^^ _) = (seam _ ^^ _)
      rw [g]
  simp [prior,pack,report,along,framed,frame,plain,world,see,eq,a,x,l,r,d]

theorem affected (h : 2 ≤ n) (e : Mask n ≃ Mask n) (he : Direction e) (z : Point n)
    (r : Cube (Wire n)) (p : Term n) (w : Wire n) (far : ¬ Near p.1 w.1) :
    (((law plain h).withLog (prior e)).move p (z,r)).2 w = r w := by
  apply Law.no_write
  symm
  apply near_prior e he
  intro j hj
  exact plain_away h z p j (by intro k; subst j; exact far (nearby.mp hj))

/-- Hypothetical two-access experiment. The report is copied at the
proposed previous end. Transport the original by e⁻¹ and leave that
copy untouched. Pulling back the amplitudes uses e. -/
def frozen (e : Mask n ≃ Mask n) (c : ℂ) (w : Point n × Cube (Wire n)) : ℂ :=
  Law.recorded (fun z => pack (report z)) (ray plain c) (along plain e w.1,w.2)

theorem imitate (h : 2 ≤ n) (e : Mask n ≃ Mask n) (he : Direction e) (c : ℂ) :
    frozen e c = Law.recorded (prior e) (ray plain c) := by
  have u : Compatible plain h (along plain e) := by
    rcases he with rfl|rfl
    · exact (compatible plain h).2.1
    · exact (compatible plain h).2.2
  funext w
  have t : ray plain c (along plain e w.1) = ray plain c w.1 := congrFun (u.2 c) w.1
  simp only [frozen,Law.recorded,prior,t]

variable [NeZero n]

theorem full_imitation (h : 2 ≤ n) (e : Mask n ≃ Mask n) (he : Direction e)
    (F : Point n × Cube (Wire n) → ℂ) :
    ((law plain h).withLog (prior e)).energy F = 0 ↔ ∃ c : ℂ, F = frozen e c := by
  rw [Law.energy_zero,Law.factor]
  simp_rw [← Law.energy_zero,ground plain h,imitate h e he]
  constructor
  · rintro ⟨f,⟨c,rfl⟩,rfl⟩
    exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨_,⟨c,rfl⟩,rfl⟩

theorem order_bit (h : 2 ≤ n) (a : Mask n) (ha : Good a) (inside : bad a 0 = false) :
    ∃ (e : Mask n ≃ Mask n) (i : Fin n), Direction e ∧ Less a i ∧
      ∀ u d, prior e (a,u,d) (i,false,false) = false ∧
        prior e.symm (a,u,d) (i,false,false) = true := by
  obtain ⟨e,i,j,he,hi,hj,f,g⟩ := two_orders h a ha inside
  obtain ⟨en,lit⟩ := (compare _ _).1.mp hi
  refine ⟨e,i,he,hi,fun u d => ?_⟩
  simp only [prior_flag,f,g]
  exact ⟨by simp [link,en,StillGround.flip,lit],(recover_iff _ _).mp hj.1 i lit⟩

end ClockNetwork.Resident.Ring.Trace
