import Formal.ClockResidentGround

/-! Locality in the physical computational basis, including words with
a bad mark or several failed bonds. No promises on the input subspace
are needed to bound the range of an individual interaction. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround

variable {n : ℕ}

theorem sensor (a b : Mask n) (i : Fin n) (l : a (back i) = b (back i))
    (r : a (ahead i) = b (ahead i)) : gate a i = gate b i := by
  simp only [gate,bad,l,r,back_ahead]
  cases a i <;> cases b i <;> cases b (back i) <;> cases b (ahead i) <;> split_ifs <;> rfl

def Near (i j : Fin n) := j = i ∨ j = back i ∨ j = ahead i

theorem nearby {i j : Fin n} : Near i j ↔ Near j i := by
  simp only [Near, ← before_iff i j, ← before_iff j i]
  grind

def Same (z w : Point n) (j : Fin n) :=
  z.1 j = w.1 j ∧ z.2.1.1.1 j = w.2.1.1.1 j ∧ z.2.1.1.2 j = w.2.1.1.2 j ∧
  z.2.1.2.1 j = w.2.1.2.1 j ∧ z.2.1.2.2 j = w.2.1.2.2 j

def Within (A : RecordRule n) := ∀ (z w : Point n) (j : Fin n),
  (∀ k, Near j k → Same z w k) → A z.1 z.2.1 j = A w.1 w.2.1 j

theorem fixed_wiring : Within (plain (n := n)) := by
  intro z w j he
  obtain ⟨a,x,_,l,r⟩ := he j (Or.inl rfl)
  simp [plain,world,see,a,x,l,r]

theorem remote (z : Point n) (p : Term n) (j : Fin n) (h : j ≠ p.1) :
    Same (step p z) z j := by
  obtain ⟨i,_ | ⟨b,c⟩⟩ := p
  · simp only [Same,step,link]
    split <;> simp [StillGround.flip,show j ≠ i from h]
  · cases b <;> cases c <;> simp [Same,step,change,StillGround.flip,show j ≠ i from h]

theorem acts_here (z w : Point n) (p : Term n) (j : Fin n)
    (hj : Same z w j) (hg : gate z.1 p.1 = gate w.1 p.1) :
    Same (step p z) (step p w) j := by
  obtain ⟨a,x,y,l,r⟩ := hj
  obtain ⟨i,_ | ⟨b,c⟩⟩ := p
  · change gate z.1 i = gate w.1 i at hg
    simp only [Same, step, link, hg]
    split <;> simp [StillGround.flip,a,x,y,l,r]
  · cases b <;> cases c <;> simp [Same,step,change,StillGround.flip,a,x,y,l,r]

def equalCell (z w : Point n) (j : Fin n) := Same z w j ∧ z.2.2 j = w.2.2 j

variable {A : RecordRule n}

theorem at_site (h : 2 ≤ n) (z : Point n) (p : Term n) (j : Fin n) :
    ((law A h).move p z).2.2 j =
      ((z.2.2 j ^^ A z.1 z.2.1 j) ^^ A (step p z).1 (step p z).2.1 j) := by
  obtain ⟨i,_ | t⟩ := p <;> rfl

theorem same_step (h : 2 ≤ n) (z : Point n) (p : Term n) (j : Fin n) (w : Point n) :
    Same ((law A h).move p z) w j ↔ Same (step p z) w j := by
  obtain ⟨i,_ | t⟩ := p <;> rfl

/-- Only the centre and its two neighbours can be changed. -/
theorem outside (h : 2 ≤ n) (ha : Within A) (z : Point n) (p : Term n)
    (j : Fin n) (far : ¬ Near p.1 j) : equalCell ((law A h).move p z) z j := by
  have hs (k : Fin n) (hk : Near j k) : Same (step p z) z k := by
    exact remote z p k (by intro e; subst k; exact far (nearby.mp hk))
  refine ⟨(same_step h _ _ _ _).mpr (hs _ (Or.inl rfl)),?_⟩
  rw [at_site,ha _ _ _ hs]
  simp

/-- Within that neighbourhood the result depends on at most five
consecutive cells. This is a causal support statement about a permutation. -/
theorem radius_two (h : 2 ≤ n) (ha : Within A) (z w : Point n) (p : Term n)
    (he : ∀ j, Near p.1 j → ∀ k, Near j k → equalCell z w k)
    (j : Fin n) (hj : Near p.1 j) :
    equalCell ((law A h).move p z) ((law A h).move p w) j := by
  have H (k : Fin n) (hk : Near p.1 k) := (he _ (Or.inl rfl) k hk).1.1
  have hg := sensor z.1 w.1 p.1 (H _ (Or.inr (Or.inl rfl))) (H _ (Or.inr (Or.inr rfl)))
  have hs (k : Fin n) (hk : Near j k) := acts_here z w p k (he j hj k hk).1 hg
  constructor
  · have t := hs j (Or.inl rfl)
    obtain ⟨i,_ | b⟩ := p <;> exact t
  · rw [at_site,at_site,(he j hj j (Or.inl rfl)).2,ha z w j (fun k hk => (he j hj k hk).1),
        ha _ _ _ hs]

/-- Exact flag term for the ordinary wiring. The sensor only reads two
neighbour flags. On an enabled cell the mark is toggled by that lamp. -/
theorem flag_term (h : 2 ≤ n) (a : Mask n) (u : Data n) (m : Mask n) (i : Fin n) :
    (law plain h).move (i,none) (a,u,m) =
      (link i a,u,fun j => m j ^^ (decide (j = i) && gate a i && u.1.1 i)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  rw [at_site]
  by_cases e : gate a i = true
  · have t := congrFun (congrArg Report.mark (contact i a (world u))) j
    simp only [plain,step,link,e,if_true,← t,toggle]
    simp [world]
  · simp [step,link,e]

def delta (a : Bool) (t : Bool × Bool) : Bool :=
  if t.1 then true else if t.2 then false else a

theorem data_term (h : 2 ≤ n) (a : Mask n) (u : Data n) (m : Mask n) (i : Fin n)
    (t : Bool × Bool) :
    (law plain h).move (i,some t) (a,u,m) =
      (a,change i t u,fun j => m j ^^ (decide (j = i) && delta (a i) t)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  rw [at_site]
  obtain ⟨b,c⟩ := t
  by_cases e : j = i
  · subst j
    cases b <;> cases c <;>
      simp [step,plain,world,change,see,ink,delta,StillGround.flip]
    cases a i <;> cases u.1.1 i <;> cases u.2.1 i <;> cases u.2.2 i <;> rfl
  · cases b <;> cases c <;> simp [step,plain,world,change,see,StillGround.flip,e]

end ClockNetwork.Resident.Ring
