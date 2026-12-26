import Formal.ClockResidentRegister

/-! Two second notebooks inside a local stationary model. Each cell
stores four bits. One version stores what is visible, the other stores
what both reports have in common. There is no global lookup in a bit
penalty, even on a state with several eligible test sites. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Trace
open StillGround
variable {m n : ℕ}

abbrev Wire (n : ℕ) := Fin n × Bool × Bool

def pack (r : Report (Fin n)) (p : Wire n) :=
  if p.2.1 then (if p.2.2 then r.mark p.1 else r.right p.1)
  else (if p.2.2 then r.left p.1 else r.flag p.1)

def sensed (a : Mask n) (j : Fin n) : Bool := decide (j.val % 2 = 0) && gate a j

def lower (z : Point n) : Report (Fin n) :=
  restrictTo (fun j => if sensed z.1 j then false else z.1 j) (report z)

def logBits (full : Bool) (z : Point n) : Cube (Wire n) :=
  pack (if full then report z else lower z)

theorem reads_here (full : Bool) (z w : Point n) (p : Wire n)
    (h : ∀ j, Near p.1 j → equalCell z w j) :
    logBits full z p = logBits full w p := by
  obtain ⟨⟨a,_,_,l,r⟩,d⟩ := h _ (Or.inl rfl)
  have g := sensor z.1 w.1 p.1 (h _ (Or.inr (Or.inl rfl))).1.1
    (h _ (Or.inr (Or.inr rfl))).1.1
  cases full <;> simp [logBits,lower,pack,restrictTo,sensed,report,a,l,r,d,g]

theorem plain_away (h : 2 ≤ n) (z : Point n) (p : Term n) (j : Fin n) (far : j ≠ p.1) :
    equalCell ((law plain h).move p z) z j := by
  have hs := remote z p j far
  refine ⟨(same_step _ _ _ _ _).mpr hs,?_⟩
  obtain ⟨a,x,_,l,r⟩ := hs
  rw [at_site]
  simp [plain,world,see,a,x,l,r]

theorem local_write (h : 2 ≤ n) (full : Bool) (z : Point n) (r : Cube (Wire n))
    (p : Term n) (w : Wire n) (far : ¬ Near p.1 w.1) :
    (((law plain h).withLog (logBits full)).move p (z,r)).2 w = r w := by
  apply Law.no_write
  symm
  apply reads_here
  intro j hj
  exact plain_away h z p j (by intro e; subst j; exact far (nearby.mp hj))

theorem located (e : Edge m) (t : Bool) (j : Fin (2*m)) :
    sensed (endAt e t).val j = true ↔ j = site e.2 := by
  obtain ⟨k,b,rfl⟩ := placed j
  cases b
  · change (decide ((2*k.val+0)%2 = 0) && gate (endAt e t).val (site k)) = true ↔ _
    rw [Bool.and_eq_true,enabled,site,unique_place]
    simp
  · have h : (place k true).val % 2 ≠ 0 := by simp [place]
    simp [sensed,h,Ne.symm (idle_odd e.2 k)]

variable [NeZero m]

theorem cell_copy (e : Edge m) (u : Input m) (t : Bool) :
    lower (entry e u t) = poorer (entry e u t) := by
  unfold lower poorer
  congr 1
  funext j
  have h : port (endAt e t).val = site e.2 := on_pair e t
  simp [entry,row,located,h]

theorem common_signal :
    2 * plusMass (tag (logBits (n := 2*m) false)) =
      (1+q) * mass (tag (logBits (n := 2*m) false)) := by
  apply (survives_iff _).mpr
  intro e u
  simp only [logBits,Bool.false_eq_true,if_false,cell_copy,one_copy e u]

theorem present_signal :
    2 * plusMass (tag (logBits (n := 2*m) true)) = mass (tag (logBits (n := 2*m) true)) := by
  apply loses
  intro e u h
  have t := congrFun h (site e.2,false,false)
  simp [logBits,pack,entry,row,report,ends,StillGround.flip] at t

theorem joined (full : Bool) (h : 2 ≤ 2*m)
    (F : Point (2*m) × Cube (Wire (2*m)) → ℂ) :
    ((law plain h).withLog (logBits full)).energy F = 0 ↔
    ∃ c : ℂ, ∀ z r, F (z,r) = if logBits full z = r then ray plain c z else 0 := by
  rw [Law.energy_zero,Law.factor]
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨c,rfl⟩ := (ground plain h f).mp ((Law.energy_zero _ _).mpr hf)
    exact ⟨c,fun _ _ => rfl⟩
  · rintro ⟨c,hc⟩
    exact ⟨ray plain c,((law plain h).kernel _).mp (stationary plain h c),
      funext fun z => hc z.1 z.2⟩

end ClockNetwork.Resident.Ring.Trace
