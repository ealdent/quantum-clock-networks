import Formal.ClockResidentOrder

/-!
A stronger reconstruction. Give the resident the unordered family of
possible reports and which source assignments yield each one. Do not
supply adjacency or an evolution rule. The covers of recoverability
recover exactly the enabled local contacts, with the richer end identified.
-/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset

variable {n : ℕ} {a b : Mask n}

/-- Forget the literal flag labels. Keep the set of possible raw
notebook words in each group. No identification of lamps is supplied. -/
def shadow (a : Mask n) : Set (Cube (Fin n) × Cube (Fin n) × Cube (Fin n)) :=
  Set.range fun w => ((see a w).left, (see a w).right, (see a w).mark)

theorem support (a l r m : Mask n) :
    (l,r,m) ∈ shadow a ↔ ∀ i, a i = false → m i = (l i ^^ r i) := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨rfl,h'⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
    intro i e
    simp [see,ink,e]
  · intro h
    refine ⟨⟨fun i => (l i ^^ r i) ^^ m i,l,r⟩,Prod.ext rfl (Prod.ext rfl ?_)⟩
    funext i
    cases e : a i with
    | false => simp [see,ink,e,h i e]
    | true =>
      simp only [see,ink,e]
      cases l i <;> cases r i <;> cases m i <;> rfl

/-- In the parity model, the information comparison can be recovered
from supports alone. Inferring physical continuity still needs the model. -/
theorem observable : Recover a b ↔ shadow a ⊆ shadow b := by
  rw [recover_iff]
  constructor
  · rintro ab ⟨l,r,m⟩ h
    rw [support] at h ⊢
    intro i hi
    apply h
    cases e : a i with
    | false => rfl
    | true => have := ab i e; simp [hi] at this
  · intro h i hi
    let z : Mask n := fun _ => false
    have w : (z,z,a) ∈ shadow a := (support _ _ _ _).mpr (by intro j e; simp [z,e])
    have t := (support _ _ _ _).mp (h w) i
    cases e : b i with
    | false => specialize t e; simp [hi,z] at t
    | true => rfl

/-- No third possible flag pattern lies strictly in between. -/
def Cover (a b : Mask n) :=
  (Recover a b ∧ ¬ Recover b a) ∧
  ∀ c : Mask n, Good c → Recover a c → Recover c b → c = a ∨ c = b

theorem sub_equal {a b : Mask n} (ab : sub a b) (ba : sub b a) : a = b := by
  funext j
  exact Bool.eq_iff_iff.mpr ⟨ab j,ba j⟩

theorem no_between {i : Fin n} (gain : More a i) : Cover a (link i a) := by
  refine ⟨gain, ?_⟩
  intro c _ u v
  obtain ⟨g,hi⟩ := (compare _ _).2.mp gain
  rw [recover_iff] at u v
  rw [link, if_pos g] at v ⊢
  have same (j : Fin n) (hj : j ≠ i) : c j = a j :=
    Bool.eq_iff_iff.mpr ⟨fun e => by simpa [StillGround.flip,hj] using v j e, u j⟩
  by_cases ci : c i = true
  · right
    funext j
    by_cases e : j = i
    · subst j
      simp [ci,hi,StillGround.flip]
    · simp [same j e,StillGround.flip,e]
  · left
    funext j
    by_cases e : j = i
    · subst j
      simpa [hi] using ci
    · exact same j e

/-- Any strict inclusion of legal supports can be factored by one
enabled contact. A single twist rules out independent islands of data. -/
theorem boundary [NeZero n] (h : 2 ≤ n) (ha : Good a) (hb : Good b)
    (ab : sub a b) (ba : ¬ sub b a) :
    ∃ i, gate a i = true ∧ a i = false ∧ b i = true := by
  obtain ⟨k,hk⟩ := card_eq_one.mp ha
  obtain ⟨l,hl⟩ := card_eq_one.mp hb
  obtain ⟨u,rfl⟩ := shape hk
  obtain ⟨v,rfl⟩ := shape hl
  unfold sub at ba
  push Not at ba
  obtain ⟨j,p,q⟩ := ba
  cases u <;> cases v
  · have e : l.val ≤ j.val := by simpa [stripe] using p
    have f : j.val < k.val := by simpa [stripe] using q
    have t : (back k).val = k.val-1 := by simp [back, show k.val ≠ 0 by omega]
    exact ⟨back k,(gate_iff h hk _).mpr (Or.inr rfl),
      by simp [stripe,t,show k.val-1 < k.val by omega],
      by simp [stripe,t,show ¬ k.val-1 < l.val by omega]⟩
  · let j : Fin n := ⟨n-1,by omega⟩
    have e : stripe false k.val j = true := by simp [stripe,show ¬ j.val < k.val by unfold j; simp; omega]
    have t := ab _ e
    simp [stripe, show ¬ j.val < l.val by unfold j; simp; omega] at t
  · by_cases z : k.val = 0
    · have t : (back k).val = n-1 := by simp [back,z]
      exact ⟨back k,(gate_iff h hk _).mpr (Or.inr rfl),by simp [stripe,z],
        by simp [stripe,t, show ¬ n-1 < l.val by omega]⟩
    · have e := ab 0 (by simp [stripe, Nat.pos_of_ne_zero z])
      have f : l.val = 0 := by simpa [stripe] using e
      exact ⟨k, stripe_gate h _ k, by simp [stripe], by simp [stripe,f]⟩
  · have e : j.val < l.val := by simpa [stripe] using p
    have f : k.val ≤ j.val := by simpa [stripe] using q
    exact ⟨k, stripe_gate h _ k, by simp [stripe], by simp [stripe,show k.val < l.val by omega]⟩

theorem covers [NeZero n] (h : 2 ≤ n) (ha : Good a) (hb : Good b) :
    Cover a b ↔ ∃ i, More a i ∧ b = link i a := by
  constructor
  · rintro ⟨⟨ab,ba⟩,middle⟩
    rw [recover_iff] at ab ba
    obtain ⟨i,e,f,g⟩ := boundary h ha hb ab ba
    have m := (compare _ _).2.mpr ⟨e,f⟩
    have ok : Good (link i a) := by rw [Good,preserves h]; exact ha
    have next : Recover (link i a) b := by
      rw [recover_iff,link,if_pos e]
      intro j tj
      by_cases ij : j = i
      · subst j
        exact g
      · exact ab j (by simpa [StillGround.flip, ij] using tj)
    refine ⟨i,m,?_⟩
    rcases middle _ ok m.1 next with r|r
    · have t := congrFun r i
      simp [link,e,StillGround.flip,f] at t
    · exact r.symm
  · rintro ⟨i,m,rfl⟩
    exact no_between m

theorem lower [NeZero n] (h : 2 ≤ n) (ha : Good a) (hb : Good b) :
    Cover b a ↔ ∃ i, Less a i ∧ b = link i a := by
  rw [covers h hb ha]
  constructor
  · rintro ⟨i,m,rfl⟩
    exact ⟨i,by rwa [Less,reverse h],(reverse h i b).symm⟩
  · rintro ⟨i,m,rfl⟩
    exact ⟨i,by rwa [More,reverse h],(reverse h i a).symm⟩

theorem consecutive [NeZero n] (h : 2 ≤ n) (ha : Good a) (inside : bad a 0 = false) :
    (∃! p, Good p ∧ Cover p a) ∧ (∃! q, Good q ∧ Cover a q) := by
  obtain ⟨⟨i,hi,ui⟩,⟨j,hj,uj⟩⟩ := identify h a ha inside
  have ok (k) : Good (link k a) := by rw [Good,preserves h]; exact ha
  constructor
  · refine ⟨link i a,⟨ok i,(lower h ha (ok i)).mpr ⟨i,hi,rfl⟩⟩,?_⟩
    rintro p ⟨hp,e⟩
    obtain ⟨k,hk,rfl⟩ := (lower h ha hp).mp e
    rw [ui _ hk]
  · refine ⟨link j a,⟨ok j,no_between hj⟩,?_⟩
    rintro q ⟨hq,e⟩
    obtain ⟨k,hk,rfl⟩ := (covers h ha hq).mp e
    rw [uj _ hk]

/-- All information recoverable from the smaller view fails jointly
to distinguish the two alternatives for the next answer. -/
theorem entire_past {i : Fin n} (m : More a i) (w : World (Fin n)) :
    (∀ p, Recover p a → see p (twin i w) = see p w) ∧
    see (link i a) (twin i w) ≠ see (link i a) w := by
  obtain ⟨x,y,_⟩ := missing m w
  refine ⟨?_, y⟩
  rintro p ⟨d,hd⟩
  rw [← hd, ← hd w, x]

end ClockNetwork.Resident.Ring
