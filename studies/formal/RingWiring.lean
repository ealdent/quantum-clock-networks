import Formal.RingCut
import Formal.RingLocal

/-!
Incidence tables of the grouped experiment. The four named input bits
are in digit order. Every other probe lies in the middle group,
except for the other outer bit c in the two-link case. All unlisted
assistance is also internal. Directions of Bell links are immaterial.
-/
namespace RingWiring
open RingCut RingGraph RingLocal RingTensor
variable {E L : Type*} [Fintype E] [DecidableEq E] [DecidableEq L]
variable {R : RingHaar.Ring E} {X : Links E L}

omit [DecidableEq E] in
theorem orbit (R : RingHaar.Ring E) (x : E) {n : ℕ} (pos : 0 < n)
    (close : R.next^[n] x = x) : Fintype.card E ≤ n := by
  let f (i : Fin n) := R.next^[i.val] x
  have onto : Function.Surjective f := by
    intro a
    obtain ⟨k,rfl⟩ := R.cyclic x a
    induction k with
    | zero => exact ⟨⟨0,pos⟩, rfl⟩
    | succ k ih =>
      obtain ⟨i,e⟩ := ih
      rw [Function.iterate_succ_apply',← e]
      by_cases b : i.val + 1 < n
      · exact ⟨⟨i.val+1,b⟩, Function.iterate_succ_apply' _ _ _⟩
      · refine ⟨⟨0,pos⟩,?_⟩
        change x = R.next (R.next^[i.val] x)
        rw [← Function.iterate_succ_apply' R.next i.val x,show i.val.succ = n by omega,close]
  simpa using Fintype.card_le_of_surjective f onto

omit [DecidableEq E] in
theorem distinct (R : RingHaar.Ring E) (x : E) {n : ℕ} (pos : 0 < n)
    (small : n < Fintype.card E) : x ≠ R.next^[n] x :=
  fun eq => small.not_ge (orbit R x pos eq.symm)

structure FourChain (R : RingHaar.Ring E) (c p a q : E) : Prop where
  cp : R.next c = p
  pa : R.next p = a
  aq : R.next a = q
  n₁ : c ≠ p
  n₂ : c ≠ a
  n₃ : c ≠ q
  n₄ : p ≠ a
  n₅ : p ≠ q
  n₆ : a ≠ q

omit [DecidableEq E] in
theorem chain4 (R : RingHaar.Ring E) (a : E) (size : 4 ≤ Fintype.card E) :
    FourChain R (R.next.symm (R.next.symm a)) (R.next.symm a) a (R.next a) := by
  let c := R.next.symm (R.next.symm a)
  let p := R.next.symm a
  have h₁ : R.next c = p := R.next.apply_symm_apply _
  have h₂ : R.next p = a := R.next.apply_symm_apply _
  have d (x : E) : x ≠ R.next x := distinct R x (n := 1) (by decide) (by omega)
  have e (x : E) : x ≠ R.next (R.next x) := distinct R x (n := 2) (by decide) (by omega)
  have f : c ≠ R.next (R.next (R.next c)) := distinct R c (n := 3) (by decide) (by omega)
  exact ⟨h₁,h₂,rfl,by simpa only [h₁] using d c,by simpa only [h₁,h₂] using e c,
    by simpa only [h₁,h₂] using f,by simpa only [h₂] using d p,
    by simpa only [h₂] using e p,d a⟩

def route (R : RingHaar.Ring E) (g : E → Site) (e : E) := (g e,g (R.next e))
def assist (X : Links E L) (g : E → Site) (i : L) := (g (X i).1,g (X i).2)
def joins (s : Site × Site) (u v : Site) := s = (u,v) ∨ s = (v,u)

/-- P–A–Q is retained, with the rest at the middle laboratory C. -/
structure One (R : RingHaar.Ring E) (X : Links E L) where
  a : E
  b : E
  c : E
  d : E
  link : L
  lab : E → Site
  first : route R lab a = (.satP,.endA)
  second : route R lab b = (.endA,.satQ)
  outerP : route R lab c = (.endC,.satP)
  outerQ : route R lab d = (.satQ,.endC)
  rest : ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → route R lab i = (.endC,.endC)
  bell : joins (assist X lab link) .endA .endC
  extra : ∀ j, j ≠ link → assist X lab j = (.endC,.endC)

/-- P–A–C–Q is retained, with the rest at B. -/
structure Two (R : RingHaar.Ring E) (X : Links E L) where
  a : E
  b : E
  t : E
  d : E
  c : E
  left : L
  right : L
  ne : left ≠ right
  lab : E → Site
  first : route R lab a = (.satP,.endA)
  second : route R lab b = (.endC,.satQ)
  shared : route R lab t = (.endA,.endC)
  outerP : route R lab c = (.hubB,.satP)
  outerQ : route R lab d = (.satQ,.hubB)
  rest : ∀ i, i ≠ a → i ≠ b → i ≠ t → i ≠ d → i ≠ c → route R lab i = (.hubB,.hubB)
  bellA : joins (assist X lab left) .endA .hubB
  bellC : joins (assist X lab right) .endC .hubB
  extra : ∀ j, j ≠ left → j ≠ right → assist X lab j = (.hubB,.hubB)

omit [Fintype E] [DecidableEq E] [DecidableEq L] in
theorem never {a : E} (p : Idle X a) (j : L) : (X j).1 ≠ a ∧ (X j).2 ≠ a :=
  ⟨fun h => p j (Or.inl h),fun h => p j (Or.inr h)⟩

omit [Fintype E] [DecidableEq E] [DecidableEq L] in
theorem away {a : E} {W : Finset E} {l j : L} (exit : Exit X a W l) (h : j ≠ l) :
    (X j).1 ≠ a ∧ (X j).2 ≠ a :=
  ⟨fun e => h (exit.only j (Or.inl e)),fun e => h (exit.only j (Or.inr e))⟩

omit [Fintype E] [DecidableEq E] [DecidableEq L] in
theorem away_idle {a b p : E} {j : L} (idle : Idle X p) (e : across X j a b) : b ≠ p :=
  fun eq => idle j (eq ▸ (RingCut.touches e).2)

omit [Fintype E] [DecidableEq E] [DecidableEq L] in
theorem join {j : L} {a b : E} {g : E → Site} {i k : Site}
    (e : across X j a b) (ha : g a = i) (hb : g b = k) : joins (assist X g j) i k := by
  rcases e with e|e <;> simp [joins,assist,e,ha,hb]

omit [DecidableEq L] in
theorem wire_one (size : 4 ≤ Fintype.card E) (h : OneCut R X) : Nonempty (One R X) := by
  obtain ⟨a,l,hp,hq,ex⟩ := h
  let p := R.next.symm a
  let q := R.next a
  let c := R.next.symm p
  obtain ⟨cp,pa,aq,cp',ca,cq,pa',pq,aq'⟩ :=
    (show FourChain R c p a q from chain4 R a size)
  let g (x) := if x = p then Site.satP else if x = a then .endA else if x = q then .satQ else .endC
  have gp : g p = .satP := by simp [g]
  have ga : g a = .endA := by simp [g,pa'.symm]
  have gq : g q = .satQ := by simp [g,pq.symm,aq'.symm]
  have mid (x) (u : x ≠ p) (v : x ≠ a) (w : x ≠ q) : g x = .endC := by simp [g,u,v,w]
  have next (i) (u : i ≠ c) (v : i ≠ p) (w : i ≠ a) : g (R.next i) = .endC :=
    mid _ (cp ▸ R.next.injective.ne u) (pa ▸ R.next.injective.ne v) (aq ▸ R.next.injective.ne w)
  refine ⟨⟨p,a,c,q,l,g,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact Prod.ext gp ((congrArg g pa).trans ga)
  · exact Prod.ext ga ((congrArg g aq).trans gq)
  · exact Prod.ext (mid _ cp' ca cq) ((congrArg g cp).trans gp)
  · exact Prod.ext gq (next _ cq.symm pq.symm aq'.symm)
  · exact fun i ip ia ic iq => Prod.ext (mid i ip ia iq) (next i ic ip ia)
  · obtain ⟨x,hx,e⟩ := ex.out
    exact join e ga (mid _ (away_idle hp e) (by simpa using hx) (away_idle hq e))
  · intro j hj
    exact Prod.ext (mid _ (never hp j).1 (away ex hj).1 (never hq j).1)
      (mid _ (never hp j).2 (away ex hj).2 (never hq j).2)

omit [DecidableEq L] in
theorem wire_two (h : TwoCut R X) : Nonempty (Two R X) := by
  obtain ⟨size,a,l,k,lk,hp,hq,ex,ey⟩ := h
  let p := R.next.symm a
  let b := R.next a
  let q := R.next b
  let c := R.next.symm p
  obtain ⟨cp,pa,ab,cp',ca,cb,pa',pb,ab'⟩ :=
    (show FourChain R c p a b from chain4 R a (by omega))
  have bq : R.next b = q := rfl
  have pq : p ≠ q := cp ▸ bq ▸ R.next.injective.ne cb
  have aq : a ≠ q := pa ▸ bq ▸ R.next.injective.ne pb
  have bq' : b ≠ q := ab ▸ bq ▸ R.next.injective.ne ab'
  have cq : c ≠ q := by
    have d : c ≠ R.next (R.next (R.next (R.next c))) :=
      distinct R c (n := 4) (by decide) (by omega)
    rw [cp,pa,ab,bq] at d
    exact d
  let g (x) := if x = p then Site.satP else if x = a then .endA else if x = b then .endC
    else if x = q then .satQ else .hubB
  have gp : g p = .satP := by simp [g]
  have ga : g a = .endA := by simp [g,pa'.symm]
  have gb : g b = .endC := by simp [g,pb.symm,ab'.symm]
  have gq : g q = .satQ := by simp [g,pq.symm,aq.symm,bq'.symm]
  have mid (x) (u : x ≠ p) (v : x ≠ a) (w : x ≠ b) (z : x ≠ q) : g x = .hubB :=
    by simp [g,u,v,w,z]
  have next (i) (u : i ≠ c) (v : i ≠ p) (w : i ≠ a) (z : i ≠ b) : g (R.next i) = .hubB :=
    mid _ (cp ▸ R.next.injective.ne u) (pa ▸ R.next.injective.ne v)
      (ab ▸ R.next.injective.ne w) (bq ▸ R.next.injective.ne z)
  refine ⟨⟨p,b,a,q,c,l,k,lk,g,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact Prod.ext gp ((congrArg g pa).trans ga)
  · exact Prod.ext gb ((congrArg g bq).trans gq)
  · exact Prod.ext ga ((congrArg g ab).trans gb)
  · exact Prod.ext (mid _ cp' ca cb cq) ((congrArg g cp).trans gp)
  · exact Prod.ext gq (next _ cq.symm pq.symm aq.symm bq'.symm)
  · exact fun i ip ib ia iq ic => Prod.ext (mid i ip ia ib iq) (next i ic ip ia ib)
  · obtain ⟨x,hx,e⟩ := ex.out
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    exact join e ga (mid _ (away_idle hp e) hx.1 hx.2 (away_idle hq e))
  · obtain ⟨x,hx,e⟩ := ey.out
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    exact join e gb (mid _ (away_idle hp e) hx.1 hx.2 (away_idle hq e))
  · intro j jl jk
    exact Prod.ext (mid _ (never hp j).1 (away ex jl).1 (away ey jk).1 (never hq j).1)
      (mid _ (never hp j).2 (away ex jl).2 (away ey jk).2 (never hq j).2)

omit [DecidableEq L] in
theorem network [Fintype L] {C : Finset E} (size : 4 ≤ Fintype.card E)
    (cov : Covers R C) (conn : Connected X C)
    (low : Fintype.card L < (Fintype.card E + 1)/2) :
    Nonempty (One R X) ∨ Nonempty (Two R X) :=
  (classify size cov conn low).imp (wire_one size) wire_two

end RingWiring
