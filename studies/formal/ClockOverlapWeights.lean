import Formal.ClockOverlapSites

/-! Count the labels of the physical interactions. On six cells
each of the two neighbours occurs exactly once, even though the
operator was specified on the full register space. -/
noncomputable section
namespace ClockNetwork.Overlap.Network.Six
open Finset Classical Resident
open Pair (Row)
open Resident.Ring (Legal Mask coords turn ahead back)
open Resident.Ring.Panel (shift)
open RingPair (instrument Admitted neighbour)

local notation "A" => instrument 6
local notation "T" => RingPair.both (turn (n := 6))
variable {r : Row 6}

theorem active {i j : Fin 6 × Bool} (k : (A).move i r ≠ r) (t : (A).move i r = (A).move j r) :
    i = j := by
  have e (p : Fin 6 × Bool) (a : (A).move p r ≠ r) :
      (A).move p r = RingPair.cross p.1 (neighbour p.1 p.2) r := by
    simp only [instrument,RingPair.bond] at a ⊢
    split <;> simp_all
  have s := (e i k).symm.trans (t.trans (e j (t ▸ k)))
  have u := congrArg (fun x : Row 6 => x.1.flags i.1) s
  have v := congrArg (fun x : Row 6 => x.2.flags (neighbour i.1 i.2)) s
  have p : i.1 = j.1 := by
    by_contra p
    simp [RingPair.cross,Wire.compareCell,StillGround.flip,p] at u
  have q : neighbour i.1 i.2 = neighbour j.1 j.2 := by
    by_contra q
    simp [RingPair.cross,Wire.compareCell,StillGround.flip,q] at v
  rw [p] at q
  have inj : ∀ a : Fin 6, ∀ b c, neighbour a b = neighbour a c → b = c := by decide
  exact Prod.ext p (inj _ _ _ q)

theorem restricted (f : Row 6 → ℂ) (t : Admitted r) :
    (A).H f r = (2 * f r - f (T r) - f ((T).symm r))/2 := by
  have h : 2 ≤ 6 := by decide
  have w := Ring.alternatives h _ t.1
  have k : T r ≠ r := fun a => w.1 (congrArg (fun x : Row 6 => x.1.flags) a)
  have l : (T).symm r ≠ r := fun a => w.2.1 (congrArg (fun x : Row 6 => x.1.flags) a)
  have z : T r ≠ (T).symm r := fun a => w.2.2 (congrArg (fun x : Row 6 => x.1.flags) a)
  have u := RingPair.complete h t
  have v := RingPair.behind h t
  obtain ⟨i,p⟩ := RingPair.present h t u.1 u.2
  obtain ⟨j,q⟩ := RingPair.present h v.1 t v.2
  have b : (A).move j r = (T).symm r := (congrArg ((A).move j) q.symm).trans ((A).twice _ _)
  have d : i ≠ j := fun e => z ((p.symm.trans (by rw [e])).trans b)
  have a : (A).cost r = 0 := (RingPair.cheapest r).mpr t
  rw [Law.H,a,Nat.cast_zero,zero_mul,zero_add,
    ← sum_subset (subset_univ ({i,j} : Finset _)),sum_pair d]
  · simp only [Law.P,p,b]
    ring
  · intro c _ m
    simp only [mem_insert,mem_singleton,not_or] at m
    obtain ⟨x,w'|w'⟩ := RingPair.inside h t c
    · rw [Law.P,w',sub_self,zero_div]
    rcases (RingPair.exactly h t).mp ⟨x,Or.inl w'⟩ with y|y
    · exact (m.1 (active (y.symm ▸ k) (y.trans p.symm))).elim
    · exact (m.2 (active (y.symm ▸ l) (y.trans b.symm))).elim

theorem outside {f : Row 6 → ℂ} (s : Supported f) (k : ¬Admitted r) :
    (A).H f r = 0 := by
  have z (p) : ¬Admitted ((A).move p r) := by
    intro t
    have u := (RingPair.inside (by decide) t p).1
    change Admitted ((A).move p ((A).move p r)) at u
    rw [(A).twice] at u
    exact k u
  simp [Law.H,Law.P,s _ k,fun p => s _ (z p)]

end ClockNetwork.Overlap.Network.Six
