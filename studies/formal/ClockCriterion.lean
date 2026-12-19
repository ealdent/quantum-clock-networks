import Formal.ClockObstruction

/-!
Complete classification for n at least four. The test inspects
neighbors only. Both failures have short indistinguishable histories,
even when a decoder is allowed to inspect all sites at once.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Circle Hands

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {i j k : ZMod n} {p : ZMod n → Bool}

def Universal (p : ZMod n → Bool) :=
  ∀ t x, Valid (run (parity (graph n)) p) t x → ∀ i j, sees x j i → certain p (sent x) i j

theorem zeros_forbid (h : Universal p) (a : (graph n).Adj i j) (u : p i = false)
    (v : p j = false) : False := by
  obtain ⟨x,e,s,_⟩ := double (run (parity (graph n)) p) a
  exact (h i x e i j s).2 ⟨j,_,alternative e s u v,identical e s u v,(sees_root s _).mpr rfl⟩

theorem ones_forbid (h : Universal p) (a : (graph n).Adj i j)
    (b : (graph n).Adj j k) (d : i ≠ k) (c : ¬(graph n).Adj i k)
    (u : p i = true) (v : p j = true) (w : p k = true) : False := by
  obtain ⟨x,e,s,_,r⟩ := ones a b d c u v w
  obtain ⟨y,g,_,t,l⟩ := ones b.symm a.symm d.symm (fun f => c f.symm) w v u
  refine (h i x e i j s).2 ⟨k,y,g,?_,t⟩
  funext m
  simp only [r,l,or_comm]

theorem apart (n4 : 3 < n) (a : (graph n).Adj i j)
    (b : (graph n).Adj i k) (d : j ≠ k) : ¬ (graph n).Adj j k := by
  have g : (3:ZMod n) ≠ 0 := by
    have l := ZMod.val_natCast_of_lt n4
    push_cast at l
    intro h; rw [h] at l; simp at l
  have z (x : ZMod n) : ¬(graph n).Adj (x-1) (x+1) := by
    rintro (h|h)
    · apply g; linear_combination h
    rw [sub_add_cancel] at h
    exact next_ne _ h.symm
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · contradiction
  · exact z _
  · exact fun m => z _ m.symm
  contradiction

theorem universal_iff (n4 : 3 < n) : Universal p ↔ Probe p := by
  constructor
  · intro h i j a e
    have u : p i = true := by
      cases s : p i
      · exact (zeros_forbid h a s (e.symm.trans s)).elim
      rfl
    refine ⟨u,fun k b r => ?_⟩
    by_contra d
    exact ones_forbid h b.symm a d (apart n4 b a d) (r.symm.trans u) u (e.symm.trans u)
  exact fun c _ _ v i j => (perfect c v i j).mpr

end ClockNetwork.Records
