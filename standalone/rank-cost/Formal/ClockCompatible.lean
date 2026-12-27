import Formal.ClockWallStats

/-!
Control using precisely the unshifted local Hamiltonian. When the
colors close around the ring, there are empty ground states and even
fully cyclic ones. Every ranked word at zero cost is blank.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable {B : Type} {f : Policy (graph n) B} {a : Paint n q}

theorem price_nn (f : Policy (graph n) B) (z : Space n q B) : 0 ≤ price f z :=
  add_nonneg (Nat.cast_nonneg _) (faults_nn f _)

omit [Fact (2 < n)] in
theorem slide_blocked {b : Paint n q} (e : walls a = ∅) (i : ZMod n) :
    ¬ (Slide i a b ∨ Slide i b a) := by
  rintro (s|s)
  · exact (notMem_empty _ (e ▸ mem_walls.mpr s.old))
  exact (notMem_empty _ (e ▸ mem_walls.mpr s.new))

theorem ranked_blank {z : Space n q B} (e : price f z = 0) (v : Ranked z.2) :
    z.2 = blank (graph n) B := by
  obtain ⟨u,w⟩ := (add_eq_zero_iff_of_nonneg (Nat.cast_nonneg _) (faults_nn f z)).mp e
  have a : walls z.1 = ∅ := card_eq_zero.mp (by exact_mod_cast u)
  have d := (local_tests f z).mp w
  obtain ⟨r,s⟩ := v
  by_cases ne : (active z.2).Nonempty
  · obtain ⟨i,on,low⟩ := exists_min_image _ r ne
    have h := (d i).2.2.2 (mem_active.mp on)
    rw [limitAt,← mem_walls,a,if_neg (notMem_empty i)] at h
    obtain ⟨j,p,_⟩ := h
    have q : sent z.2 j ≠ none := fun o => p (((d i).2.1 j p).trans o)
    exact ((low j (mem_active.mpr (mt (sent_none ..).mpr q))).not_gt (s i j p)).elim
  funext i
  exact inactive.mp (fun m => ne ⟨i,m⟩)

theorem cannot_start (f : Policy (graph n) B) (e : walls a = ∅) (z : Space n q B) :
    ¬Bond f (a,blank (graph n) B) z := by
  rintro (⟨_,i,⟨m,g⟩|w⟩|⟨_,i,t,_⟩)
  · rw [← m.2,limitAt,← mem_walls,e,if_neg (notMem_empty i)] at g
    obtain ⟨j,m,_⟩ := g
    exact ((sees_write ..).mp m).2 rfl
  · exact w.1.on rfl
  exact slide_blocked e i t

def cycleWord (n : ℕ) [NeZero n] [Fact (2 < n)] : Word (graph n) Unit :=
  fun i => some (⟨fun j => if j = i-1 then some () else none,
    fun _ p => if_neg fun h => p (Or.inl h)⟩,())

theorem loop_slot (i j : ZMod n) : sees (cycleWord n) i j ↔ j = i-1 := by
  simp [sees,slot,cycleWord]

theorem loop_cost (e : walls a = ∅) : price (fixed (graph n)) (a,cycleWord n) = 0 := by
  rw [price,e,card_empty,Nat.cast_zero,zero_add,local_tests]
  intro i
  refine ⟨fun _ _ _ => rfl,fun j h => ?_,fun j t _ _ => ?_,fun _ => ?_⟩
  · rw [loop_slot] at h
    simp [slot,sent,cycleWord,h]
  · rw [loop_slot,loop_slot,eq_sub_iff_add_eq (a:=i),eq_comm (a:=i+1)]
    rcases t with rfl|rfl <;> simp [diff,(diff i).symm]
  rw [limitAt,← mem_walls,e,if_neg (notMem_empty i)]
  simp only [loop_slot]
  exact ⟨i-1,rfl,fun _ h => h⟩

theorem cannot_stop (e : walls a = ∅) (z : Space n q Unit) :
    ¬Bond (fixed (graph n)) (a,cycleWord n) z := by
  rintro (⟨_,i,w|w⟩|⟨_,i,t,_⟩)
  · have d := w.1.1.1
    simp [cycleWord] at d
  · exact ((loop_slot (i+1) i).mpr (add_sub_cancel_right _ _).symm) (w.1.unseen _)
  exact slide_blocked e i t

variable [Fintype B] [NeZero q]

def ket (z : Space n q B) (y : Space n q B) : ℂ := if y = z then 1 else 0

theorem isolated (z : Space n q B) (p : price f z = 0) (h : ∀ y, ¬Bond f z y) :
    weight (ket z) = 1 ∧ H f (ket z) = 0 := by
  refine ⟨by simp [weight,ket,apply_ite Complex.normSq],?_⟩
  apply Laplacian.stationary _ _ (price_nn f)
  refine (Laplacian.zero _ _ (price_nn f) _).mpr ⟨?_,?_⟩
  · intro y k; exact if_neg (by rintro rfl; exact k p)
  intro y w m
  rw [ket,ket,if_neg (by rintro rfl; exact h w m),if_neg (by rintro rfl; exact h y m.symm)]

omit [Fintype B] in
theorem closes (u : (n:ZMod q) = 0) (c : ZMod q) :
    let F := fixed (graph n)
    let z := origin 0 c Unit
    let y := (texture (0:ZMod n) c,cycleWord n)
    z ≠ y ∧ H F (ket z) = 0 ∧ H F (ket y) = 0 ∧ ¬Ranked y.2 := by
  have k := uniform 0 c u
  have p := loop_cost k
  have d : blank (graph n) Unit ≠ cycleWord n := fun e => by
    have w := congrFun e 0; simp [blank,cycleWord] at w
  refine ⟨fun e => d (congrArg Prod.snd e),?_,(isolated _ p (cannot_stop k)).2,
    fun h => d (ranked_blank p h).symm⟩
  apply (isolated _ _ (cannot_start _ k)).2
  simp [price,k,faults,passesAt,sees,slot,blank]

end ClockNetwork.Wall
