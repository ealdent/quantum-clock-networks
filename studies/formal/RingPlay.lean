import Formal.RingJoin

/-!
A normalized subtree has an arbitrary starting effect and score.
This lets us prove the operational reduction by induction on a finite
measurement, before specializing the root to the identity.
-/
noncomputable section
namespace RingPlay
open RingObservation RingAffine RingGap RingGram RingForest RingCosine RingJoin

variable {I E K J : Type} [Fintype I] [Fintype E] [DecidableEq E] [Fintype J] [Fintype K]
    {e : Basis E J K} {R : RingHaar.Ring E}

structure Plan (e : Basis E J K) (R : RingHaar.Ring E) (M : States E K) (x : ℝ) where
  V : Type
  T : History V
  H : V → States E K
  s : V → ℝ
  o : V
  process : Process T H
  average : T.Fair s
  last : ∀ i, T.terminal i → ∃ (v : Rows E K) (U : Report E),
    H i = rank v ∧ s i = physical R (signal e v) U (base E K)
  start : H o = M
  result : s o = x

def stop : History Unit where
  next _ _ := False
  height _ := 0
  shorter _ _ h := False.elim h
  Fair _ := True
  constant _ := trivial
  sub _ _ := trivial
  mul _ _ _ := trivial
  select _ _ h := False.elim h.choose_spec

def single [Nonempty E] (e : Basis E J K) (R : RingHaar.Ring E) (v : Rows E K) (U : Report E)
    (ok : ∀ i, BlockOK (rank v i)) :
    Plan e R (rank v) (physical R (signal e v) U (base E K)) where
  V := Unit
  T := stop
  H _ := rank v
  s _ := physical R (signal e v) U (base E K)
  o := ()
  process := ⟨fun _ => ok,fun _ => ⟨Classical.arbitrary E,fun _ h => False.elim h⟩,
    fun _ _ => trivial,fun _ _ => trivial⟩
  average := trivial
  last _ _ := ⟨v,U,rfl,rfl⟩
  start := rfl
  result := rfl

def graft {M : States E K} {x : ℝ} {N : I → States E K} {y : I → ℝ}
    (D : ∀ i, Plan e R (N i) (y i)) {p : I → ℝ} (pos : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (ok : ∀ j, BlockOK (M j))
    (locality : ∃ a, ∀ i, Change a M (N i))
    (avg : ∀ j, (∑ i, p i • N i j) = M j)
    (law : (∑ i, p i * y i) = x) : Plan e R M x where
  V := World (fun i => (D i).V)
  T := join (fun i => (D i).T) (fun i => (D i).o) pos mass
  H := attach M (fun i => (D i).H)
  s := attach x (fun i => (D i).s)
  o := none
  process := by
    apply RingJoin.process _ _ pos mass _ _ (fun i => (D i).process) ok
    · simpa only [Plan.start] using locality
    · simpa only [Plan.start] using avg
  average := by
    refine ⟨?_,fun i => (D i).average⟩
    change (∑ i, p i * (D i).s (D i).o) = x
    simpa only [Plan.result] using law
  last := by
    rintro (_|⟨i,v⟩) h
    · exact False.elim (root_live _ _ pos mass h)
    · exact (D i).last v (fun hv => by
        obtain ⟨w,hw⟩ := hv
        exact h ⟨_,w,hw,rfl⟩)
  start := rfl
  result := rfl

omit [DecidableEq E] in
theorem trial [DecidableEq K] {x : ℝ} (P : Plan e R (reference E K) x) :
    Trial e R P.T P.H P.s P.o :=
  ⟨P.process,P.start,P.average,P.last⟩

end RingPlay
