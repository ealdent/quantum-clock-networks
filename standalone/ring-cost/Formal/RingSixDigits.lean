import Formal.RingSixMiss

/-!
A grouping may repeat a sensing digit on different parts of the ring.
We check the set of laboratories that can actually see each digit.
In particular the fourth digit of a two-link grouping is shared by
three laboratories. Copying this digit is a selection of input columns.
-/
noncomputable section
namespace RingSix
open RingGraph RingStation RingWiring RingLocal RingTensor RingGrid RingRouting
open RingBundle RingRows RingSignal RingCode RingPort
open scoped Fin.CommRing

abbrev Labs := Z → Site
abbrev Digits := Z → Four

def dest : Mode → Four → List Site
  | .single => ![[.satP,.endA],[.endA,.satQ],[.endC,.satP],[.satQ,.endC]]
  | .double => ![[.satP,.endA],[.endC,.satQ],[.endA,.endC],[.satQ,.hubB,.satP]]

def reads (m : Mode) (p : Site) (x y u v : Four) :=
  ∀ d, p ∈ dest m d → digit x y d = digit u v d

theorem single_reads (p : Site) (x y u v) : reads .single p x y u v ↔ accessOne p x y u v := by
  cases p <;> simp [reads,Four,Fin.forall_fin_succ,dest,digit,accessOne,visible,touches]

theorem double_reads (p : Site) (x y u v) : reads .double p x y u v ↔ accessTwo p x y u v := by
  cases p <;> simp [reads,Four,Fin.forall_fin_succ,dest,digit,accessTwo,visible,touches]

def mapsTo (m : Mode) (a : Labs) (b : Digits) :=
  (∀ i, a i ∈ used m) ∧ ∀ (p : Site) (d : Four), p ∈ dest m d ↔
    ∃ i, b i = d ∧ (a i = p ∨ a (i+1) = p)

local instance : Fintype Site :=
  ⟨{.endA,.endC,.hubB,.satP,.satQ},by intro i; cases i <;> decide⟩

instance (m : Mode) (a : Labs) (b : Digits) : Decidable (mapsTo m a b) := by
  unfold mapsTo; infer_instance

variable {m : Mode} {a : Labs} {b : Digits} {E : Type} {R : RingHaar.Ring E}
    {s : Z ≃ E} {X : Links E J} {w : Wiring}

def mapsTo.group (h : mapsTo m a b) (s : Z ≃ E) (i : E) : RingBundle.Active m :=
  ⟨a (s.symm i),h.1 _⟩

theorem mapsTo.onto (h : mapsTo m a b) (e : Z ≃ E) : Function.Surjective (b ∘ e.symm) := by
  intro d
  obtain ⟨p,hp⟩ : ∃ p, p ∈ dest m d := by
    have u : dest m d ≠ [] := by cases m <;> fin_cases d <;> decide
    exact List.exists_mem_of_ne_nil _ u
  obtain ⟨i,r,_⟩ := (h.2 p d).mp hp
  exact ⟨e i,by simp [r]⟩

theorem Naming.sight (q : Naming R s) (a : Labs) (i : Z) (p : Site) :
    touches p (route R (a ∘ s.symm) (q.edge i)) ↔ a i = p ∨ a (i+1) = p := by
  unfold route touches
  rcases q.path i with h|h <;> obtain ⟨u,v⟩ := Prod.mk.inj h <;>
    rw [v,u] <;> simp [or_comm]

theorem mapsTo.sees (h : mapsTo m a b) (q : Naming R s) (p : Site) (x y u v : Four) :
    See p (route R (a ∘ s.symm)) (fun i => digit x y (b (q.edge.symm i)))
      (fun i => digit u v (b (q.edge.symm i))) ↔ reads m p x y u v := by
  constructor
  · intro z d t
    obtain ⟨i,rfl,g⟩ := (h.2 p d).mp t
    simpa using z (q.edge i) ((q.sight a i p).mpr g)
  intro z i
  obtain ⟨i,rfl⟩ := q.edge.surjective i
  simp only [q.sight,Equiv.symm_apply_apply]
  exact fun t => z _ ((h.2 p _).mpr ⟨i,rfl,t⟩)

theorem Placed.ends (c : Placed R X w) (a : Labs) (i : J) :
    unordered (assist X (a ∘ c.site.symm) (c.idx i)) (a (w i).1) (a (w i).2) := by
  simpa only [assist,Function.comp_apply,Equiv.symm_apply_apply] using
    (c.join i).map (a ∘ c.site.symm)

end RingSix
