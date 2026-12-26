import Formal.ClockMonitorMenu

/-!
Replace any reference-assisted readout by a diagonal
one with the same table. This preserves the statistics
on every sharp history under the stated access rule.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (f : ZMod d → Bool → ZMod d → ℝ) (b : ℝ) (see : Bool)
variable (L : Model d X Y) (G : Operator (X × X)) (free : L.free = Witness.joined G 0)
variable (r : Y → ℂ) (h : weight r = 1) (z : 0 ≤ b)
variable (a : feasible f b see)

include a in
theorem menu_normal : measurement (menu f Y) := by
  refine ⟨fun i => meter_effect _ (a.1 i),fun c => ?_⟩
  rw [congrFun (menu_sum (Y:=Y) f univ) c]
  apply LinearMap.ext
  intro u
  funext t
  rw [meter,paint_at,mix,a.2.1,Complex.ofReal_one,one_mul,Module.End.one_apply]

include a free in
theorem all_events : protectedAll L (menu f Y) b see := by
  refine ⟨menu_normal f b see a,?_,fun α β _ _ S => ?_⟩
  · rcases a.2.2.1 with t|t
    · exact Or.inl t
    right
    intro i
    simp only [menu,meter,t]
  rw [menu_sum]
  exact sufficient _ _ (a.2.2.2 S) L G free α β

include h in
theorem from_menu : responseTable (menu f Y) r = f :=
  funext fun i => read_table r h (f i)

include free z h in
theorem exactly :
    (∃ N, protectedAll L N b see ∧ responseTable N r = f) ↔ feasible f b see := by
  constructor
  · rintro ⟨N,g,rfl⟩
    exact feasible_of b see L N r h z g
  intro g
  exact ⟨_,all_events f b see L G free g,from_menu f r h⟩

variable (N : ZMod d → Test d Y)
theorem same_law (i : ZMod d) (p : Choice d) (t : responseTable N r = f) (h : weight r = 1) :
    outcome L (watch (menu f Y i) X) r p = outcome L (watch (N i) X) r p := by
  have g : chance (menu f Y i) r = chance (N i) r :=
    congrFun ((from_menu f r h).trans t.symm) i
  rw [response,response,g]

end ClockNetwork.Monitor
