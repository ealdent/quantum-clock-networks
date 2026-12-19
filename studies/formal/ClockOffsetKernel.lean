import Formal.ClockOffsetRules

/-!
The common kernel is exactly a copy of the two setting
registers. Each fiber is determined by its single initial
amplitude. All other apparent flag solutions are excluded.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (p : Choice d)

theorem only_line (r : Section d X) (h : Compatible A B p r) :
    r = dot (initialState A B) (r start) • answer A B p := by
  let c := dot (initialState A B) (r start)
  have e : r start = c • signal A B 0 0 := sub_eq_zero.mp (h .initial)
  have a : r onlyA = c • signal A B p.1 0 := by
    have v : r onlyA = first A p.1 (r start) := sub_eq_zero.mp (h .aFirst)
    rw [v,e,map_smul,first_signal,zero_add]
  have b : r onlyB = c • signal A B (-p.2) 0 := by
    have v : r onlyB = second B p.2 (r start) := sub_eq_zero.mp (h .bFirst)
    rw [v,e,map_smul,second_signal,zero_sub]
  have k : r both = c • signal A B (p.1-p.2) 0 := by
    have v : r both = second B p.2 (r onlyA) := sub_eq_zero.mp (h .bSecond)
    rw [v,a,map_smul,second_signal]
  have o : r stored = c • signal A B (p.1-p.2) (p.1-p.2) := by
    have v : r stored = write (offsets A B) (r both) := sub_eq_zero.mp (h .compare)
    rw [v,k,map_smul,read_signal,zero_add]
  change r = c • answer A B p
  funext l
  rcases l with ⟨_|_,_|_,_|_⟩ <;>
    simp only [Pi.smul_apply,answer,valid,lag,record] <;>
    simp <;> first | exact e | exact a | exact b | exact k | exact o |
      exact h .early | exact h .missingA | exact h .missingB

def coefficients (u : Space d X → ℂ) (p : Choice d) :=
  dot (initialState A B) (row u p start) / amp 5

theorem amp_ne : amp 5 ≠ 0 := by
  intro h
  have j := amp_unit (d:=5)
  rw [h] at j;norm_num at j

theorem in_kernel (z : Policy d) : Common A B (encode A B z) := by
  intro q a
  have g : row (encode A B z) q = (amp 5*z q) • answer A B q :=
    funext fun _ => solution ..
  rw [g,scaled,answer_zero A B q a,smul_zero]

theorem full_kernel (u : Space d X → ℂ) :
    Common A B u ↔ u = encode A B (coefficients A B u) := by
  constructor
  · intro h
    funext z
    rcases z with ⟨q,k,v⟩
    change row u q k v = row (encode A B (coefficients A B u)) q k v
    rw [solution,coefficients,mul_div_cancel₀ _ amp_ne]
    exact congrFun (congrFun (only_line A B q _ (h q)) k) v
  intro h
  exact h.symm ▸ in_kernel A B (coefficients A B u)

end ClockNetwork.Offset
