import Formal.ClockMonitorLocal

/-!
Insert an arbitrary pointer-reference vector at one
choice, flag word and bank offset. This need not be
a history. The observer acts on the inserted vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (L : Model d X Y) (M : Test d Y) (r : Y → ℂ)
variable (p : Choice d) (l : Flags) (s j : ZMod d)
variable (w v : View d Y → ℂ)

def put (w : View d Y → ℂ) (t : Lab d X Y) :=
  if t.1.1=p ∧ t.1.2.1=l then
    (offsets L.A L.B).vec s t.1.2.2.1 * w (t.1.2.2.2,t.2) else 0

abbrev sect (u : Lab d X Y → ℂ) (y : Y) (p : Choice d) (l : Flags) :=
  row (fun x => u (x,y)) p l

theorem put_section (q : Choice d) (a : Flags) (y : Y) :
    sect (put L p l s w) y q a =
      if q=p ∧ a=l then attach ((offsets L.A L.B).vec s) (fun i => w (i,y)) else 0 := by
  funext z
  simp only [sect,row,put]
  split <;> rfl

theorem at_site (t : Site d X) :
    Apparatus.slice split (put L p l s w) t =
      if t.1=p ∧ t.2.1=l then (offsets L.A L.B).vec s t.2.2 • w else 0 := by
  funext z
  simp only [Apparatus.slice,split,Equiv.coe_fn_mk,put]
  split <;> rfl

theorem put_watch : watch M X (put L p l s w) = put L p l s (M l.2.2 w) := by
  funext t
  rcases t with ⟨⟨q,a,z,k⟩,y⟩
  change Apparatus.slice split (watch M X (put L p l s w)) (q,a,z) (k,y) =
    Apparatus.slice split (put L p l s (M l.2.2 w)) (q,a,z) (k,y)
  rw [watch,inside,at_site,at_site]
  by_cases h : q=p ∧ a=l
  · obtain ⟨rfl,rfl⟩ := h
    simp only [and_self,if_true,map_smul]
  simp [h]

theorem put_inner : dot (put L p l s w) (put L p l s v) = dot w v := by
  rw [Apparatus.split_dot split,Fintype.sum_prod_type,sum_eq_single p]
  · rw [Fintype.sum_prod_type,sum_eq_single l]
    · simp only [at_site,and_self,if_true,Selection.dot_scale_l,Selection.dot_scale_r,
        ← mul_assoc,← sum_mul]
      have h := (offsets L.A L.B).orth s s
      rw [if_pos rfl] at h
      simpa only [dot,mul_comm] using (congrArg (fun x => x * dot w v) h).trans (one_mul _)
    · exact fun a _ x => by simp [at_site,x,dot]
    simp
  · exact fun q _ x => by simp [at_site,x,dot]
  simp

theorem put_mass : weight (put L p l s w) = weight w := by
  apply Complex.ofReal_injective
  rw [← dot_self,put_inner,dot_self]

end ClockNetwork.Monitor
