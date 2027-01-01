import SplitOrbit

/-! # Every noncentral field in a potential word occurs at most once -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {κ : Type} {n : ℕ} {x y : Site n} {l m : List (Addr n κ)}

def central (x : Site n) (l : List (Addr n κ)) := ∀ a ∈ l, a.1 = x
def inside (x : Site n) (l : List (Addr n κ)) := ∀ a ∈ l, Close x a.1
def cold (l : List (Addr n κ)) := ∀ a ∈ l, a.2.2 = false

def many (y : Site n) (l : List (Addr n κ)) := (l.filter fun a => decide (a.1 = y)).length

def once (x : Site n) (l : List (Addr n κ)) := ∀ y, y ≠ x → many y l ≤ 1

structure Zone (x : Site n) (R : Site n → Prop) (l : List (Addr n κ)) : Prop where
  q : cold l
  few : once x l
  region : ∀ a ∈ l, R a.1

abbrev Frozen (x : Site n) (l : List (Addr n κ)) := Zone x (· = x) l
abbrev Potential (x : Site n) (l : List (Addr n κ)) := Zone x (Close x) l
abbrev Layer (r : ℕ) (x : Site n) (l : List (Addr n κ)) := Zone x (RingAt r x) l

def ApartPair (l : List (Addr n κ)) :=
  ∃ a b : Addr n κ, l = [a,b] ∧ a.2.2 = true ∧ b.2.2 = false ∧ Far a.1 b.1

theorem many_append (y : Site n) (l m : List (Addr n κ)) :
    many y (l++m) = many y l + many y m := by simp [many]

theorem many_zero (h : ∀ a ∈ l, a.1 ≠ y) : many y l = 0 := by
  simpa [many,List.filter_eq_nil_iff] using h

theorem many_hit {a : Addr n κ} (h : a ∈ l) : 1 ≤ many a.1 l := by
  have hh : a ∈ l.filter (fun b => decide (b.1 = a.1)) := List.mem_filter.mpr ⟨h,by simp⟩
  exact List.length_pos_of_mem hh

theorem many_cut (h : many y l ≤ 1) {a : Addr n κ} (ha : a ∈ l) (he : a.1 = y) :
    ∃ r, (a,r) ∈ cuts l ∧ ∀ b ∈ r, b.1 ≠ y := by
  obtain ⟨p,s,rfl⟩ := List.append_of_mem ha
  refine ⟨p++s,cut_iff.mpr ⟨p,s,rfl,rfl⟩,?_⟩
  rw [many_append,show many y (a::s) = many y s + 1 by simp [many,he]] at h
  intro b hb hbe
  have hm := many_hit hb
  rw [hbe,many_append] at hm
  omega

theorem central.join (hl : central x l) (hm : central x m) : central x (l++m) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hm a)

theorem central.inside (h : central x l) : inside x l :=
  fun a ha => by rw [h a ha]; exact close_self x

namespace Zone
variable {R S T : Site n → Prop}

theorem empty (x : Site n) (R : Site n → Prop) : Zone x R ([] : List (Addr n κ)) :=
  ⟨by simp [cold],by simp [once,many],by simp⟩

theorem unit {a : Addr n κ} (h : a.2.2 = false) (hr : R a.1) : Zone x R [a] := by
  refine ⟨by simp [cold,h],?_,by simpa using hr⟩
  intro y _
  unfold many
  exact (List.length_filter_le _ _).trans le_rfl

theorem mono (h : Zone x R l) (hr : ∀ y, R y → S y) : Zone x S l :=
  ⟨h.q,h.few,fun a ha => hr _ (h.region a ha)⟩

theorem join (hl : Zone x R l) (hm : Zone x S m) (hr : ∀ y, R y → T y)
    (hs : ∀ y, S y → T y) (he : ∀ y, R y → S y → y = x) : Zone x T (l++m) := by
  refine ⟨fun a ha => (List.mem_append.mp ha).elim (hl.q a) (hm.q a),?_,
    fun a ha => (List.mem_append.mp ha).elim (fun e => hr _ (hl.region a e))
      (fun e => hs _ (hm.region a e))⟩
  intro y hy
  rw [many_append]
  by_cases h : R y
  · have H : ∀ a ∈ m, a.1 ≠ y := fun a ha e => hy (he y h (e ▸ hm.region a ha))
    rw [many_zero H,add_zero]
    exact hl.few y hy
  · have H : ∀ a ∈ l, a.1 ≠ y := fun a ha e => h (e ▸ hl.region a ha)
    rw [many_zero H,zero_add]
    exact hm.few y hy

theorem base_left (hl : Frozen x l) (hm : Zone x R m) (h : R x) : Zone x R (l++m) :=
  hl.join hm (fun _ he => he.symm ▸ h) (fun _ => id) (fun _ e _ => e)

theorem layers (hn : 20 ≤ n) (hl : Layer 1 x l) (hm : Layer 2 x m) : Potential x (l++m) :=
  hl.join hm (fun _ => ring_close (by decide)) (fun _ => ring_close (by decide))
    (fun _ => different hn)

end Zone

#print axioms many_append
#print axioms many_zero
#print axioms many_hit
#print axioms many_cut
#print axioms central.join
#print axioms central.inside
#print axioms Zone.empty
#print axioms Zone.unit
#print axioms Zone.mono
#print axioms Zone.join
#print axioms Zone.base_left
#print axioms Zone.layers

end ADM.Split
