import Formal.ClockResidentTrace

/-! What kind of additional material record can coexist with the
maximum signal? A full copy of the common poorer notebook can. A
faithful copy of the selected flag cannot. Neither argument requires
a prepared register or a copying operation. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Trace
open Finset StillGround
variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

def tag (log : Point (2*m) → R) : Joint m R :=
  fun r z => if log z = r then ray plain 1 z else 0

omit [Fintype R] in
theorem tag_supported (log : Point (2*m) → R) (r : R) : Supported plain (tag log r) := by
  intro z h
  simp [tag,on_support plain 1 z h]

theorem tag_mass (log : Point (2*m) → R) :
    mass (tag log) = Law.mass (ray (plain (n := 2*m)) 1) := by
  unfold mass Law.mass
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (log z)]
  · simp [tag]
  · intro r _ h
    simp [tag,Ne.symm h]
  · simp

def entry (e : Edge m) (u : Input m) (t : Bool) := row plain (endAt e t,u)

def Shared (log : Point (2*m) → R) :=
  ∀ e u, log (entry e u false) = log (entry e u true)

variable [NeZero m]

omit [Fintype R] in
theorem tag_value (log : Point (2*m) → R) (r : R) (e : Edge m) (u : Input m) (t : Bool) :
    amp plain (tag log r) e u t = if log (entry e u t) = r then 1 else 0 := by
  change (if log (entry e u t) = r then amp plain (ray plain 1) e u t else 0) = _
  rw [constant_amp]

theorem tag_visibility (log : Point (2*m) → R) :
    visibility plain (tag log) =
    ∑ e : Edge m, ∑ u : Input m, if log (entry e u false) = log (entry e u true) then 2 else 0 := by
  unfold visibility
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_eq_single (log (entry e u false))]
  · have h : aligned plain e u := faithful _ _ _
    rw [if_pos h,tag_value,tag_value]
    by_cases g : log (entry e u false) = log (entry e u true)
    · simp [g,cross]
    · simp [g,Ne.symm g,cross]
  · intro r _ h
    simp [tag_value,Ne.symm h,cross]
  · simp

theorem survives_iff (log : Point (2*m) → R) :
    2 * plusMass (tag log) = (1+q) * mass (tag log) ↔ Shared log := by
  have score := statistics plain_dark (tag_supported log)
  have eq : mass (tag log) = ∑ _ : Edge m, ∑ _ : Input m, (2:ℝ) := by
    rw [tag_mass,total (on_support plain 1)]
    simp [weight,constant_amp]
    ring
  have gap :
      (2 * plusMass (tag log) = (1+q) * mass (tag log)) ↔
      mass (tag log) - visibility plain (tag log) = 0 := by
    rw [sub_eq_zero]
    constructor
    · intro h
      apply mul_left_cancel₀ q_pos.ne'
      linarith
    · intro h
      rw [← h] at score
      linarith
  rw [gap,eq,tag_visibility]
  let d (e : Edge m) (u : Input m) :=
    2 - if log (entry e u false) = log (entry e u true) then (2:ℝ) else 0
  have hn (e : Edge m) (u : Input m) : 0 ≤ d e u := by unfold d; split <;> norm_num
  simp only [← sum_sub_distrib]
  rw [sum_eq_zero_iff_of_nonneg (fun e _ => sum_nonneg (fun u _ => hn e u))]
  simp only [mem_univ,forall_true_left,Shared]
  refine forall_congr' fun e => ?_
  rw [sum_eq_zero_iff_of_nonneg (fun u _ => hn e u)]
  simp only [mem_univ,forall_true_left]
  refine forall_congr' fun u => ?_
  by_cases h : log (entry e u false) = log (entry e u true) <;> simp [d,h]

theorem loses (log : Point (2*m) → R)
    (apart : ∀ e u, log (entry e u false) ≠ log (entry e u true)) :
    2 * plusMass (tag log) = mass (tag log) := by
  have h := statistics plain_dark (tag_supported log)
  rw [tag_visibility] at h
  simpa [apart,sub_eq_zero] using h

def report {n : ℕ} (z : Point n) : Report (Fin n) := ⟨z.1,z.2.1.2.1,z.2.1.2.2,z.2.2⟩

def poorer (z : Point (2*m)) : Report (Fin (2*m)) :=
  restrictTo (fun j => if j = port z.1 then false else z.1 j) (report z)

theorem one_copy : Shared (poorer (m := m)) := by
  intro e u
  let a : Mask (2*m) := (endAt e false).val
  let i := site e.2
  have p (t : Bool) : port (endAt e t).val = i := on_pair e t
  let c := fun j => if j = i then false else a j
  have hp (t : Bool) : (fun j => if j = port (endAt e t).val then false else
      (endAt e t).val j) = c := by
    funext j
    rw [p]
    cases t
    · rfl
    · rw [ends]
      by_cases g : j = i <;> simp [c,a,StillGround.flip,show site e.2 = i from rfl,g]
  have f (t : Bool) : poorer (entry e u t) = see c (world u) := by
    change restrictTo (fun j => if j = port (endAt e t).val then false else (endAt e t).val j)
      (see (endAt e t).val (world u)) = _
    rw [← hp t]
    apply restore
    intro j hj
    by_cases k : j = port (endAt e t).val <;> simp [k] at hj
    exact hj
  exact (f false).trans (f true).symm

def indicator (z : Point (2*m)) : Bool := z.1 (port z.1)

theorem flag_copy :
    2 * plusMass (tag (indicator (m := m))) = mass (tag (indicator (m := m))) := by
  apply loses
  intro e u
  have p (t : Bool) : port (endAt e t).val = site e.2 := on_pair e t
  simp only [entry,indicator,row,p]
  simp [ends,StillGround.flip]

/-- Store the four ordinary words, with no access to the lamp bank. -/
def written (z : Point (2*m)) : Mask (2*m) × Mask (2*m) × Mask (2*m) × Mask (2*m) :=
  let r := poorer z
  (r.flag,r.left,r.right,r.mark)

theorem complete_copy :
    2 * plusMass (tag (written (m := m))) = (1+q) * mass (tag (written (m := m))) := by
  apply (survives_iff _).mpr
  intro e u
  simp only [written,one_copy e u]

end ClockNetwork.Resident.Ring.Trace
