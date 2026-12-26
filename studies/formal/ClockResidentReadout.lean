import Formal.ClockResidentAxes
import Formal.ClockResidentRates

/-! Read all test cells in the same fixed basis. It suffices to look
at their ordinary output flags. Only a neighbouring pair of untouched
flags specifies which one counts. All valid words are retained. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Axes
open Finset
variable {m : ℕ}

def block : List (Fin m) → V (2*m) → V (2*m)
  | [],f => f
  | k :: l,f => rotate (site k) (block l f)

theorem disjoint {i j : Fin m} (h : i ≠ j) : site i ≠ site j := by
  simp [site,unique_place,h]

theorem independent {l k : List (Fin m)} (p : l.Perm k) (f : V (2*m)) :
    block l f = block k f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [block,ih]
  | swap i j l =>
    by_cases h : i = j
    · rw [h]
    · exact commute (disjoint (Ne.symm h)) (block l f)
  | trans _ _ x y => exact x.trans y

theorem norm_block (l : List (Fin m)) (f : V (2*m)) :
    Law.mass (block l f) = Law.mass f := by
  induction l with
  | nil => rfl
  | cons i t ih => rw [block,norm,ih]

theorem passive (l : List (Fin m)) (k : Fin m) (hk : k ∉ l) (f : V (2*m)) :
    block l ((fixed (site k)).O f) = (fixed (site k)).O (block l f) := by
  induction l with
  | nil => rfl
  | cons j t ih =>
    simp at hk
    rw [block,block,ih hk.2,commute_o (disjoint (Ne.symm hk.1))]

theorem active (l : List (Fin m)) (nl : l.Nodup) (k : Fin m) (hk : k ∈ l) (f : V (2*m)) :
    block l ((fixed (site k)).O f) = Z (site k) (block l f) := by
  induction l with
  | nil => simp at hk
  | cons j t ih =>
    obtain ⟨hj,nt⟩ := List.nodup_cons.mp nl
    rw [block,block]
    rcases List.mem_cons.mp hk with rfl|ht
    · rw [passive t _ hj,swap_axes]
    · have ne : j ≠ k := by intro e; exact hj (e.symm ▸ ht)
      rw [ih nt ht,commute_z (disjoint ne)]

theorem linear (l : List (Fin m)) (f g : V (2*m)) :
    block l (fun z => (f z + g z)/2) = fun z => (block l f z + block l g z)/2 := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    funext z
    rw [block,ih]
    simp only [block,rotate,Port.O,Z]
    ring

variable [NeZero m]

/-- Each block respects the readout sector, even though the flag
pattern after the basis change need not still have just one fault. -/
theorem sector (l : List (Fin m)) (z : Point (2*m)) (f g : V (2*m))
    (h : ∀ w, port w.1 = port z.1 → f w = g w) :
    block l f z = block l g z := by
  induction l generalizing z with
  | nil => exact h _ rfl
  | cons i t ih =>
    have e (b : Bool) : port (((fixed (site i)).target b z).1) = port z.1 := odd_control z.1 i
    have u (b : Bool) := ih ((fixed (site i)).target b z) (fun w hw => h w (hw.trans (e b)))
    simp only [block,rotate,Port.O,Z,u,ih z h]

def readAll := block (univ : Finset (Fin m)).toList

theorem diagonal (f : V (2*m)) (z : Point (2*m)) :
    readAll (ports.O f) z = Z (port z.1) (readAll f) z := by
  let k := select (fun j : Fin m => gate z.1 (site j))
  have h (w : Point (2*m)) (hw : port w.1 = port z.1) :
      ports.O f w = (fixed (site k)).O f w := by
    have p : (ports (m := m)).index w.1 = site k := hw
    simp only [Port.O, Port.target, Port.parity,p,fixed]
  unfold readAll
  rw [sector _ z _ _ h,active _ (nodup_toList _) k (by simp)]
  rfl

def output (z : Point (2*m)) := z.1 (port z.1)

theorem read_zero (f : V (2*m)) :
    (∑ z, if output z then 0 else Complex.normSq (readAll f z)) =
      Law.mass (ports.plus f) := by
  rw [← norm_block (univ : Finset (Fin m)).toList,Law.mass]
  apply sum_congr rfl
  intro z _
  unfold Port.plus
  rw [linear]
  change _ = Complex.normSq ((readAll f z + readAll (ports.O f) z)/2)
  rw [diagonal,Z]
  have e : z.1 (port z.1) = output z := rfl
  rw [e]
  cases output z <;> simp [StillGround.sign]

theorem survives (l : List (Fin m)) (A : RecordRule (2*m)) (f : V (2*m)) (hf : Supported A f)
    (z : Point (2*m)) (h : block l f z ≠ 0) :
    ∃! k, gate z.1 (site k) = true := by
  induction l generalizing z with
  | nil =>
    have he : penalty (frame A z) = 0 := by_contra fun e => h (hf z e)
    exact exactly_one (m := m) ⟨z.1,((minimum _).mp he).1⟩
  | cons j t ih =>
    by_contra bad
    have hz : block t f z = 0 := by_contra fun hh => bad (ih z hh)
    have u (b : Bool) : block t f ((fixed (site j)).target b z) = 0 := by
      by_contra p
      have eq (k : Fin m) : gate (((fixed (site j)).target b z).1) (site k) =
          gate z.1 (site k) := by
        apply sensor
        · simp [Port.target,fixed,StillGround.flip,(only_odd k j).1]
        · simp [Port.target,fixed,StillGround.flip,(only_odd k j).2]
      apply bad
      simpa only [eq] using ih _ p
    exact h (by simp only [block,rotate,Z,Port.O,hz,u,mul_zero,add_zero])

end ClockNetwork.Resident.Ring.Axes
