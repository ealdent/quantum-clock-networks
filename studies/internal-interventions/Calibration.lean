import Init

/-!
# From local readiness statistics to independent settings

A list labels a collection of setting filters at distinct sites. Its order
is just an order for multiplying filters. No site is required to be earlier
in time. Kernel membership of the partial masks is an explicit hypothesis.
The exact result cancels positive readiness factors, never the mass of a
partially selected branch. The approximate result is cross-multiplied.
-/

namespace Calibration

open Lean.Grind

variable {S I E R : Type}

structure Model (S I E R : Type) where
  source : S
  site : E → I
  select : E → S → S
  ready : I → S → S
  weight : S → R
  kernel : S → Prop

variable (M : Model S I E R)

def filtered : List E → S
  | [] => M.source
  | e :: xs => M.select e (filtered xs)

def distinct (xs : List E) : Prop := (xs.map M.site).Nodup

def closed : Prop := ∀ xs, distinct M xs → M.kernel (filtered M xs)

def mass (xs : List E) : R := M.weight (filtered M xs)

def atReady (i : I) (xs : List E) : R := M.weight (M.ready i (filtered M xs))

theorem tail_distinct {e : E} {xs : List E} (h : distinct M (e :: xs)) :
    distinct M xs := (List.nodup_cons.mp h).2

variable [CommRing R]

def product (f : E → R) : List E → R
  | [] => 1
  | e :: xs => f e * product f xs

def calibrated (r : I → R) : Prop :=
  ∀ i z, M.kernel z → M.weight (M.ready i z) = r i * M.weight z

/-- Pinning is tested only in the local ready subspace, against settings
at other sites. It is not assumed for unprojected states. -/
def pinned (p : E → R) : Prop :=
  ∀ e xs, distinct M (e :: xs) →
    atReady M (M.site e) (e :: xs) = p e * atReady M (M.site e) xs

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem cancel_positive {a b r : R} (hr : 0 < r) (h : r * a = r * b) : a = b := by
  have hab : ¬ a < b := by
    intro bad
    have := OrderedRing.mul_lt_mul_of_pos_left bad hr
    grind
  have hba : ¬ b < a := by
    intro bad
    have := OrderedRing.mul_lt_mul_of_pos_left bad hr
    grind
  grind

theorem one_step {r : I → R} {p : E → R} (hk : closed M)
    (hr : ∀ i, 0 < r i) (hc : calibrated M r) (hp : pinned M p)
    (e : E) (xs : List E) (hd : distinct M (e :: xs)) :
    mass M (e :: xs) = p e * mass M xs := by
  have ht := tail_distinct M hd
  apply cancel_positive (hr (M.site e))
  have hpin := hp e xs hd
  have h₁ : atReady M (M.site e) (e :: xs) = r (M.site e) * mass M (e :: xs) :=
    hc _ _ (hk _ hd)
  have h₂ : atReady M (M.site e) xs = r (M.site e) * mass M xs :=
    hc _ _ (hk _ ht)
  rw [h₁, h₂] at hpin
  rw [hpin]
  grind

/-- Joint independence in every distinct-site mask, including zero-mass
events. Neither commutation nor a common global ready configuration is
used in this deduction. -/
theorem joint_product {r : I → R} {p : E → R} (hk : closed M)
    (hr : ∀ i, 0 < r i) (hc : calibrated M r) (hp : pinned M p)
    (xs : List E) (hd : distinct M xs) :
    mass M xs = product p xs * M.weight M.source := by
  induction xs with
  | nil => simp only [mass, filtered, product, Semiring.one_mul]
  | cons e xs ih =>
    rw [one_step M hk hr hc hp e xs hd, ih (tail_distinct M hd), product,
      Semiring.mul_assoc]

theorem product_nonneg (f : E → R) (hf : ∀ e, 0 ≤ f e) (xs : List E) :
    0 ≤ product f xs := by
  induction xs with
  | nil => exact OrderedRing.zero_le_one
  | cons e xs ih => exact OrderedRing.mul_nonneg (hf e) ih

/-- Scalar cross-multiplication for adjoining one more site. -/
theorem extend_lower {a b u v s t z : R} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (h : u * z ≤ v * s) (step : a * s ≤ b * t) :
    a * u * z ≤ b * v * t := by
  calc
    a * u * z = a * (u * z) := Semiring.mul_assoc _ _ _
    _ ≤ a * (v * s) := OrderedRing.mul_le_mul_of_nonneg_left h ha
    _ = v * (a * s) := by grind
    _ ≤ v * (b * t) := OrderedRing.mul_le_mul_of_nonneg_left step hv
    _ = b * v * t := by grind

theorem extend_upper {a b u v s t z : R} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (h : v * s ≤ u * z) (step : b * t ≤ a * s) :
    b * v * t ≤ a * u * z := by
  calc
    b * v * t = v * (b * t) := by grind
    _ ≤ v * (a * s) := OrderedRing.mul_le_mul_of_nonneg_left step hv
    _ = a * (v * s) := by grind
    _ ≤ a * (u * z) := OrderedRing.mul_le_mul_of_nonneg_left h ha
    _ = a * u * z := (Semiring.mul_assoc _ _ _).symm

/-- Bounds on the two local experiments. The four factors can vary
independently by site or setting. -/
structure Estimates (lo hi : I → R) (a b : E → R) : Prop where
  lo_nonneg : ∀ i, 0 ≤ lo i
  hi_nonneg : ∀ i, 0 ≤ hi i
  a_nonneg : ∀ e, 0 ≤ a e
  b_nonneg : ∀ e, 0 ≤ b e
  cal : ∀ i z, M.kernel z →
    lo i * M.weight z ≤ M.weight (M.ready i z) ∧
    M.weight (M.ready i z) ≤ hi i * M.weight z
  pin : ∀ e xs, distinct M (e :: xs) →
    a e * atReady M (M.site e) xs ≤ atReady M (M.site e) (e :: xs) ∧
    atReady M (M.site e) (e :: xs) ≤ b e * atReady M (M.site e) xs

variable {lo hi : I → R} {a b : E → R}

theorem one_step_bounds (hk : closed M) (h : Estimates M lo hi a b)
    (e : E) (xs : List E) (hd : distinct M (e :: xs)) :
    a e * lo (M.site e) * mass M xs ≤ hi (M.site e) * mass M (e :: xs) ∧
    lo (M.site e) * mass M (e :: xs) ≤ b e * hi (M.site e) * mass M xs := by
  obtain ⟨l₁, u₁⟩ := h.cal (M.site e) _ (hk _ hd)
  obtain ⟨l₂, u₂⟩ := h.cal (M.site e) _ (hk _ (tail_distinct M hd))
  obtain ⟨pa, pb⟩ := h.pin e xs hd
  constructor
  · rw [Semiring.mul_assoc]
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left l₂ (h.a_nonneg e))
      (Std.le_trans pa u₁)
  · rw [Semiring.mul_assoc]
    exact Std.le_trans l₁ (Std.le_trans pb
      (OrderedRing.mul_le_mul_of_nonneg_left u₂ (h.b_nonneg e)))

/-- With positive lower readiness, divide through to obtain joint mass
multipliers between the products of a(e) lo(i) / hi(i) and b(e) hi(i) / lo(i).
There is no division in the statement, so it remains valid at zero. -/
theorem joint_bounds (hk : closed M) (h : Estimates M lo hi a b)
    (xs : List E) (hd : distinct M xs) :
    product (fun e => a e * lo (M.site e)) xs * M.weight M.source ≤
      product (fun e => hi (M.site e)) xs * mass M xs ∧
    product (fun e => lo (M.site e)) xs * mass M xs ≤
      product (fun e => b e * hi (M.site e)) xs * M.weight M.source := by
  induction xs with
  | nil =>
    simp only [product, mass, filtered, Semiring.one_mul]
    exact ⟨Std.le_refl _, Std.le_refl _⟩
  | cons e xs ih =>
    obtain ⟨l, u⟩ := ih (tail_distinct M hd)
    obtain ⟨pa, pb⟩ := one_step_bounds M hk h e xs hd
    exact ⟨extend_lower (OrderedRing.mul_nonneg (h.a_nonneg _) (h.lo_nonneg _))
      (product_nonneg _ (fun z => h.hi_nonneg (M.site z)) xs) l pa,
      extend_upper (OrderedRing.mul_nonneg (h.b_nonneg _) (h.hi_nonneg _))
        (product_nonneg _ (fun z => h.lo_nonneg (M.site z)) xs) u pb⟩

/-- A local readiness test can vanish on a kernel state only when that state
has zero mass. This need not specify the fraction of mass that is ready. -/
def detects : Prop :=
  ∀ i z, M.kernel z → M.weight (M.ready i z) = 0 → M.weight z = 0

/-- Selecting a setting does not change its own site's ready fraction,
conditional on any chosen settings elsewhere. Other sites' choices may
change the fraction. Equalities are cross-multiplied. -/
def invariant : Prop :=
  ∀ e xs, distinct M (e :: xs) →
    atReady M (M.site e) (e :: xs) * mass M xs =
    atReady M (M.site e) xs * mass M (e :: xs)

/-- Exact diagnostic. With pinning and detection, failure of independence
is equivalent to a change in some site's ready fraction under selection
of that site's own setting in some distinct-site context. -/
theorem joint_iff_invariant {p : E → R} (hk : closed M) (hd : detects M)
    (hp : pinned M p) :
    (∀ xs, distinct M xs → mass M xs = product p xs * M.weight M.source) ↔
    invariant M := by
  constructor
  · intro eq e xs good
    rw [hp _ _ good, eq _ good, eq _ (tail_distinct M good), product]
    grind
  · intro inv xs good
    induction xs with
    | nil => simp only [mass, filtered, product, Semiring.one_mul]
    | cons e xs ih =>
      have tail := tail_distinct M good
      have hpin := hp e xs good
      have eq := inv e xs good
      rw [hpin] at eq
      have step : mass M (e :: xs) = p e * mass M xs := by
        by_cases hz : atReady M (M.site e) xs = 0
        · have empty : mass M xs = 0 := hd _ _ (hk _ tail) hz
          have empty' : mass M (e :: xs) = 0 :=
            hd (M.site e) _ (hk _ good) (hpin.trans (by rw [hz, Semiring.mul_zero]))
          rw [empty, empty', Semiring.mul_zero]
        · by_cases pos : 0 < atReady M (M.site e) xs
          · apply cancel_positive pos
            grind
          · have neg : 0 < -atReady M (M.site e) xs := by grind
            apply cancel_positive neg
            grind
      rw [step, ih tail, product, Semiring.mul_assoc]

end Calibration
