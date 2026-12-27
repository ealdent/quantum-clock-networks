import Std

/-!
Fixed snapshots, interventions and the exact cost of postselection.

All lists used as alphabets are understood to enumerate them once.
The explicit no-duplicates and membership assumptions occur where
needed. We use unnormalized weights only in intermediate sums.
The statements concern (i) freely specifiable conditional tables,
(ii) matrix coefficients of local trace-preserving maps, and (iii)
maximal postselection success for one remote readout. These are three
different experiments. No assumption that an intervention can be
constructed from a stationary state is made.
-/
open Lean.Grind Std
namespace Static
variable {A B X Z Y R : Type}

section Additive
variable [CommRing R]

def total (as : List A) (f : A → R) : R := (as.map f).sum

theorem t_nil (f : A → R) : total [] f = 0 := rfl
theorem t_cons (a : A) (as : List A) (f : A → R) :
    total (a :: as) f = f a + total as f := by
  simp [total]

theorem t_congr (as : List A) (f g : A → R)
    (h : ∀ a ∈ as, f a = g a) : total as f = total as g := by
  unfold total
  rw [List.map_congr_left h]

theorem t_zero (as : List A) : total as (fun _ => (0 : R)) = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [t_cons,ih]; grind

theorem t_add (as : List A) (f g : A → R) :
    total as (fun a => f a + g a) = total as f + total as g := by
  induction as with
  | nil => simp only [t_nil]; grind
  | cons a as ih => rw [t_cons,t_cons,t_cons,ih]; grind

theorem t_mul (as : List A) (f : A → R) (r : R) :
    total as (fun a => r * f a) = r * total as f := by
  induction as with
  | nil => simp only [t_nil]; grind
  | cons a as ih => rw [t_cons,t_cons,ih]; grind

theorem t_exchange (as : List A) (bs : List B) (f : A → B → R) :
    total as (fun a => total bs (f a)) =
    total bs (fun b => total as (fun a => f a b)) := by
  induction as with
  | nil =>
    simp only [t_nil]
    exact (t_zero bs).symm
  | cons a as ih =>
    simp only [t_cons]
    rw [t_add,ih]

theorem t_pick [DecidableEq A] (as : List A) (nd : as.Nodup) (f : A → R) (a : A) :
    total as (fun b => if a = b then f b else 0) =
      if a ∈ as then f a else 0 := by
  induction as with
  | nil => simp only [t_nil,List.not_mem_nil,if_false]
  | cons b as ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp nd
    rw [t_cons,ih ht]
    by_cases h : a = b
    · subst b; simp [hb]; grind
    · simp [h]; grind

/-- Matrix coefficients E_x(i,j;u,v) are output entries i,j on
input matrix unit u,v. The scalar laws also apply to complex numbers. -/
def TP [DecidableEq A] (bs : List B) (E : X → B → B → A → A → R) : Prop :=
  ∀ x u v, total bs (fun i => E x i i u v) = if u = v then 1 else 0

/-- The remote indices s,t need not be diagonal. -/
def reduced {S : Type} (as : List A) (bs : List B)
    (E : X → B → B → A → A → R) (rho : A → A → S → S → R)
    (x : X) (s t : S) : R :=
  total bs (fun i => total as (fun u => total as
    (fun v => rho u v s t * E x i i u v)))

theorem trace_invariant [DecidableEq A] {S : Type} (as : List A) (nd : as.Nodup)
    (bs : List B) (E : X → B → B → A → A → R) (h : TP bs E)
    (rho : A → A → S → S → R) (x : X) (s t : S) :
    reduced as bs E rho x s t = total as (fun u => rho u u s t) := by
  unfold reduced
  rw [t_exchange]
  apply t_congr
  intro u hu
  rw [t_exchange]
  calc
    _ = total as (fun v => if u = v then rho u v s t else 0) := by
      apply t_congr
      intro v _
      rw [t_mul, h x u v]
      split <;> grind
    _ = rho u u s t := by rw [t_pick as nd (fun v => rho u v s t) u, if_pos hu]

/-- Every remote test depending on arbitrary other settings z is
unaffected by replacing the local channel, even on an entangled input.
A discarded instrument is covered by using its sum for E. -/
theorem no_signal [DecidableEq A] {S W : Type} (as : List A) (nd : as.Nodup)
    (bs : List B) (E : X → B → B → A → A → R) (h : TP bs E)
    (rho : A → A → S → S → R) (test : Z → (S → S → R) → W)
    (z : Z) (x x' : X) :
    test z (reduced as bs E rho x) = test z (reduced as bs E rho x') := by
  apply congrArg (test z)
  funext s t
  rw [trace_invariant as nd bs E h,trace_invariant as nd bs E h]
end Additive

section Weights
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open OrderedRing

def Law (ys : List Y) (q : Y → R) : Prop := (∀ y, 0 ≤ q y) ∧ total ys q = 1

theorem t_mono (ys : List Y) (f g : Y → R) (h : ∀ y ∈ ys, f y ≤ g y) :
    total ys f ≤ total ys g := by
  induction ys with
  | nil => simp only [t_nil]; grind
  | cons y ys ih =>
    have h1 := h y (by simp)
    have h2 := ih (fun a ha => h a (by simp [ha]))
    rw [t_cons,t_cons]; grind

def uniform (ys : List Y) (_ : Y) : R := (total ys (fun _ => (1 : R)))⁻¹

theorem unit_mass (ys : List Y) (hne : ys ≠ []) :
    0 < total ys (fun _ => (1 : R)) := by
  cases ys with
  | nil => contradiction
  | cons y ys =>
    have h := t_mono ys (fun _ => (0 : R)) (fun _ => (1 : R))
      (fun _ _ => zero_le_one)
    rw [t_zero] at h
    rw [t_cons]
    grind

theorem uniform_law (ys : List Y) (hne : ys ≠ []) :
    Law ys (uniform (R:=R) ys) ∧ ∀ y, (0 : R) < uniform ys y := by
  have h := unit_mass (R:=R) ys hne
  have hp := Field.IsOrdered.inv_pos_iff.mpr h
  have eq : total ys (uniform (R:=R) ys) = 1 := by
    calc
      _ = total ys (fun _ => (total ys (fun _ => (1 : R)))⁻¹ * 1) := by
        apply t_congr
        intro a _
        unfold uniform; grind
      _ = 1 := by
        rw [t_mul]
        have hn : total ys (fun _ => (1 : R)) ≠ 0 := by grind
        grind
  exact ⟨⟨fun _ => by unfold uniform; grind,eq⟩,fun _ => hp⟩

/-- The static copy stores the complete joint settings (x,z), the
entire record y, and a second, perfectly matching copy r of y. -/
def copy [DecidableEq Y] (a : X → R) (b : Z → R) (q : X → Z → Y → R)
    (x : X) (z : Z) (y r : Y) := if y = r then (a x * b z) * q x z y else 0

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem recover [DecidableEq Y] (ys : List Y) (nd : ys.Nodup)
    (a : X → R) (b : Z → R) (q : X → Z → Y → R)
    (x : X) (z : Z) (y : Y) (hy : y ∈ ys) :
    total ys (copy a b q x z y) = (a x * b z) * q x z y := by
  unfold copy
  exact (t_pick ys nd (fun _ => (a x * b z) * q x z y) y).trans (if_pos hy)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem joint_settings [DecidableEq Y] (ys : List Y) (nd : ys.Nodup)
    (a : X → R) (b : Z → R) (q : X → Z → Y → R)
    (hq : ∀ x z, Law ys (q x z)) (x : X) (z : Z) :
    total ys (fun y => total ys (copy a b q x z y)) = a x * b z := by
  calc
    _ = total ys (fun y => (a x * b z) * q x z y) :=
      t_congr _ _ _ (fun y hy => recover ys nd a b q x z y hy)
    _ = a x * b z := by rw [t_mul, (hq x z).2]; grind

/-- Universal static realization, including independence and perfect
redundancy. Taking X or Z to be a product covers joint settings of
arbitrarily many labs. This is conditioning, not a free intervention. -/
theorem static_copy [DecidableEq Y] (xs : List X) (zs : List Z)
    (xe : xs ≠ []) (ze : zs ≠ []) (ys : List Y) (nd : ys.Nodup)
    (q : X → Z → Y → R) (hq : ∀ x z, Law ys (q x z)) :
    ∃ J : X → Z → Y → Y → R,
      (∀ x z y r, 0 ≤ J x z y r) ∧
      (∀ x z y r, y ≠ r → J x z y r = 0) ∧
      (total xs (fun x => total zs (fun z =>
        total ys (fun y => total ys (J x z y)))) = 1) ∧
      (∀ x z, total ys (fun y => total ys (J x z y)) =
        uniform xs x * uniform zs z) ∧
      (∀ x z, 0 < uniform (R:=R) xs x * uniform zs z) ∧
      (∀ x z y, y ∈ ys → total ys (J x z y) *
        (uniform xs x * uniform zs z)⁻¹ = q x z y) := by
  obtain ⟨⟨ax,ax1⟩,ap⟩ := uniform_law (R:=R) xs xe
  obtain ⟨⟨bz,bz1⟩,bp⟩ := uniform_law (R:=R) zs ze
  refine ⟨copy (uniform xs) (uniform zs) q, ?_, ?_, ?_,
          joint_settings ys nd _ _ q hq, fun x z => mul_pos (ap x) (bp z), ?_⟩
  · intro x z y r
    unfold copy; split
    · exact mul_nonneg (mul_nonneg (ax x) (bz z)) ((hq x z).1 y)
    · grind
  · intro x z y r hy
    unfold copy; exact if_neg hy
  · calc
      _ = total xs (uniform (R:=R) xs) := by
        apply t_congr
        intro x _
        calc
          _ = total zs (fun z => uniform (R:=R) xs x * uniform zs z) :=
            t_congr _ _ _ (fun z _ => joint_settings ys nd _ _ q hq x z)
          _ = uniform xs x := by rw [t_mul,bz1]; grind
      _ = 1 := ax1
  · intro x z y hy
    rw [recover ys nd _ _ q x z y hy]
    have h := mul_pos (ap x) (bp z)
    have hn : uniform (R:=R) xs x * uniform zs z ≠ 0 := by grind
    have hinv := Field.mul_inv_cancel hn
    grind

/-- p is a marginal independent of local setting x. The received
weights h(x,y) are unnormalized successful records. A local observer
has a perfectly correlated copy of y and chooses success probability
a(x,y) upon its inspection. All other trials are rejected. -/
def Sim (ys : List Y) (h : X → Y → R) : Prop :=
  ∃ (p : Y → R) (a : X → Y → R), Law ys p ∧
    (∀ x y, 0 ≤ a x y ∧ a x y ≤ 1) ∧
    (∀ x y, p y * a x y = h x y)

def Envelope (h : X → Y → R) (m : Y → R) : Prop :=
  (∀ x y, h x y ≤ m y) ∧ (∀ y, ∃ x, m y = h x y)

theorem peak (xs : List X) (xe : xs ≠ []) (v : X → R) :
    ∃ x ∈ xs, ∀ z ∈ xs, v z ≤ v x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs; exact ⟨x,by simp,by simp; grind⟩
    obtain ⟨w,hw,hmax⟩ := ih h
    by_cases hf : v w ≤ v x
    · refine ⟨x,by simp,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst z; grind
      · have hz' := hmax z hz; grind
    · refine ⟨w,by simp [hw],?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst z; grind
      · exact hmax z hz

theorem envelope_exists (xs : List X) (xe : xs ≠ []) (full : ∀ x, x ∈ xs)
    (h : X → Y → R) : ∃ m, Envelope h m := by
  have hx := fun y => peak xs xe (fun x => h x y)
  let w := fun y => Classical.choose (hx y)
  exact ⟨fun y => h (w y) y,
    (fun x y => (Classical.choose_spec (hx y)).2 x (full x)),
    (fun y => ⟨w y,rfl⟩)⟩

/-- Any setting-independent remote marginal p, including one from an
arbitrary trace-preserving local channel followed by a success/failure
split, must dominate every unnormalized accepted row pointwise. -/
theorem envelope_necessary {h : X → Y → R} {m : Y → R}
    (hm : Envelope h m) (ys : List Y) (p : Y → R)
    (hp : Law ys p) (dom : ∀ x y, h x y ≤ p y) :
    total ys m ≤ 1 := by
  rw [← hp.2]
  apply t_mono
  intro y _
  obtain ⟨x,hx⟩ := hm.2 y
  rw [hx]
  exact dom x y

theorem thin (a p : R) (ha : 0 ≤ a) (h : a ≤ p) :
    0 ≤ a * p⁻¹ ∧ a * p⁻¹ ≤ 1 ∧ p * (a * p⁻¹) = a := by
  by_cases he : p = 0
  · have e : a = 0 := by grind
    rw [he,e]; grind
  have v : 0 < p := by grind
  have inv := Field.IsOrdered.inv_pos_iff.mpr v
  have w := mul_le_mul_of_nonneg_right h (show 0 ≤ p⁻¹ by grind)
  have u := Field.mul_inv_cancel he
  exact ⟨mul_nonneg ha (by grind),by grind,by grind⟩

/-- Sharp feasibility criterion for an arbitrary success profile.
The alphabet Y and remote readout are fixed. There is no hypothesis
that different settings have equal probability of success. -/
theorem sim_iff {h : X → Y → R} {m : Y → R} (hm : Envelope h m)
    (ys : List Y) (ye : ys ≠ []) (hpos : ∀ x y, 0 ≤ h x y) :
    Sim ys h ↔ total ys m ≤ 1 := by
  constructor
  · rintro ⟨p,a,hp,ha,eq⟩
    apply envelope_necessary hm ys p hp
    intro x y
    rw [←eq]
    have k := mul_le_mul_of_nonneg_left (ha x y).2 (hp.1 y)
    grind
  · intro hc
    let u := uniform (R:=R) ys
    obtain ⟨hu,_⟩ := uniform_law (R:=R) ys ye
    let p := fun y => m y + (1-total ys m) * u y
    have dom : ∀ x y, h x y ≤ p y := by
      intro x y
      have he := hm.1 x y
      have hn := mul_nonneg (show 0 ≤ 1-total ys m by grind) (hu.1 y)
      unfold p u
      grind
    refine ⟨p,fun x y => h x y * (p y)⁻¹,⟨?_,?_⟩,?_,?_⟩
    · intro y
      obtain ⟨x,_⟩ := hm.2 y
      have e := hpos x y
      have d := dom x y
      grind
    · unfold p
      rw [t_add,t_mul,show total ys u = 1 from hu.2]
      grind
    · intro x y
      obtain ⟨v,w,_⟩ := thin _ _ (hpos x y) (dom x y)
      exact ⟨v,w⟩
    · intro x y
      exact (thin _ _ (hpos x y) (dom x y)).2.2

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem accepted_row (ys : List Y) (q : X → Y → R)
    (hq : ∀ x, Law ys (q x)) (t : X → R) (x : X) :
    total ys (fun y => t x * q x y) = t x := by rw [t_mul,(hq x).2]; grind

theorem common_iff (ys : List Y) (ye : ys ≠ []) (q : X → Y → R)
    (hq : ∀ x, Law ys (q x)) (x₀ : X) (m : Y → R) (hm : Envelope q m)
    (t : R) (ht : 0 ≤ t) :
    Sim ys (fun x y => t * q x y) ↔ t ≤ (total ys m)⁻¹ := by
  have em : Envelope (fun x y => t * q x y) (fun y => t * m y) := by
    refine ⟨fun x y => mul_le_mul_of_nonneg_left (hm.1 x y) ht,?_⟩
    intro y
    obtain ⟨x,hx⟩ := hm.2 y
    exact ⟨x,congrArg (fun r => t * r) hx⟩
  have h1 := t_mono ys (q x₀) m (fun y _ => hm.1 x₀ y)
  rw [(hq x₀).2] at h1
  rw [sim_iff em ys ye (fun x y => mul_nonneg ht ((hq x).1 y)),t_mul]
  have hp : 0 < total ys m := by grind
  have k := Field.IsOrdered.le_mul_inv_iff_mul_le t 1 hp
  have e : (1 : R) * (total ys m)⁻¹ = (total ys m)⁻¹ := by grind
  rw [e] at k
  exact k.symm

/-- For probability rows this is total variation, as the sum of
positive differences. -/
def tv [DecidableLE R] (ys : List Y) (q : Bool → Y → R) : R :=
  total ys (fun y => if q false y ≤ q true y then q true y - q false y else 0)

theorem binary_iff [DecidableLE R] (ys : List Y) (ye : ys ≠ [])
    (q : Bool → Y → R) (hq : ∀ x, Law ys (q x)) (t : R) (ht : 0 ≤ t) :
    Sim ys (fun x y => t * q x y) ↔ t ≤ (1 + tv ys q)⁻¹ := by
  let m := fun y => if q false y ≤ q true y then q true y else q false y
  have h : Envelope q m := by
    constructor
    · intro x y
      unfold m
      cases x <;> split <;> grind
    · intro y
      unfold m
      split
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
  have e : total ys m = 1 + tv ys q := by
    calc
      _ = total ys (fun y => q false y +
        (if q false y ≤ q true y then q true y - q false y else 0)) := by
        apply t_congr
        intro y _
        unfold m
        split <;> grind
      _ = _ := by rw [t_add,(hq false).2]; rfl
  rw [common_iff ys ye q hq false m h t ht,e]


/-- A guarantee across settings permits unequal actual success rates.
A lower bound t can be met iff the common rate t can be met. -/
def Guaranteed (ys : List Y) (q : X → Y → R) (t : R) : Prop :=
  ∃ rates : X → R, (∀ x, t ≤ rates x) ∧
    Sim ys (fun x y => rates x * q x y)

theorem guaranteed_iff (ys : List Y) (q : X → Y → R)
    (hq : ∀ x, Law ys (q x)) (t : R) (ht : 0 ≤ t) :
    Guaranteed ys q t ↔ Sim ys (fun x y => t * q x y) := by
  constructor
  · rintro ⟨rates,ge,p,a,hp,ha,eq⟩
    have b : ∀ x y, 0 ≤ t * q x y ∧ t * q x y ≤ p y := by
      intro x y
      have he := mul_le_mul_of_nonneg_right (ge x) ((hq x).1 y)
      have k := mul_le_mul_of_nonneg_left (ha x y).2 (hp.1 y)
      have k' := eq x y
      exact ⟨mul_nonneg ht ((hq x).1 y),by grind⟩
    refine ⟨p,fun x y => t * q x y * (p y)⁻¹,hp,?_,?_⟩
    · intro x y
      obtain ⟨v,w,_⟩ := thin _ _ (b x y).1 (b x y).2
      exact ⟨v,w⟩
    · intro x y
      exact (thin _ _ (b x y).1 (b x y).2).2.2
  · intro h
    exact ⟨fun _ => t,fun _ => by grind,h⟩

variable [DecidableLE R]

def dist (ys : List Y) (f g : Y → R) : R :=
  total ys (fun y => if f y ≤ g y then g y - f y else 0)

theorem dist_nonneg (ys : List Y) (f g : Y → R) :
    0 ≤ dist ys f g := by
  rw [← t_zero ys]
  apply t_mono
  intro y _
  split <;> grind

theorem dist_triangle (ys : List Y) (f g h : Y → R) :
    dist ys f h ≤ dist ys f g + dist ys g h := by
  unfold dist
  rw [←t_add]
  apply t_mono
  intro y _
  split <;> split <;> split <;> grind

def mix (f g : Y → R) (a : R) (y : Y) : R := (1-a) * f y + a * g y

omit [DecidableLE R] in
theorem mix_law (ys : List Y) (f g : Y → R) (hf : Law ys f)
    (hg : Law ys g) (a : R) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Law ys (mix f g a) := by
  constructor
  · intro y
    have h := mul_nonneg (show 0 ≤ 1-a by grind) (hf.1 y)
    have k := mul_nonneg ha (hg.1 y)
    unfold mix; grind
  · unfold mix
    rw [t_add,t_mul,t_mul,hf.2,hg.2]; grind

theorem mix_dist (ys : List Y) (f g : Y → R) (a b : R) (hab : a ≤ b) :
    dist ys (mix f g a) (mix f g b) = (b - a) * dist ys f g := by
  unfold dist
  rw [← t_mul]
  apply t_congr
  intro y _
  have h : 0 ≤ b - a := by grind
  have eq : mix f g b y - mix f g a y = (b-a) * (g y - f y) := by
    unfold mix; grind
  by_cases H : f y ≤ g y
  · have p := mul_nonneg h (show 0 ≤ g y - f y by grind)
    rw [if_pos H, if_pos (show mix f g a y ≤ mix f g b y by grind),eq]
  · have p := mul_le_mul_of_nonneg_left (show g y - f y ≤ 0 by grind) h
    rw [if_neg H]
    split <;> grind

theorem mix_edges (ys : List Y) (f g : Y → R) (a b : R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    dist ys f (mix f g a) = a * dist ys f g ∧
    dist ys (mix f g a) (mix f g b) = (b-a) * dist ys f g ∧
    dist ys (mix f g b) g = (1-b) * dist ys f g := by
  have hh := mix_dist ys f g 0 a ha
  have he : mix f g 0 = f := by funext y; unfold mix; grind
  rw [he] at hh
  have h1 := mix_dist ys f g b 1 hb
  have he' : mix f g 1 = g := by funext y; unfold mix; grind
  rw [he'] at h1
  exact ⟨by grind,mix_dist ys f g a b hab,h1⟩


theorem dist_symm (ys : List Y) (f g : Y → R) (hf : Law ys f)
    (hg : Law ys g) : dist ys f g = dist ys g f := by
  have h : total ys f + dist ys f g = total ys g + dist ys g f := by
    unfold dist
    rw [←t_add,←t_add]
    apply t_congr
    intro y _
    split <;> split <;> grind
  rw [hf.2,hg.2] at h
  grind

omit [DecidableLE R] in
theorem split_budget (d e u t : R) (he : 0 ≤ e)
    (hu : 0 ≤ u) (ht : t ≤ 1) (hcost : t * (1 + d) ≤ 1 + t * (e + u)) :
    ∃ a b : R, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      a*d ≤ e ∧ (1-b)*d ≤ u ∧ t * (1 + (b-a)*d) ≤ 1 := by
  by_cases hc : d ≤ e
  · exact ⟨1,1,by grind,by grind,by grind,by grind,by grind,by grind⟩
  obtain ⟨hn,hp,hq⟩ := thin e d he (by grind)
  let a := e * d⁻¹
  have a1 : a*d = e := by unfold a; grind
  by_cases h : d ≤ e + u
  · exact ⟨a,a,hn,by grind,hp,by grind,by grind,by grind⟩
  let b := 1 - u * d⁻¹
  obtain ⟨hn',hp',hq'⟩ := thin u d hu (by grind)
  have b1 : (1-b)*d = u := by unfold b; grind
  have ab : a ≤ b := by
    have p := mul_le_mul_of_nonneg_right (show e + u ≤ d by grind)
      (show 0 ≤ d⁻¹ from by
        have h := Field.IsOrdered.inv_pos_iff.mpr (show 0 < d by grind)
        grind)
    have k := Field.mul_inv_cancel (show d ≠ 0 by grind)
    unfold a b
    grind
  refine ⟨a,b,hn,ab,by unfold b; grind,by grind,by grind,?_⟩
  have s : t * (1 + (b-a) * d) = t * (1+d) - t * (e+u) := by grind
  grind

theorem binary_product (ys : List Y) (ye : ys ≠ [])
    (q : Bool → Y → R) (hq : ∀ x, Law ys (q x)) (t : R) (ht : 0 ≤ t) :
    Guaranteed ys q t ↔ t * (1 + dist ys (q false) (q true)) ≤ 1 := by
  rw [guaranteed_iff ys q hq t ht,binary_iff ys ye q hq t ht]
  have hd := dist_nonneg ys (q false) (q true)
  have h := Field.IsOrdered.le_mul_inv_iff_mul_le t 1
    (show 0 < 1 + dist ys (q false) (q true) by grind)
  have e : (1:R) * (1 + dist ys (q false) (q true))⁻¹ =
    (1 + dist ys (q false) (q true))⁻¹ := by grind
  rw [e] at h
  exact h


/-- A fully quantitative binary obstruction, with possibly unequal
setting success rates and unequal per-row total variation tolerances.
If d ≤ e+u, success 1 is feasible. Otherwise the best guaranteed
success is precisely 1/(1+d-e-u). -/
theorem robust_binary_iff (ys : List Y) (ye : ys ≠ [])
    (q : Bool → Y → R) (hq : ∀ x, Law ys (q x)) (t e u : R)
    (ht : 0 ≤ t) (he : 0 ≤ e) (hu : 0 ≤ u) :
    (∃ r : Bool → Y → R, (∀ x, Law ys (r x)) ∧
      dist ys (q false) (r false) ≤ e ∧ dist ys (q true) (r true) ≤ u ∧
      Guaranteed ys r t) ↔
    t ≤ 1 ∧ t * (1 + dist ys (q false) (q true)) ≤ 1 + t * (e + u) := by
  constructor
  · rintro ⟨r,hr,hf,hg,hs⟩
    have bound := (binary_product ys ye r hr t ht).mp hs
    have hr0 := dist_nonneg ys (r false) (r true)
    have le := mul_nonneg ht hr0
    have h1 := dist_triangle ys (q false) (r false) (q true)
    have h2 := dist_triangle ys (r false) (r true) (q true)
    rw [dist_symm ys (q true) (r true) (hq true) (hr true)] at hg
    have d : 1 + dist ys (q false) (q true) ≤
        1 + dist ys (r false) (r true) + (e+u) := by grind
    have k := mul_le_mul_of_nonneg_left d ht
    grind
  · rintro ⟨ht1,hcost⟩
    obtain ⟨a,b,ha,hab,hb,hf,hg,hs⟩ := split_budget _ _ _ _ he hu ht1 hcost
    let r : Bool → Y → R := fun x => mix (q false) (q true) (if x then b else a)
    have hr : ∀ x, Law ys (r x) := by
      intro x
      apply mix_law ys _ _ (hq false) (hq true)
      · split <;> grind
      · split <;> grind
    obtain ⟨w,v,z⟩ := mix_edges ys (q false) (q true) a b ha hab hb
    refine ⟨r,hr,?_,?_,?_⟩
    · change dist ys (q false) (mix (q false) (q true) a) ≤ e
      rw [w]; exact hf
    · rw [dist_symm ys (q true) (r true) (hq true) (hr true)]
      change dist ys (mix (q false) (q true) b) (q true) ≤ u
      rw [z]; exact hg
    · apply (binary_product ys ye r hr t ht).mpr
      change t * (1 + dist ys (mix (q false) (q true) a)
        (mix (q false) (q true) b)) ≤ 1
      rw [v]; exact hs

end Weights

#print axioms t_nil
#print axioms t_cons
#print axioms t_congr
#print axioms t_add
#print axioms t_zero
#print axioms t_mono
#print axioms t_mul
#print axioms unit_mass
#print axioms t_exchange
#print axioms t_pick
#print axioms trace_invariant
#print axioms no_signal
#print axioms uniform_law
#print axioms recover
#print axioms joint_settings
#print axioms static_copy
#print axioms peak
#print axioms envelope_exists
#print axioms envelope_necessary
#print axioms thin
#print axioms sim_iff
#print axioms accepted_row
#print axioms common_iff
#print axioms binary_iff
#print axioms guaranteed_iff
#print axioms dist_nonneg
#print axioms dist_triangle
#print axioms mix_law
#print axioms mix_dist
#print axioms mix_edges
#print axioms dist_symm
#print axioms split_budget
#print axioms binary_product
#print axioms robust_binary_iff
end Static
