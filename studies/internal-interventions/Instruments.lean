import Init

/-!
Random switches and deterministic replacement, in Heisenberg form.

An effect is encoded by coordinates S → R. For example S can index a classical
sample space, or a basis for Hermitian matrices (then "unit" need not be the
constant function 1). This proof uses only homogeneity and preservation of
the unit effect. Positivity is a separate physical hypothesis. A trajectory's
immutable settings form a list in the argument of the final joint test.
-/
namespace Instruments
open Lean.Grind

variable {A X S R : Type} [CommRing R]

def total (f : X → R) : List X → R
  | [] => 0
  | x :: xs => f x + total f xs

theorem total_congr (f g : X → R) (xs : List X)
    (same : ∀ x ∈ xs, f x = g x) :
    total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total, total, same x (List.mem_cons_self ..)]
    rw [ih (fun y hy => same y (List.mem_cons_of_mem _ hy))]

theorem total_scale (c : R) (f : X → R) (xs : List X) :
    total (fun x => c * f x) xs = c * total f xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; grind

theorem total_absent [DecidableEq X] (x : X) (f : X → R) (xs : List X)
    (hx : x ∉ xs) :
    total (fun y => if y = x then f y else 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons, _root_.not_or] at hx
    rw [total, if_neg (Ne.symm hx.1), ih hx.2]
    grind

theorem total_select [DecidableEq X] (x : X) (f : X → R) (xs : List X)
    (nd : xs.Nodup) (hx : x ∈ xs) :
    total (fun y => if y = x then f y else 0) xs = f x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.nodup_cons] at nd
    rw [total]
    by_cases h : y = x
    · subst y
      rw [if_pos rfl, total_absent x f ys nd.1]
      grind
    · rw [if_neg h, ih nd.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm h))]
      grind

structure Family (A X S R : Type) [CommRing R] where
  menu : A → List X
  nodup : ∀ a, (menu a).Nodup
  p : A → X → R
  normalized : ∀ a, total (p a) (menu a) = 1
  unit : S → R
  step : A → X → (S → R) → S → R
  homogeneous : ∀ a x (c : R) f s,
    step a x (fun t => c * f t) s = c * step a x f s
  unital : ∀ a x, step a x unit = unit

variable (M : Family A X S R)

/-- The same kernel family is used in random and forced runs. -/
def act (a : A) (choice : Option X) (f : X → S → R) (s : S) : R :=
  match choice with
  | none => total (fun x => M.p a x * M.step a x (f x) s) (M.menu a)
  | some x => M.step a x (f x) s

def run (plan : A → Option X) : List A → (List X → S → R) → S → R
  | [], F => F []
  | a :: rest, F => act M a (plan a) (fun x => run plan rest (fun xs => F (x :: xs)))

def mass (plan : A → Option X) : List A → R
  | [] => 1
  | a :: rest => match plan a with
    | none => mass plan rest
    | some x => M.p a x * mass plan rest

/-- This filter acts on the final classical transcript only. -/
def mask [DecidableEq X] (plan : A → Option X) :
    List A → (List X → S → R) → List X → S → R
  | [], F => F
  | a :: rest, F => fun transcript =>
    match transcript with
    | [] => fun _ => 0
    | y :: ys =>
      match plan a with
      | none => mask plan rest (fun xs => F (y :: xs)) ys
      | some x =>
        if y = x then mask plan rest (fun xs => F (y :: xs)) ys else fun _ => 0

theorem step_zero (a : A) (x : X) (s : S) :
    M.step a x (fun _ => 0) s = 0 := by
  have h := M.homogeneous a x 0 M.unit s
  have hz : (fun t => (0 : R) * M.unit t) = (fun _ => 0) := by funext t; grind
  rw [hz] at h
  grind

theorem run_zero (plan : A → Option X) (ls : List A) :
    run M plan ls (fun _ _ => 0) = (fun _ => 0) := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    funext s
    rw [run]
    cases h : plan a with
    | some x => simp only [act, ih, step_zero]
    | none =>
      simp only [act, ih, step_zero]
      induction M.menu a with
      | nil => rfl
      | cons x xs ih' => rw [total, ih']; grind

/-- Arbitrary subset of interventions, any schedule, arbitrary final joint test.
No conditioning on a future measurement or division by a probability is needed. -/
theorem recorded_equals_forced [DecidableEq X] (plan : A → Option X)
    (valid : ∀ a x, plan a = some x → x ∈ M.menu a)
    (ls : List A) (F : List X → S → R) :
    run M (fun _ => none) ls (mask plan ls F) =
      (fun s => mass M plan ls * run M plan ls F s) := by
  induction ls generalizing F with
  | nil =>
    funext s
    simp only [run, mask, mass]
    grind
  | cons a rest ih =>
    funext s
    simp only [run, mass]
    cases h : plan a with
    | none =>
      simp only [act, mask, h, ih, M.homogeneous]
      rw [← total_scale]
      congr 1
      funext y
      grind
    | some x =>
      simp only [act, mask, h]
      rw [← total_select x
        (fun y => M.p a y * mass M plan rest *
          M.step a y (run M plan rest (fun ys => F (y :: ys))) s)
        (M.menu a) (M.nodup a) (valid a x h)]
      congr 1
      funext y
      by_cases hy : y = x
      · subst y
        simp only [↓reduceIte]
        rw [ih (fun xs => F (x :: xs)), M.homogeneous]
        grind
      · simp only [if_neg hy, run_zero, step_zero]
        grind

theorem fixed_effect (plan : A → Option X) (ls : List A) (e : S → R)
    (fixed : ∀ a ∈ ls, ∀ x, M.step a x e = e) :
    run M plan ls (fun _ => e) = e := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    have h₁ := fixed a (List.mem_cons_self ..)
    have h₂ := ih (fun b hb => fixed b (List.mem_cons_of_mem _ hb))
    funext s
    rw [run]
    cases h : plan a with
    | some x => simp only [act, h₂, h₁]
    | none =>
      simp only [act, h₂, h₁]
      have heq : (fun x => M.p a x * e s) = (fun x => e s * M.p a x) := by
        funext x
        grind
      rw [heq, total_scale, M.normalized]
      grind

theorem normalized_run (plan : A → Option X) (ls : List A) :
    run M plan ls (fun _ => M.unit) = M.unit :=
  fixed_effect M plan ls M.unit (fun a _ => M.unital a)

/-- In particular the selected settings have product weight at any input. -/
theorem recorded_mass [DecidableEq X] (plan : A → Option X)
    (valid : ∀ a x, plan a = some x → x ∈ M.menu a) (ls : List A) :
    run M (fun _ => none) ls (mask plan ls (fun _ => M.unit)) =
      (fun s => mass M plan ls * M.unit s) := by
  rw [recorded_equals_forced M plan valid, normalized_run]

/-- Tests on settings and on any other records preserved by all suffix
kernels are insensitive to a suffix of arbitrary replacements. -/
theorem prefix_invariance (plan : A → Option X)
    (pre post : List A) (F : List X → S → R)
    (fixed : ∀ a ∈ post, ∀ x xs, M.step a x (F xs) = F xs) :
    run M plan (pre ++ post) (fun xs => F (xs.take pre.length)) =
      run M plan pre F := by
  induction pre generalizing F with
  | nil =>
    simp only [List.nil_append, List.length_nil, List.take_zero]
    exact fixed_effect M plan post (F []) (fun a h x => fixed a h x [])
  | cons a rest ih =>
    simp only [List.cons_append, List.length_cons, run, List.take_succ_cons]
    congr 1
    funext x
    exact ih (fun xs => F (x :: xs)) (fun b hb y xs => fixed b hb y (x :: xs))

/-- Within the specified model class, agreement of the entire natural
record process identifies every supported forced process. The two
microscopic families may use different internal effects and dimensions. -/
theorem identify_forced [DecidableEq X] {T : Type} (N : Family A X T R)
    (plan : A → Option X)
    (vm : ∀ a x, plan a = some x → x ∈ M.menu a)
    (vn : ∀ a x, plan a = some x → x ∈ N.menu a)
    (ls : List A) (s : S) (t : T)
    (F : List X → S → R) (G : List X → T → R)
    (same : run M (fun _ => none) ls (mask plan ls F) s =
            run N (fun _ => none) ls (mask plan ls G) t)
    (massEq : mass M plan ls = mass N plan ls)
    (cancel : ∀ a b : R, mass M plan ls * a = mass M plan ls * b → a = b) :
    run M plan ls F s = run N plan ls G t := by
  rw [recorded_equals_forced M plan vm, recorded_equals_forced N plan vn,
    ← massEq] at same
  exact cancel _ _ same

/-- A fixed scalar at the present cut can pass through all later kernels. -/
theorem run_scale (plan : A → Option X) (ls : List A) (c : R)
    (F : List X → S → R) :
    run M plan ls (fun xs s => c * F xs s) =
      (fun s => c * run M plan ls F s) := by
  induction ls generalizing F with
  | nil => rfl
  | cons a rest ih =>
    funext s
    simp only [run]
    cases h : plan a with
    | some x =>
      simp only [act]
      rw [ih (fun xs => F (x :: xs)), M.homogeneous]
    | none =>
      simp only [act]
      rw [← total_scale]
      congr 1
      funext x
      rw [ih (fun xs => F (x :: xs)), M.homogeneous]
      grind

/-!
Adaptive policies. The argument 'seen' is a reverse-chronological transcript
to the left of the current cut. To implement q without a global scheduler,
q at a vertex must factor through records actually carried to that vertex,
with identical choices across equivalent orderings. No ability to inspect a
nonlocal transcript follows from the algebra. Nonnegative normalized q and
p are required for a probability interpretation.
-/
def adaptive (q : List X → A → X → R) (seen : List X) :
    List A → (List X → S → R) → S → R
  | [], F => F []
  | a :: rest, F => fun s =>
    total (fun x => q seen a x *
      M.step a x (adaptive q (x :: seen) rest (fun xs => F (x :: xs))) s) (M.menu a)

def likelihood (ratio : List X → A → X → R) (seen : List X) :
    List A → List X → R
  | [], _ => 1
  | _ :: _, [] => 1
  | a :: rest, x :: xs => ratio seen a x * likelihood ratio (x :: seen) rest xs

/-- Under support, a change of local probabilities may depend on prior
settings. Only the likelihood factors change, never the target kernels. -/
theorem adaptive_reweight (q ratio : List X → A → X → R)
    (support : ∀ seen a x, x ∈ M.menu a → q seen a x = M.p a x * ratio seen a x)
    (seen : List X) (ls : List A) (F : List X → S → R) :
    run M (fun _ => none) ls (fun xs s => likelihood ratio seen ls xs * F xs s) =
      adaptive M q seen ls F := by
  induction ls generalizing seen F with
  | nil =>
    funext s
    simp only [run, likelihood, adaptive]
    grind
  | cons a rest ih =>
    funext s
    simp only [run, act, likelihood, adaptive]
    apply total_congr
    intro x hx
    have reassoc : (fun xs t => ratio seen a x * likelihood ratio (x :: seen) rest xs *
        F (x :: xs) t) =
        (fun xs t => ratio seen a x * (likelihood ratio (x :: seen) rest xs *
          F (x :: xs) t)) := by
      funext xs t
      grind
    rw [reassoc, run_scale, ih (x :: seen) (fun xs => F (x :: xs)),
      M.homogeneous, support seen a x hx]
    grind

theorem adaptive_normalized (q : List X → A → X → R)
    (norm : ∀ seen a, total (q seen a) (M.menu a) = 1)
    (seen : List X) (ls : List A) :
    adaptive M q seen ls (fun _ => M.unit) = M.unit := by
  induction ls generalizing seen with
  | nil => rfl
  | cons a rest ih =>
    funext s
    simp only [adaptive, ih, M.unital]
    have heq : (fun x => q seen a x * M.unit s) =
        (fun x => M.unit s * q seen a x) := by
      funext x
      grind
    rw [heq, total_scale, norm]
    grind

/-! Adjacent swapping under a locally accessible policy. Settings may be
tagged by the site (take X to be a product, with distinct site menus). -/

theorem total_zero (xs : List X) : total (fun _ => (0 : R)) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total, ih]; grind

theorem total_add (f g : X → R) (xs : List X) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; grind

theorem total_swap (f : X → X → R) (xs ys : List X) :
    total (fun x => total (f x) ys) xs =
      total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp only [total, total_zero]
  | cons x xs ih =>
    simp only [total, ih]
    rw [total_add (f x) (fun y => total (fun z => f z y) xs)]

def Additive : Prop := ∀ a x (f g : S → R) s,
  M.step a x (fun t => f t + g t) s = M.step a x f s + M.step a x g s

theorem step_total (add : Additive M) (a : A) (x : X)
    (F : X → S → R) (ys : List X) (s : S) :
    M.step a x (fun t => total (fun y => F y t) ys) s =
      total (fun y => M.step a x (F y) s) ys := by
  induction ys with
  | nil => exact step_zero M a x s
  | cons y ys ih =>
    simp only [total]
    rw [add a x (F y) (fun t => total (fun z => F z t) ys), ih]

theorem adaptive_congr (q : List X → A → X → R) (seen seen' : List X)
    (ls : List A) (F : List X → S → R)
    (same : ∀ prior a, a ∈ ls → ∀ x,
      q (prior ++ seen) a x = q (prior ++ seen') a x) :
    adaptive M q seen ls F = adaptive M q seen' ls F := by
  induction ls generalizing seen seen' F with
  | nil => rfl
  | cons a rest ih =>
    funext s
    simp only [adaptive]
    apply total_congr
    intro x _
    have here : q seen a x = q seen' a x := same [] a (List.mem_cons_self ..) x
    rw [here, ih (x :: seen) (x :: seen') (fun xs => F (x :: xs))]
    intro prior b hb y
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      same (prior ++ [x]) b (List.mem_cons_of_mem _ hb) y

theorem adaptive_pair (add : Additive M) (q : List X → A → X → R)
    (seen : List X) (a b : A) (rest : List A) (F : List X → S → R) (s : S) :
    adaptive M q seen (a :: b :: rest) F s =
      total (fun x => total (fun y => q seen a x * q (x :: seen) b y *
        M.step a x (M.step b y
          (adaptive M q (y :: x :: seen) rest (fun xs => F (x :: y :: xs)))) s)
        (M.menu b)) (M.menu a) := by
  simp only [adaptive]
  apply total_congr
  intro x _
  rw [step_total M add a x (fun y t => q (x :: seen) b y * M.step b y
    (adaptive M q (y :: x :: seen) rest (fun xs => F (x :: y :: xs))) t)]
  rw [← total_scale]
  apply total_congr
  intro y _
  rw [M.homogeneous]
  grind

def flipPair : List X → List X
  | x :: y :: xs => y :: x :: xs
  | xs => xs

/-- A pair of sites can be swapped with no change to the joint test,
after matching the classical labels. They cannot read each other's inputs,
their kernels commute, and later policies cannot read an order difference. -/
theorem adaptive_swap (add : Additive M) (q : List X → A → X → R)
    (seen : List X) (a b : A) (rest : List A) (F : List X → S → R)
    (blindA : ∀ x ∈ M.menu a, ∀ y ∈ M.menu b, q (y :: seen) a x = q seen a x)
    (blindB : ∀ x ∈ M.menu a, ∀ y ∈ M.menu b, q (x :: seen) b y = q seen b y)
    (comm : ∀ x ∈ M.menu a, ∀ y ∈ M.menu b, ∀ f,
      M.step a x (M.step b y f) = M.step b y (M.step a x f))
    (later : ∀ x ∈ M.menu a, ∀ y ∈ M.menu b, ∀ prior c, c ∈ rest → ∀ z,
      q (prior ++ y :: x :: seen) c z = q (prior ++ x :: y :: seen) c z) :
    adaptive M q seen (a :: b :: rest) F =
      adaptive M q seen (b :: a :: rest) (fun xs => F (flipPair xs)) := by
  funext s
  rw [adaptive_pair M add, adaptive_pair M add, total_swap]
  apply total_congr
  intro y hy
  apply total_congr
  intro x hx
  simp only [flipPair]
  rw [blindA x hx y hy, blindB x hx y hy, comm x hx y hy,
    adaptive_congr M q (y :: x :: seen) (x :: y :: seen) rest _ (later x hx y hy)]
  grind

end Instruments
