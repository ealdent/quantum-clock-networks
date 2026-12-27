import Std

/-!
Full Walsh coefficient of a feedback normalization test.

Each i in I labels one trial with a single binary free setting and one
joint outcome y_i. For each trial i and laboratory j the function F i j
extracts a bit from the outcome. In a local application this bit must be
accessible at j, or set to false when absent. This is a physical premise.
At j the setting is the XOR of a local sign bit and all incoming bits.
The mass is the sum over joint outcomes of the product of trial weights
evaluated at those settings. The proof derives the full signed coefficient
and shows some choice of sign bits violates normalization if each trial
has a rectangular event whose weight differs between its two settings.

Scalars are exact rationals. The identity does not require probabilistic
side conditions. Outcome types may be encoded in a common inhabited type
and the finite list of outcomes may vary per trial. Lists enumerate
assignments with multiplicity. Use each lab once and each outcome once.
-/
namespace SignedFeedback
variable {V A B : Type}

def total : List A → (A → Rat) → Rat
  | [], _ => 0
  | a::t, f => f a + total t f

def times : List A → (A → Rat) → Rat
  | [], _ => 1
  | a::t, f => f a * times t f

theorem interchange (a b c d : Rat) :
    a * b * (c * d) = a * c * (b * d) := by
  rw [Rat.mul_assoc, ← Rat.mul_assoc b c, Rat.mul_comm b c,
    Rat.mul_assoc, Rat.mul_assoc]

theorem times_ext {I : List V} {f g : V → Rat} (h : ∀ i ∈ I, f i = g i) :
    times I f = times I g := by
  induction I with
  | nil => rfl
  | cons i t ih =>
    rw [times,times,h i (by simp),ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

theorem times_mul (I : List V) (f g : V → Rat) :
    times I (fun i => f i * g i) = times I f * times I g := by
  induction I with
  | nil => simp [times,Rat.mul_one]
  | cons i t ih =>
    rw [times,times,times,ih,interchange]

theorem transpose (I : List V) (J : List A) (h : V → A → Rat) :
    times I (fun i => times J (h i)) =
    times J (fun j => times I (fun i => h i j)) := by
  induction I with
  | nil =>
    induction J with
    | nil => rfl
    | cons j t ih => simp only [times] at *; rw [Rat.one_mul, ← ih]
  | cons i t ih => simp only [times, ih,times_mul]

theorem total_mul (I : List V) (c : Rat) (f : V → Rat) :
    total I (fun i => c * f i) = c * total I f := by
  induction I with
  | nil => simp [total, Rat.mul_zero]
  | cons i t ih => rw [total,total,ih,Rat.mul_add]

theorem total_add (I : List V) (f g : V → Rat) :
    total I (fun i => f i + g i) = total I f + total I g := by
  induction I with
  | nil => simp [total, Rat.add_zero]
  | cons i t ih =>
    rw [total,total,total,ih,Rat.add_assoc,Rat.add_assoc,Rat.add_left_comm (g i)]

theorem total_zero (I : List V) : total I (fun _ => 0) = 0 := by
  induction I with
  | nil => rfl
  | cons i t ih => rw [total,ih,Rat.zero_add]

variable [DecidableEq V] [Inhabited A]

def put (i : V) (a : A) (x : V → A) (j : V) : A :=
  if j=i then a else x j

/-- Repeated finite sums over independent coordinates. -/
def sigmaGrid : List V → (V → List A) → ((V → A) → Rat) → Rat
  | [], _, f => f (fun _ => default)
  | i::t, D, f => total (D i) (fun a => sigmaGrid t D (fun x => f (put i a x)))

theorem grid_mul (I : List V) (D : V → List A) (c : Rat) (f : (V → A) → Rat) :
    sigmaGrid I D (fun x => c * f x) = c * sigmaGrid I D f := by
  induction I generalizing f with
  | nil => rfl
  | cons i t ih => simp only [sigmaGrid,ih,total_mul]

theorem grid_add (I : List V) (D : V → List A) (f g : (V → A) → Rat) :
    sigmaGrid I D (fun x => f x + g x) = sigmaGrid I D f + sigmaGrid I D g := by
  induction I generalizing f g with
  | nil => rfl
  | cons i t ih => simp only [sigmaGrid,ih,total_add]

theorem grid_zero (I : List V) (D : V → List A) :
    sigmaGrid I D (fun _ => 0) = 0 := by
  induction I with
  | nil => rfl
  | cons i t ih => simp only [sigmaGrid,ih,total_zero]

theorem grid_total (I : List V) (D : V → List A) (J : List B)
    (f : (V → A) → B → Rat) :
    sigmaGrid I D (fun x => total J (f x)) =
    total J (fun b => sigmaGrid I D (fun x => f x b)) := by
  induction J with
  | nil => exact grid_zero I D
  | cons b t ih => simp only [total,grid_add,ih]

theorem grid_comm [Inhabited B] (I J : List V) (D : V → List A) (E : V → List B)
    (f : (V → A) → (V → B) → Rat) :
    sigmaGrid I D (fun x => sigmaGrid J E (f x)) =
    sigmaGrid J E (fun y => sigmaGrid I D (fun x => f x y)) := by
  induction J generalizing f with
  | nil => rfl
  | cons j t ih =>
    simp only [sigmaGrid]
    rw [grid_total]
    simp only [ih]

theorem grid_product (I : List V) (nd : I.Nodup) (D : V → List A)
    (k : V → A → Rat) :
    sigmaGrid I D (fun x => times I (fun i => k i (x i))) =
    times I (fun i => total (D i) (k i)) := by
  induction I with
  | nil => rfl
  | cons i t ih =>
    have split (a : A) (x : V → A) :
        times (i::t) (fun j => k j (put i a x j)) =
        k i a * times t (fun j => k j (x j)) := by
      rw [times]
      congr 1
      · simp [put]
      · exact times_ext fun j hj => by
          have ne : j ≠ i := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hj)
          simp [put,ne]
    rw [sigmaGrid]
    conv => rhs; rw [times]
    simp only [split,grid_mul,ih (List.nodup_cons.mp nd).2]
    rw [Rat.mul_comm,← total_mul]
    exact congrArg _ (funext fun a => Rat.mul_comm _ _)

def sign (b : Bool) : Rat := if b then -1 else 1

def parity : List V → (V → Bool) → Bool
  | [], _ => false
  | i::t, f => f i ^^ parity t f

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  have negneg (x : Rat) : - -x = x :=
    Rat.add_right_cancel (-x) ((Rat.neg_add_cancel _).trans (Rat.add_neg_cancel _).symm)
  cases a <;> cases b <;> simp [sign, Rat.neg_mul, Rat.one_mul,negneg]

omit [DecidableEq V] in
theorem sign_parity (I : List V) (f : V → Bool) :
    sign (parity I f) = times I (fun i => sign (f i)) := by
  induction I with
  | nil => rfl
  | cons i t ih => rw [parity,sign_xor,times,ih]

theorem shift (r : Bool) (p : Bool → Rat) :
    total [false,true] (fun b => sign b * p (b ^^ r)) =
    sign r * total [false,true] (fun b => sign b * p b) := by
  cases r
  · simp [total,sign,Rat.one_mul]
  · have negneg (a : Rat) : - -a = a :=
      Rat.add_right_cancel (-a) ((Rat.neg_add_cancel _).trans (Rat.add_neg_cancel _).symm)
    simp [total,sign,Rat.one_mul,Rat.add_zero,Rat.mul_add,Rat.neg_mul,negneg,Rat.add_comm]

def bits (_i : V) : List Bool := [false,true]
def incoming (I : List V) (F : V → V → A → Bool) (y : V → A) (j : V) : Bool :=
  parity I (fun i => F i j (y i))

def mass (I : List V) (D : V → List A)
    (p : V → Bool → A → Rat) (F : V → V → A → Bool) (z : V → Bool) :=
  sigmaGrid I D (fun y =>
    times I (fun i => p i (z i ^^ incoming I F y i) (y i)))

def moment (I : List V) (D : V → List A)
    (p : V → Bool → A → Rat) (F : V → V → A → Bool) (i : V) :=
  total (D i) (fun a =>
    times I (fun j => sign (F i j a)) *
      total [false,true] (fun u => sign u * p i u a))

omit [Inhabited A] in
theorem fixed_outcome (I : List V) (nd : I.Nodup)
    (p : V → Bool → A → Rat) (F : V → V → A → Bool) (y : V → A) :
    sigmaGrid I bits (fun z =>
      times I (fun i => sign (z i)) *
      times I (fun i => p i (z i ^^ incoming I F y i) (y i))) =
    times I (fun i =>
      times I (fun j => sign (F i j (y i))) *
      total [false,true] (fun u => sign u * p i u (y i))) := by
  simp only [← times_mul]
  rw [grid_product I nd bits (fun i b => sign b * p i (b ^^ incoming I F y i) (y i))]
  have move (i : V) :
      total (bits i) (fun b => sign b * p i (b ^^ incoming I F y i) (y i)) =
      sign (incoming I F y i) *
        total [false,true] (fun u => sign u * p i u (y i)) :=
    shift (incoming I F y i) (fun b => p i b (y i))
  simp only [move]
  simp only [incoming,sign_parity,times_mul]
  exact congrArg (fun x => x * times I (fun i => total [false,true] (fun u => sign u * p i u (y i))))
    (transpose I I (fun j i => sign (F i j (y i))))

theorem full_coefficient (I : List V) (nd : I.Nodup) (D : V → List A)
    (p : V → Bool → A → Rat) (F : V → V → A → Bool) :
    sigmaGrid I bits (fun z => times I (fun i => sign (z i)) * mass I D p F z) =
      times I (moment I D p F) := by
  simp only [mass,← grid_mul]
  rw [grid_comm]
  simp only [fixed_outcome I nd p F]
  exact grid_product I nd D (fun i a => times I (fun j => sign (F i j a)) *
    total [false,true] (fun u => sign u * p i u a))

omit [DecidableEq V] in
theorem times_ne_zero (I : List V) (f : V → Rat) (h : ∀ i ∈ I, f i ≠ 0) :
    times I f ≠ 0 := by
  induction I with
  | nil =>
    intro eq
    have wrong : (1 : Int) = 0 := congrArg Rat.num eq
    contradiction
  | cons i t ih =>
    rw [times,ne_eq,Rat.mul_eq_zero]
    exact fun hn => hn.elim (h i (by simp))
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem cancellation (I : List V) (nd : I.Nodup) (ne : I ≠ []) :
    sigmaGrid I bits (fun z => times I (fun i => sign (z i))) = 0 := by
  rw [grid_product I nd bits (fun _ b => sign b)]
  cases I with
  | nil => contradiction
  | cons i t =>
    have zero : total (bits i) sign = 0 := by
      simp [bits,total,sign,Rat.add_zero,Rat.add_neg_cancel]
    rw [times,zero,Rat.zero_mul]

theorem normalization_failure (I : List V) (nd : I.Nodup) (ne : I ≠ [])
    (D : V → List A) (p : V → Bool → A → Rat) (F : V → V → A → Bool)
    (nz : ∀ i ∈ I, moment I D p F i ≠ 0) :
    ∃ z, mass I D p F z ≠ 1 := by
  apply Classical.byContradiction
  intro hn
  have one (z) : mass I D p F z = 1 :=
    Classical.byContradiction fun bad => hn ⟨z,bad⟩
  have h := full_coefficient I nd D p F
  simp only [one,Rat.mul_one,cancellation I nd ne] at h
  exact times_ne_zero I _ nz h.symm

/-- Failure bit false indicates membership in the local test event. -/
def gate (b : Bool) : Rat := if b then 0 else 1

omit [Inhabited A] in
theorem gate_choice (D : List A) (g : A → Bool) (w : A → Rat)
    (nz : total D (fun a => gate (g a) * w a) ≠ 0) :
    ∃ f : A → Bool, (f = g ∨ f = (fun _ => false)) ∧
      total D (fun a => sign (f a) * w a) ≠ 0 := by
  by_cases wn : total D w = 0
  · refine ⟨g,.inl rfl,?_⟩
    intro hz
    have split (b : Bool) (q : Rat) :
        (1+1) * (gate b * q) = sign b * q + q := by
      cases b <;> simp [gate,sign,Rat.one_mul,Rat.zero_mul,Rat.mul_zero,Rat.add_mul,
        Rat.neg_mul,Rat.neg_add_cancel]
    have eq : (1+1) * total D (fun a => gate (g a) * w a) = 0 := by
      rw [← total_mul]
      simp only [split,total_add,hz,wn,Rat.add_zero]
    have two : (1 : Rat)+1 ≠ 0 := by
      intro h
      have bad : (2 : Int) = 0 := congrArg Rat.num ((Rat.natCast_add 1 1).trans h)
      contradiction
    exact (Rat.mul_eq_zero.mp eq).elim two nz
  · exact ⟨fun _ => false,.inr rfl,by simpa only [show sign false = 1 from rfl,Rat.one_mul]⟩

omit [Inhabited A] in
theorem select_signs (I : List V) (nd : I.Nodup) (D : List A)
    (g : V → A → Bool) (w : A → Rat)
    (nz : total D (fun a => times I (fun j => gate (g j a)) * w a) ≠ 0) :
    ∃ F : V → A → Bool, (∀ j ∈ I, F j = g j ∨ F j = (fun _ => false)) ∧
      total D (fun a => times I (fun j => sign (F j a)) * w a) ≠ 0 := by
  induction I generalizing w with
  | nil => exact ⟨g,fun _ _ => .inl rfl,nz⟩
  | cons i t ih =>
    have twist (a b c : Rat) : a * b * c = b * (a * c) := by
      rw [Rat.mul_comm a b,Rat.mul_assoc]
    have tail : total D (fun a => times t (fun j => gate (g j a)) *
        (gate (g i a) * w a)) ≠ 0 := by
      simpa only [times,twist] using nz
    obtain ⟨F,acc,chosen⟩ := ih (List.nodup_cons.mp nd).2
      (fun a => gate (g i a) * w a) tail
    have base : total D (fun a =>
        gate (g i a) * (times t (fun j => sign (F j a)) * w a)) ≠ 0 := by
      have swap (a b c : Rat) : a * (b * c) = b * (a * c) := by
        rw [← Rat.mul_assoc,twist]
      simp only [swap (gate (g i _))]
      exact chosen
    obtain ⟨f,ok,hit⟩ := gate_choice D (g i)
      (fun a => times t (fun j => sign (F j a)) * w a) base
    let H := fun j => if j=i then f else F j
    have hH (j) (hj : j ∈ t) : H j = F j := by
      have ne : j ≠ i := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hj)
      simp [H,ne]
    have hi : H i = f := by simp [H]
    refine ⟨H,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | inTail
      · rw [hi]; exact ok
      · rw [hH j inTail]; exact acc j inTail
    · have keep (a : A) : times t (fun j => sign (H j a)) =
          times t (fun j => sign (F j a)) :=
        times_ext fun j hj => by rw [hH j hj]
      simpa only [times,hi,keep,Rat.mul_assoc] using hit

/-- The total mass of the rectangular event where no local bit flags a failure. -/
def eventMass (I : List V) (D : V → List A)
    (p : V → Bool → A → Rat) (g : V → V → A → Bool) (i : V) (u : Bool) :=
  total (D i) (fun a => times I (fun j => gate (g i j a)) * p i u a)

omit [Inhabited A] [DecidableEq V] in
theorem total_neg (D : List A) (f : A → Rat) :
    total D (fun a => -f a) = -total D f := by
  simpa only [Rat.neg_mul,Rat.one_mul] using total_mul D (-1) f

/-- From one changed rectangular event per trial to a deterministic local
sign choice and feedback mass different from one. Each selected bit is
either its given local failure flag or the constant false. -/
theorem event_failure (I : List V) (nd : I.Nodup) (ne : I ≠ [])
    (D : V → List A) (p : V → Bool → A → Rat) (g : V → V → A → Bool)
    (changes : ∀ i ∈ I, eventMass I D p g i false ≠ eventMass I D p g i true) :
    ∃ F : V → V → A → Bool, (∀ i ∈ I, ∀ j ∈ I, F i j = g i j ∨ F i j = (fun _ => false)) ∧
       ∃ z, mass I D p F z ≠ 1 := by
  let w (i : V) (a : A) := total [false,true] (fun u => sign u * p i u a)
  have per (i : V) (hi : i ∈ I) :
      ∃ F : V → A → Bool, (∀ j ∈ I, F j = g i j ∨ F j = (fun _ => false)) ∧
        total (D i) (fun a => times I (fun j => sign (F j a)) * w i a) ≠ 0 := by
    apply select_signs I nd
    intro zero
    apply changes i hi
    apply Rat.add_right_cancel (-eventMass I D p g i true)
    rw [Rat.add_neg_cancel]
    simp only [w,total,show sign false = 1 from rfl,show sign true = -1 from rfl,
      Rat.one_mul,Rat.neg_mul,Rat.add_zero,Rat.mul_add,Rat.mul_neg,total_add,total_neg] at zero
    exact zero
  classical
  let F (i : V) := if hi : i ∈ I then Classical.choose (per i hi) else g i
  refine ⟨F,?_,normalization_failure I nd ne D p F ?_⟩
  · intro i hi
    simp only [F,dif_pos hi]
    exact (Classical.choose_spec (per i hi)).1
  · intro i hi
    simp only [moment,F,dif_pos hi]
    exact (Classical.choose_spec (per i hi)).2
#print axioms interchange
#print axioms times_ext
#print axioms times_mul
#print axioms transpose
#print axioms total_mul
#print axioms total_add
#print axioms total_zero
#print axioms grid_mul
#print axioms grid_add
#print axioms grid_zero
#print axioms grid_total
#print axioms grid_comm
#print axioms grid_product
#print axioms sign_xor
#print axioms sign_parity
#print axioms shift
#print axioms fixed_outcome
#print axioms full_coefficient
#print axioms times_ne_zero
#print axioms cancellation
#print axioms normalization_failure
#print axioms gate_choice
#print axioms select_signs
#print axioms total_neg
#print axioms event_failure
end SignedFeedback
