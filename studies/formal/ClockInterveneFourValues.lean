import Formal.ClockInterveneTenRungs

/-! Sharp worst-case local output alphabet for one deterministic
record per site. Even the same stationary state can pass both the
complete trit test and every coarsening (including skipping a site). -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

namespace Rungs

def step (x : Bool) : ℝ := if x then 3 else 0
def ladder (x : Fin 10) : ℝ := x.val

theorem spaced : Function.Injective step := by
  intro a b
  cases a <;> cases b <;> norm_num [step]

theorem same_trits (f g : Label) :
    RoomFor (required step) (sumLaw ladder ladder) (paired f g) := by
  obtain ⟨a,b,c,d,e,p,q⟩ := trits f g
  refine ⟨ladder a + ladder b,(f a,g b),?_⟩
  intro i
  cases i
  · exact ⟨(a,b),by norm_num [required,step,sumLaw],rfl⟩
  refine ⟨(c,d),?_,by simp [paired,p,q]⟩
  have z : ladder a + ladder b = ladder c + ladder d + 6 := by
    unfold ladder
    exact_mod_cast e
  norm_num [required,step,sumLaw]
  linarith

theorem three_fail (f g : Label) : CanPass step (sumLaw ladder ladder) (paired f g) :=
  (record_iff spaced _).mpr (same_trits f g)

theorem four_succeed :
    ∃ f g : Fin 10 → Fin 4, ¬ CanPass step (sumLaw ladder ladder) (paired f g) := by
  have k : step false < step true := by norm_num [step]
  exact ⟨band (required step true - required step false) ∘ ladder,
    band (required step true - required step false) ∘ ladder,
    four_each ladder ladder spaced k⟩

end Rungs

variable {X Y K A : Type}

def enabled [Inhabited K] (a : Bool) (f : X → K) (x : X) :=
  if a then f x else default

def switches [Inhabited K] (f : X → K) (g : Y → K) (a b : Bool) :=
  paired (enabled a f) (enabled b g)

theorem weaker_switches [Inhabited K] (f : X → K) (g : Y → K) (a b : Bool) :
    Weaker (paired f g) (switches f g a b) := by
  intro m n h
  obtain ⟨u,v⟩ := Prod.mk.inj h
  simp [switches,paired,enabled,u,v]

theorem together [Inhabited K] (f : X → K) (g : Y → K) :
    switches f g true true = paired f g := by
  funext m
  simp [switches,paired,enabled]

/-- Each label is written by a local operation on its link. The two
changes have no need for a shared random variable or communication. -/
theorem separately (f : X → K) (g : Y → K) (ρ : Table (A × X × Y)) :
    sealed (paired f g) ρ =
    sealed (fun m => f m.1) (sealed (fun m => g m.2) ρ) := by
  funext x y
  by_cases e : f x.2.1 = f y.2.1 <;> by_cases d : g x.2.2 = g y.2.2 <;>
    simp [sealed,paired,e,d,Prod.mk.injEq]

/-- The energy on a link can have arbitrarily many labels inside one
band. The four-label write itself preserves that energy. -/
theorem two_bits [Fintype X] (E : X → ℝ) (δ : ℝ) (a : Bool) :
    Isometry (write (enabled a (band δ ∘ E))) ∧
    Conserves E E (fun _ => 0) (write (enabled a (band δ ∘ E))) :=
  ⟨writes_once _,writes_energy _ _⟩

end ClockNetwork.Intervene.Carrier
