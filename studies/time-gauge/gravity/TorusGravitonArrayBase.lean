import TorusGravitonJointEffects

/-! # A finite array of binomial effects on one physical state -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.ArrayMeter
open AntiWick.Infinite (End)
open Sample (Hilbert ev ev_eq Positive raw)
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : ι → End} {m : ℕ} {x : Hilbert} {η : ℝ}

abbrev Outcome (ι : Type*) (m : ℕ) := ι → Fin (m+1)

def word (s : List ι) (F : ι → End) : End := (s.map F).prod

section
omit [Fintype ι] [DecidableEq ι]

theorem word_nil (F : ι → End) : word [] F = 1 := rfl

theorem word_cons (i : ι) (s : List ι) (F : ι → End) :
    word (i::s) F = F i * word s F := by rw [word,List.map_cons,List.prod_cons]; rfl

theorem word_congr {s : List ι} {F G : ι → End} (he : ∀ i ∈ s, F i = G i) :
    word s F = word s G := by rw [word,word,List.map_congr_left he]

theorem word_one (s : List ι) : word s (fun _ => 1) = 1 := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [word_cons,ih,mul_one]

end

/-- A fixed order of multiplication suffices for the marginal identities.
Under the compatibility hypotheses the effects commute. -/
def measurement (K : ι → End) (m : ℕ) (p : Outcome ι m) : End :=
  word univ.toList (fun i => Sample.measurement (K i) m (p i))

def prob (K : ι → End) (m : ℕ) (x : Hilbert) (p : Outcome ι m) : ℝ :=
  ev x (measurement K m p)

def event (K : ι → End) (m : ℕ) (S : Finset (Outcome ι m)) : End :=
  ∑ p ∈ S, measurement K m p

def bad (m : ℕ) (y : ι → ℝ) (η : ℝ) : Finset (Outcome ι m) :=
  univ.filter fun p => ∃ i, η ≤ |raw m (p i) - y i|

def failure (K : ι → End) (m : ℕ) (x : Hilbert) (y : ι → ℝ) (η : ℝ) : ℝ :=
  ev x (event K m (bad m y η))

theorem mem_bad {y : ι → ℝ} {p : Outcome ι m} :
    p ∈ bad m y η ↔ ∃ i, η ≤ |raw m (p i) - y i| := by
  simp only [bad,mem_filter,mem_univ,true_and]

#print axioms measurement
#print axioms event
#print axioms failure
#print axioms mem_bad

end ADM.Quantum.Osgood.Pair.ArrayMeter
