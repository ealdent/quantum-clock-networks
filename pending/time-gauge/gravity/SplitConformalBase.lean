import SplitFlatPair

/-! # Finite mixed differences at a fixed central site -/
noncomputable section
namespace ADM.Split.FlatPair.Conformal
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost (Nearby)
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


def centered (s : Cell n) (u : Raw n) : Prop := ∀ a, u (s,a) = 0

def mixed (s : Cell n) (x : Raw n) (e : E) (u v : Raw n) : ℝ :=
  read (x + (u+v)) s e - read (x+u) s e - read (x+v) s e + read x s e

/-- An undifferentiated central expression. -/
def Fixed (s : Cell n) (e : E) : Prop :=
  ∀ x u : Raw n, centered s u → read (x+u) s e = read x s e

/-- A central factor of degree k at the two backgrounds. -/
def Ground (s : Cell n) (x y : Raw n) (t : ℝ) (k : ℕ) (e : E) : Prop :=
  Fixed s e ∧ read x s e = t^k * read y s e

/-- An affine function of the noncentral variables. -/
def Aff (s : Cell n) (x : Raw n) (e : E) : Prop :=
  ∀ u v : Raw n, centered s u → centered s v → mixed s x e u v = 0

/-- Degree of the linear increment under rescaling the central metric. -/
def Slope (s : Cell n) (x y : Raw n) (t : ℝ) (k : ℕ) (e : E) : Prop :=
  Aff s x e ∧ Aff s y e ∧ ∀ u : Raw n, centered s u →
    read (x+u) s e - read x s e = t^k * (read (y+u) s e - read y s e)

/-- Degree of the mixed difference under rescaling the central metric. -/
def Weight (s : Cell n) (x y : Raw n) (t : ℝ) (k : ℕ) (e : E) : Prop :=
  ∀ u v : Raw n, centered s u → centered s v →
    mixed s x e u v = t^k * mixed s y e u v

theorem minus (x : Raw n) (s : Cell n) (a b : E) :
    read x s (.sub a b) = read x s a - read x s b := rfl

variable {s : Cell n} {x y u v : Raw n} {a b : E} {t : ℝ} {k l : ℕ}

theorem centered.add (hu : centered s u) (hv : centered s v) : centered s (u+v) :=
  fun i => by rw [Pi.add_apply, hu, hv, add_zero]

theorem Fixed.mixed_zero (ha : Fixed s a) (x : Raw n) : Aff s x a := by
  intro u v hu hv
  rw [mixed, ha _ _ (hu.add hv), ha _ _ hu, ha _ _ hv]
  ring

theorem Fixed.mixed_left (ha : Fixed s a) (x : Raw n)
    (hu : centered s u) (hv : centered s v) :
    mixed s x (.mul a b) u v = read x s a * mixed s x b u v := by
  simp only [mixed, read_mul, ha _ _ (hu.add hv), ha _ _ hu, ha _ _ hv]
  ring

theorem Fixed.weight (ha : Fixed s a) (x y : Raw n) (t : ℝ) (k : ℕ) :
    Weight s x y t k a := by
  intro u v hu hv
  rw [ha.mixed_zero x _ _ hu hv, ha.mixed_zero y _ _ hu hv, mul_zero]

theorem Slope.weight (ha : Slope s x y t k a) (l : ℕ) : Weight s x y t l a := by
  intro u v hu hv
  rw [ha.1 _ _ hu hv, ha.2.1 _ _ hu hv, mul_zero]

theorem Ground.mul (ha : Ground s x y t k a) (hb : Ground s x y t l b) :
    Ground s x y t (k+l) (.mul a b) := by
  constructor
  · intro z h hh
    rw [read_mul, read_mul, ha.1 _ _ hh, hb.1 _ _ hh]
  rw [read_mul, read_mul, ha.2, hb.2, pow_add]
  ring

theorem Ground.add (ha : Ground s x y t k a) (hb : Ground s x y t k b) :
    Ground s x y t k (.add a b) := by
  constructor
  · intro z h hh
    rw [read_add, read_add, ha.1 _ _ hh, hb.1 _ _ hh]
  rw [read_add, read_add, ha.2, hb.2, mul_add]

theorem Ground.sub (ha : Ground s x y t k a) (hb : Ground s x y t k b) :
    Ground s x y t k (.sub a b) := by
  constructor
  · intro z h hh
    rw [minus, minus, ha.1 _ _ hh, hb.1 _ _ hh]
  rw [minus, minus, ha.2, hb.2, mul_sub]

theorem Ground.slope (ha : Ground s x y t k a) (hb : Slope s x y t l b) :
    Slope s x y t (k+l) (.mul a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv
    rw [ha.1.mixed_left x hu hv, hb.1 u v hu hv, mul_zero]
  · intro u v hu hv
    rw [ha.1.mixed_left y hu hv, hb.2.1 u v hu hv, mul_zero]
  intro u hu
  simp only [read_mul, ha.1 _ _ hu, ← mul_sub, hb.2.2 u hu, ha.2, pow_add]
  ring

theorem Ground.weight (ha : Ground s x y t k a) (hb : Weight s x y t l b) :
    Weight s x y t (k+l) (.mul a b) := by
  intro u v hu hv
  rw [ha.1.mixed_left x hu hv, ha.1.mixed_left y hu hv, hb u v hu hv, ha.2, pow_add]
  ring

#print axioms centered
#print axioms mixed
#print axioms Fixed
#print axioms Ground
#print axioms Aff
#print axioms Slope
#print axioms Weight
#print axioms minus
#print axioms centered.add
#print axioms Fixed.mixed_zero
#print axioms Fixed.mixed_left
#print axioms Fixed.weight
#print axioms Slope.weight
#print axioms Ground.mul
#print axioms Ground.add
#print axioms Ground.sub
#print axioms Ground.slope
#print axioms Ground.weight

end ADM.Split.FlatPair.Conformal
