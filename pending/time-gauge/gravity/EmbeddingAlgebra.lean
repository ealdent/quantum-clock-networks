import JetProlong
import EmbeddingMetric

/-!
# Quantum deformations of spacelike Schwarzschild embeddings

Take the linear generators of deformations of an embedding in the fixed
positive-mass spacetime. Both null coordinates and every one of their radial
derivatives vary. All operators act on the same smooth cylindrical functions.
The input smearings are external. The output shift depends on the fields.

These are the embedding generators. The unreduced ADM generator also has
a term quadratic in the null momenta, absent from this representation.
-/

noncomputable section
namespace Schwarzschild.EmbeddingAlgebra
open Filter JetTest Frame NullMetric
open scoped Topology ContDiff

abbrev Mass := {m : ℝ // 0 < m}
abbrev Profile := {f : ℝ → ℝ // ContDiff ℝ ∞ f}

structure Smear where
  N : Profile
  S : Profile

def Smear.data (X : Smear) (r : ℝ) : Descriptor :=
  ⟨X.N.val r, X.S.val r, deriv X.N.val r, deriv X.S.val r⟩

variable {I : Type} [Finite I]

/-- A finite collection of spheres with arbitrary higher derivatives.
One chart covers both horizons and their intersection. -/
def patch (I : Type) [Finite I] : Patch (Index I) where
  good := {x | ∀ i, x (atJet i false 0) * x (atJet i true 0) < 1 ∧
    x (atJet i false 1) < 0 ∧ 0 < x (atJet i true 1)}
  line := by
    intro x hx d
    apply eventually_all.mpr
    intro i
    obtain ⟨h, u, v⟩ := hx i
    have c := (line_coord x d (atJet i false 0)).continuousAt.mul
      (line_coord x d (atJet i true 0)).continuousAt
    exact (c.eventually (gt_mem_nhds (by simpa using h))).and
      (((line_coord x d (atJet i false 1)).continuousAt.eventually
        (gt_mem_nhds (by simpa using u))).and
      ((line_coord x d (atJet i true 1)).continuousAt.eventually
        (lt_mem_nhds (by simpa using v))))

def product (i : I) (x : Jets I) := x (atJet i false 0) * x (atJet i true 0)

def point (m : Mass) (i : I) (x : Jets I) : Point where
  w := w m (product i x)
  u := x (atJet i false 1)
  v := x (atJet i true 1)

def jet (m : Mass) (i : I) (x : Jets I) : Jet where
  p := point m i x
  wU := deriv (w m) (product i x) * x (atJet i true 0)
  wV := deriv (w m) (product i x) * x (atJet i false 0)
  ur := x (atJet i false 2)
  vr := x (atJet i true 2)

variable {x : Jets I}

theorem spacelike (m : Mass) (i : I) (hx : x ∈ (patch I).good) :
    (point m i x).spacelike := by
  obtain ⟨h, u, v⟩ := hx i
  exact mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (w_pos m.property h)) u) v

theorem smooth_w (m : Mass) (i : I) : Test (patch I) (fun x => (point m i x).w) :=
  ((Test.coord (atJet i false 0)).mul (Test.coord (atJet i true 0))).apply (w m)
    (fun _ h => w_smooth m (h i).1)

theorem smooth_L (m : Mass) (i : I) : Test (patch I) (fun x => (point m i x).L) :=
  (((smooth_w m i).neg.mul (.coord (atJet i false 1))).mul (.coord (atJet i true 1))).sqrt
    (fun _ hx => (spacelike m i hx).ne')

/-- A coefficient may depend on all the jets, including the induced metric. -/
abbrev Coeff (I : Type) := I → Jets I → ℝ
def Smooth (A : Coeff I) := ∀ i, Test (patch I) (A i)
def external (f : Profile) (i : I) (x : Jets I) := f.val (x (label i))

theorem smooth_external (f : Profile) : Smooth (I := I) (external f) :=
  fun i => (Test.coord (label i)).apply f.val (fun _ _ => f.property.contDiffAt)

def component : Bool → ℝ × ℝ → ℝ
  | false => Prod.fst
  | true => Prod.snd

def displacement (m : Mass) (N S : Coeff I) (i : I) (b : Bool) (x : Jets I) : ℝ :=
  component b ((point m i x).velocity (N i x) (S i x))

theorem smooth_displacement (m : Mass) {N S : Coeff I} (n : Smooth N) (s : Smooth S) :
    Regular (patch I) (displacement m N S) := by
  intro i b
  have q := (n i).div (smooth_L m i) (fun _ hx => ((point m i _).length_pos (spacelike m i hx)).ne')
  cases b
  · exact ((s i).sub q).mul (.coord (atJet i false 1))
  · exact ((s i).add q).mul (.coord (atJet i true 1))

def move (m : Mass) (X : Smear) : Head I := displacement m (external X.N) (external X.S)

theorem regular_move (m : Mass) (X : Smear) : Regular (patch I) (move m X) :=
  smooth_displacement m (smooth_external X.N) (smooth_external X.S)

/-- Differential of the metric data in an arbitrary field direction. -/
def variation (m : Mass) (i : I) (x d : Jets I) : Point :=
  ⟨(jet m i x).wU * d (atJet i false 0) + (jet m i x).wV * d (atJet i true 0),
    d (atJet i false 1), d (atJet i true 1)⟩

theorem vary_w (m : Mass) (i : I) (hx : x ∈ (patch I).good) (P : Vector (Index I)) :
    δ P (fun y => (point m i y).w) x = (variation m i x (P x)).w := by
  have u := Test.coord (K := patch I) (atJet i false 0)
  have v := Test.coord (K := patch I) (atJet i true 0)
  dsimp only [point, product]
  rw [(u.mul v).δ_apply (f := w m) (fun _ hy => w_smooth m (hy i).1) hx,
    u.δ_mul v hx, δ_coord, δ_coord]
  dsimp [variation, jet, product]
  ring

/-- True lapse variation, including the derivative of 1/Λ.
The radial label changes only for a radial total derivative. -/
theorem vary (m : Mass) (X : Smear) (i : I) (b : Bool) (hx : x ∈ (patch I).good)
    (P : Vector (Index I)) :
    let d := X.data (x (label i))
    δ P (move m X i b) x =
      component b ((point m i x).change (variation m i x (P x)) d.N d.S
        (d.Nr * P x (label i)) (d.Sr * P x (label i))) := by
  have hw := (smooth_w m i).line hx P
  rw [vary_w m i hx P] at hw
  have hn := (smooth_external X.N i).line hx P
  have hs := (smooth_external X.S i).line hx P
  have e (f : Profile) : δ P (external f i) x = deriv f.val (x (label i)) * P x (label i) := by
    unfold external
    rw [(Test.coord (K := patch I) (label i)).δ_apply (f := f.val)
      (fun _ _ => f.property.contDiffAt) hx, δ_coord]
  rw [e] at hn hs
  obtain ⟨a, c⟩ := Point.differential hw (line_coord x (P x) (atJet i false 1))
    (line_coord x (P x) (atJet i true 1)) hn hs
    (by simp only [zero_smul, add_zero]; exact spacelike m i hx)
  simp only [zero_smul, add_zero] at a c
  cases b
  · exact a.deriv
  · exact c.deriv

theorem vary_radial (m : Mass) (X : Smear) (i : I) (b : Bool) (hx : x ∈ (patch I).good) :
    let d := X.data (x (label i))
    δ radial (move m X i b) x =
      component b ((point m i x).change (jet m i x).radial d.N d.S d.Nr d.Sr) := by
  rw [vary m X i b hx]
  simp only [show radial x (label i) = 1 from rfl, mul_one]
  rfl

theorem vary_move (m : Mass) (X : Smear) (i : I) (hx : x ∈ (patch I).good) :
    variation m i x (prolong (move m X) x) = (jet m i x).vary (X.data (x (label i))) := by
  unfold variation
  rw [show prolong (move m X) x (atJet i false 1) = δ radial (move m X i false) x from rfl,
    show prolong (move m X) x (atJet i true 1) = δ radial (move m X i true) x from rfl,
    vary_radial m X i false hx, vary_radial m X i true hx]
  rfl

/-- Derivation on the test algebra gives the actual moving-frame response. -/
theorem response (m : Mass) (X Y : Smear) (i : I) (b : Bool) (hx : x ∈ (patch I).good) :
    δ (prolong (move m Y)) (move m X i b) x =
      component b ((jet m i x).response (X.data (x (label i))) (Y.data (x (label i)))) := by
  rw [vary m X i b hx, vary_move m Y i hx]
  simp only [show prolong (move m Y) x (label i) = 0 from rfl, mul_zero]
  rfl

/-- All four smearing functions of X and Y are independent smooth profiles. -/
def outN (X Y : Smear) (i : I) (x : Jets I) :=
  bracketN (X.data (x (label i))) (Y.data (x (label i)))

def outS (m : Mass) (X Y : Smear) (i : I) (x : Jets I) :=
  bracketS (point m i x).L (X.data (x (label i))) (Y.data (x (label i)))

def output (m : Mass) (X Y : Smear) : Head I :=
  displacement m (outN X Y) (outS m X Y)

def prime (f : Profile) : Profile := ⟨deriv f.val, (contDiff_infty_iff_deriv.mp f.property).2⟩

theorem regular_N (X Y : Smear) : Smooth (I := I) (outN X Y) :=
  fun i => ((smooth_external X.S i).mul (smooth_external (prime Y.N) i)).sub
    ((smooth_external Y.S i).mul (smooth_external (prime X.N) i))

theorem regular_S (m : Mass) (X Y : Smear) : Smooth (I := I) (outS m X Y) := by
  intro i
  have pair (s t : Profile) :=
    ((smooth_external s i).mul (smooth_external (prime t) i)).sub
      ((smooth_external t i).mul (smooth_external (prime s) i))
  have l2 : Test (patch I) (fun y => (point m i y).L ^ 2) :=
    ((smooth_L m i).mul (smooth_L m i)).congr (fun _ _ => (sq _).symm)
  exact (pair X.S Y.S).add ((pair X.N Y.N).div l2
    (fun _ hy => pow_ne_zero _ ((point m i _).length_pos (spacelike m i hy)).ne'))

theorem regular_output (m : Mass) (X Y : Smear) : Regular (patch I) (output m X Y) :=
  smooth_displacement m (regular_N X Y) (regular_S m X Y)

/-- The commutator at order zero comes from direct differentiation. -/
theorem at_zero (m : Mass) (X Y : Smear) :
    AtZero (patch I) (move m X) (move m Y) (output m X Y) := by
  intro i b y hy
  rw [response m X Y i b hy, response m Y X i b hy]
  have e := bracket (jet m i y) (spacelike m i hy) (X.data (y (label i))) (Y.data (y (label i)))
  cases b
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

abbrev Domain (I : Type) [Finite I] := Wave (patch I)

def generator (m : Mass) (X : Smear) : Module.End ℂ (Domain I) :=
  momentum (regular_move m X).field

def result (m : Mass) (X Y : Smear) : Module.End ℂ (Domain I) :=
  momentum (regular_output m X Y).field

/-- Full quantum deformation bracket. No constraint is imposed on ψ.
The first-order generators differentiate the coefficients of one another. -/
theorem commutator (m : Mass) (X Y : Smear) (ψ : Domain I) :
    generator m X (generator m Y ψ) - generator m Y (generator m X ψ) =
      Complex.I • result m X Y ψ :=
  quantize (regular_move m X) (regular_move m Y) (regular_output m X Y) (at_zero m X Y) ψ

def zero : Profile := ⟨fun _ => 0, contDiff_const⟩

def wronskian (f g : Profile) : Profile :=
  ⟨fun r => f.val r * deriv g.val r - g.val r * deriv f.val r,
    (f.property.mul (prime g).property).sub (g.property.mul (prime f).property)⟩

def transport (f g : Profile) : Profile :=
  ⟨fun r => f.val r * deriv g.val r, f.property.mul (prime g).property⟩

def D (m : Mass) (S : Profile) : Module.End ℂ (Domain I) := generator m ⟨zero, S⟩
def H (m : Mass) (N : Profile) : Module.End ℂ (Domain I) := generator m ⟨N, zero⟩

/-- The shift coefficient uses the inverse radial metric of the current embedding. -/
def raised (m : Mass) (f : Profile) (i : I) (y : Jets I) :=
  f.val (y (label i)) / (point m i y).L ^ 2

theorem regular_raised (m : Mass) (f : Profile) : Smooth (I := I) (raised m f) := by
  intro i
  have l2 : Test (patch I) (fun y => (point m i y).L ^ 2) :=
    ((smooth_L m i).mul (smooth_L m i)).congr (fun _ _ => (sq _).symm)
  exact (smooth_external f i).div l2
    (fun _ hy => pow_ne_zero _ ((point m i _).length_pos (spacelike m i hy)).ne')

/-- Field-dependent shift, with every radial derivative of the metric
included by the prolongation. -/
def raisedD (m : Mass) (f : Profile) : Module.End ℂ (Domain I) :=
  momentum (smooth_displacement m (smooth_external zero) (regular_raised m f)).field

theorem same {P Q : Head I} (hp : Regular (patch I) P) (hq : Regular (patch I) Q)
    (e : P = Q) : momentum hp.field = momentum hq.field := by subst Q; rfl

theorem DD (m : Mass) (S T : Profile) (ψ : Domain I) :
    D m S (D m T ψ) - D m T (D m S ψ) = Complex.I • D m (wronskian S T) ψ := by
  have e : result (I := I) m ⟨zero, S⟩ ⟨zero, T⟩ = D m (wronskian S T) := by
    refine same (regular_output m ⟨zero, S⟩ ⟨zero, T⟩) (regular_move m ⟨zero, wronskian S T⟩) ?_
    unfold output move
    congr 1
    · funext i y; simp [outN, Smear.data, bracketN, external, zero]
    · funext i y; simp [outS, Smear.data, bracketS, external, zero, wronskian]
  rw [← e]
  exact commutator m _ _ ψ

theorem DH (m : Mass) (S N : Profile) (ψ : Domain I) :
    D m S (H m N ψ) - H m N (D m S ψ) = Complex.I • H m (transport S N) ψ := by
  have e : result (I := I) m ⟨zero, S⟩ ⟨N, zero⟩ = H m (transport S N) := by
    refine same (regular_output m ⟨zero, S⟩ ⟨N, zero⟩) (regular_move m ⟨transport S N, zero⟩) ?_
    unfold output move
    congr 1
    · funext i y; simp [outN, Smear.data, bracketN, external, zero, transport]
    · funext i y; simp [outS, Smear.data, bracketS, external, zero]
  rw [← e]
  exact commutator m _ _ ψ

theorem HH (m : Mass) (N M : Profile) (ψ : Domain I) :
    H m N (H m M ψ) - H m M (H m N ψ) = Complex.I • raisedD m (wronskian N M) ψ := by
  have e : result (I := I) m ⟨N, zero⟩ ⟨M, zero⟩ = raisedD m (wronskian N M) := by
    refine same (regular_output m ⟨N, zero⟩ ⟨M, zero⟩)
      (smooth_displacement m (smooth_external zero) (regular_raised m (wronskian N M))) ?_
    unfold output
    congr 1
    · funext i y; simp [outN, Smear.data, bracketN, external, zero]
    · funext i y; simp [outS, Smear.data, bracketS, zero, raised, wronskian]
  rw [← e]
  exact commutator m _ _ ψ

/-- Read the normal-normal commutator directly on a null coordinate test. -/
theorem HH_coordinate (m : Mass) (N M : Profile) (i : I) (y : (patch I).good) :
    let ψ := coordinate (patch I) (atJet i true 0)
    (H m N (H m M ψ) - H m M (H m N ψ)).val y =
      ((raised m (wronskian N M) i y * y.val (atJet i true 1) : ℝ) : ℂ) := by
  dsimp only
  rw [HH]
  simp only [raisedD, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, momentum_coordinate]
  change Complex.I * (-Complex.I *
    (((raised m (wronskian N M) i y + (0 : ℝ) / (point m i y).L) *
      y.val (atJet i true 1) : ℝ) : ℂ)) = _
  rw [zero_div, add_zero, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

def unit : Profile := ⟨fun _ => 1, contDiff_const⟩
def linear : Profile := ⟨id, contDiff_id⟩

/-- This commutator is nonzero at *every* allowed site for N = 1, M = r. -/
theorem HH_nonzero (m : Mass) (i : I) (y : (patch I).good) :
    let ψ := coordinate (patch I) (atJet i true 0)
    (H m unit (H m linear ψ) - H m linear (H m unit ψ)).val y ≠ 0 := by
  dsimp only
  rw [HH_coordinate]
  have h := (point m i y).length_pos (spacelike m i y.property)
  apply Complex.ofReal_ne_zero.mpr
  apply mul_ne_zero _ (y.property i).2.2.ne'
  apply div_ne_zero _ (pow_ne_zero _ h.ne')
  simp [wronskian, unit, linear]

#print axioms vary
#print axioms response
#print axioms at_zero
#print axioms commutator
#print axioms DD
#print axioms DH
#print axioms HH
#print axioms HH_coordinate
#print axioms HH_nonzero

end Schwarzschild.EmbeddingAlgebra
