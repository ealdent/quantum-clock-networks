import ClockFlow.Series

/-! Compress three internally ordered sets linked in a directed triangle.
Additional ordered contacts on either side contribute only their total angle. -/
noncomputable section
namespace ClockFlow.Envelope
open Real Finset
variable {P : Type*} [DecidableEq P] {r : P → ℝ} {S : Matrix P P ℝ}
    {A B C L R : Finset P}

def loss (a b c : ℝ) := 8*sin a*sin b*sin c
def den (t a b c : ℝ) := cos t + loss a b c * sin (t - (a+b+c))
def num (t a b c : ℝ) := sin t - loss a b c * cos (t - (a+b+c))
def score (t a b c : ℝ) := num t a b c / den t a b c

theorem OrderedTransfer.triangle
    (a : OrderedTransfer r S A) (b : OrderedTransfer r S B) (c : OrderedTransfer r S C)
    (s : Census.Signs S) (ab : Before S A B) (bc : Before S B C) (ca : Before S C A) :
    Transfers r S (A ∪ B ∪ C)
      (cos (angle r A + angle r B + angle r C))
      (sin (angle r A + angle r B + angle r C) - loss (angle r A) (angle r B) (angle r C)) := by
  intro x u hx
  have dab := ab.disjoint s
  have dc := disjoint_union_left.mpr ⟨(ca.disjoint s).symm,bc.disjoint s⟩
  have ha := a x (u-Complex.I*total r B x+Complex.I*total r C x) fun i hi => by
    rw [hx _ (mem_union_left C (mem_union_left B hi)),field_union _ _ dc,
      field_union _ _ dab, ab.positive hi,ca.negative s hi]
    ring
  have hb := b x (u-Complex.I*total r C x+Complex.I*total r A x) fun i hi => by
    rw [hx _ (mem_union_left C (mem_union_right A hi)),field_union _ _ dc,
      field_union _ _ dab, ab.negative s hi,bc.positive hi]
    ring
  have hc := c x (u-Complex.I*total r A x+Complex.I*total r B x) fun i hi => by
    rw [hx _ (mem_union_right _ hi),field_union _ _ dc,field_union _ _ dab,
      bc.negative s hi,ca.positive hi]
    ring
  rw [total_union x dc,total_union x dab]
  simp only [cos_add,sin_add,loss]
  push_cast at ha hb hc ⊢
  linear_combination cycle_identity _ _ _ _ _ _ _ _ _ _ ha hb hc

structure Blocks (S : Matrix P P ℝ) (L A B C R : Finset P) : Prop where
  left : Before S L (A ∪ B ∪ C)
  right : Before S (L ∪ (A ∪ B ∪ C)) R
  ab : Before S A B
  bc : Before S B C
  ca : Before S C A

theorem Blocks.angle (d : Blocks S L A B C R) (s : Census.Signs S) (r : P → ℝ) :
    angle r (L ∪ (A ∪ B ∪ C) ∪ R) =
      angle r L + (angle r A + angle r B + angle r C) + angle r R := by
  rw [angle_union (d.right.disjoint s),angle_union (d.left.disjoint s),
    angle_union (disjoint_union_left.mpr ⟨(d.ca.disjoint s).symm,d.bc.disjoint s⟩),
    angle_union (d.ab.disjoint s)]

theorem rotated (x y z p : ℝ) :
    (cos x*cos y - sin x*(sin y-p))*cos z - (sin x*cos y + (sin y-p)*cos x)*sin z =
      cos (x+y+z) + p*sin (x+y+z-y) ∧
    (sin x*cos y + (sin y-p)*cos x)*cos z + sin z*(cos x*cos y - sin x*(sin y-p)) =
      sin (x+y+z) - p*cos (x+y+z-y) := by
  rw [show x+y+z-y=x+z by ring]
  simp only [sin_add,cos_add]
  constructor <;> ring

theorem Blocks.result (d : Blocks S L A B C R) (s : Census.Signs S)
    (l : OrderedTransfer r S L) (a : OrderedTransfer r S A) (b : OrderedTransfer r S B)
    (c : OrderedTransfer r S C) (e : OrderedTransfer r S R) :
    let t := ClockFlow.Envelope.angle r (L ∪ (A ∪ B ∪ C) ∪ R)
    let i := ClockFlow.Envelope.angle r A
    let j := ClockFlow.Envelope.angle r B
    let k := ClockFlow.Envelope.angle r C
    Transfers r S (L ∪ (A ∪ B ∪ C) ∪ R) (den t i j k) (num t i j k) := by
  have u := a.triangle b c s d.ab d.bc d.ca
  have v := (Transfers.series l u s d.left).series e s d.right
  dsimp only [den,num]
  rw [d.angle s, ← (rotated _ _ _ _).1, ← (rotated _ _ _ _).2]
  exact v

theorem score_pos {t a b c : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (le : a+b+c ≤ t) (ht : t < π/2) : 0 < den t a b c := by
  have nonneg : ∀ u : ℝ, 0 ≤ u → u ≤ t → 0 ≤ sin u :=
    fun _ hu he => sin_nonneg_of_nonneg_of_le_pi hu (by linarith [pi_pos])
  exact add_pos_of_pos_of_nonneg (cosine_pos (by linarith) ht)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (nonneg _ pa (by linarith)))
      (nonneg _ pb (by linarith))) (nonneg _ pc (by linarith))) (nonneg _ (by linarith) (by linarith)))

variable [Fintype P]

omit [DecidableEq P] in
theorem transfer_reading {p q : ℝ} {x : P → ℂ} (v : Responds r S x)
    (a : Transfers r S univ p q) (hp : 0 < p) :
    reading r x = q / p := by
  have h := congrArg Complex.re (a x 1 (fun i _ => v i))
  simp [total,Complex.re_sum] at h
  rw [eq_div_iff hp.ne', mul_comm]
  exact h

end ClockFlow.Envelope
