import Formal.RingSixTreeGap
import Formal.RingSixComplete

/-!
Alternating stations. The three two-bit labels at assisted sites
partition the sensing digits. The three pairs at the isolated stations
also partition them. This second partition absorbs the phases in
a terminal row.
-/
noncomputable section
namespace RingSix
open RingObservation

def triFaces : Faces := ![(0,1),(2,3),(4,5),(1,2),(3,4),(5,0)]
def triWire : Wiring := ![(2,0),(0,1),(1,2)]
def triKey (x y z : H) : Word := ![x.1,x.2,y.1,y.2,z.1,z.2]
def triCover : Shelter triFaces triWire where
  keep := ![false,false,false,true,true,true]
  key := ![0,0,0,1,1,0]
  reg := by
    intro a h
    have p : (1:D) = a := congrFun h 3
    have q : (0:D) = a := congrFun h 1
    exact one_ne_zero (p.trans q.symm)
  dry := by
    intro i h b
    fin_cases i <;> first | contradiction | rfl

theorem tri_solid (i) : triKey (hh i) (hh i) (hh i) = solid i := by
  funext j; fin_cases j <;> rfl

theorem tri_mixed {x y z} (n : ¬ equalEnds x y z) : mixed (triKey x y z) := by
  intro i d
  exact n ⟨i,Prod.ext (congrFun d 0) (congrFun d 1),Prod.ext (congrFun d 2) (congrFun d 3),
    Prod.ext (congrFun d 4) (congrFun d 5)⟩

def band {k : Type} [CommSemiring k] (P Q R : M k) (x y z : H) :=
  P x.2 y.1 * Q y.2 z.1 * R z.2 x.1

section Algebra
variable {k : Type} [Field k] (v : Roll k)
def triA : Quad k := fun x a b => v 0 x (a,b,0)
def triB : Quad k := fun y b c => v 1 y (0,b,c)
def triC : Quad k := fun z c a => v 2 z (a,0,c)
def triP : M k := fun a b => v 3 (a,b) nilBits
def triQ : M k := fun a b => v 4 (a,b) nilBits
def triR : M k := fun a b => v 5 (a,b) nilBits
def ringAmp (x y z) := tri (triA v x) (triB v y) (triC v z)
def hold := triP v 0 0 * triQ v 1 1 * triR v 0 0

theorem sum_tri (x y z) :
    (∑ a, ∑ b, ∑ c, triA v x a b * triB v y b c * triC v z c a) = ringAmp v x y z := by
  simp only [D,Fin.sum_univ_two,ringAmp,tri,pair_eq,mm,act,dot,trn]
  ring

theorem total_tri (x y z : H) :
    totalSix v triWire (face triFaces (triKey x y z)) =
      ringAmp v x y z * band (triP v) (triQ v) (triR v) x y z := by
  rw [← sum_tri]
  unfold totalSix
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_assoc,mul_assoc,← mul_assoc (v 3 _ _)]
  rfl

theorem hold_tri (x y z : H) :
    totalSix v triWire (Chart.freeze triCover (triKey x y z)) = ringAmp v x y z * hold v := by
  rw [← sum_tri]
  unfold totalSix
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_assoc,mul_assoc,← mul_assoc (v 3 _ _)]
  rfl

end Algebra

theorem band_full {P Q R : M ℂ} (h : ∀ x y z, ¬equalEnds x y z → band P Q R x y z ≠ 0) :
    Full P ∧ Full Q ∧ Full R := by
  have m (x y z) (n : ¬equalEnds x y z) : (P x.2 y.1 ≠ 0 ∧ Q y.2 z.1 ≠ 0) ∧ R z.2 x.1 ≠ 0 := by
    simpa only [band,mul_ne_zero_iff] using h x y z n
  refine ⟨fun i j => (m (0,i) (j,0) mid ?_).1.1,fun i j => (m mid (0,i) (j,0) ?_).1.2,
    fun i j => (m (j,0) mid (0,i) ?_).2⟩
  all_goals rintro ⟨a,s,t,u⟩; first | exact mid_ne _ s | exact mid_ne _ t | exact mid_ne _ u

theorem divide_band {P Q R : M ℂ} (p : Full P) (q : Full Q) (r : Full R)
    (x y z) (a c : ℂ) :
    a * band P Q R x y z = c ↔
      a = sides (fun i j => c/P i j) (fun i j => (Q i j)⁻¹) (fun i j => (R i j)⁻¹) x y z := by
  unfold band
  rw [← eq_div_iff (mul_ne_zero (mul_ne_zero (p x.2 y.1) (q y.2 z.1)) (r z.2 x.1))]
  simp only [sides,div_eq_mul_inv,mul_inv_rev]
  ring

variable {E S I : Type} [Fintype E] [Fintype S] {B : Basis E S I}
    (c : Chart B triFaces triWire)

include c in
theorem tri_fixes : Fixes B := by
  intro v a nz h
  let w := c.roll v
  have d (x y z) (n : ¬equalEnds x y z) :
      ringAmp w x y z * band (triP w) (triQ w) (triR w) x y z = a := by
    rw [← total_tri]
    unfold w
    rw [← c.full]
    exact h _ (spell_ordinary _ (tri_mixed n))
  obtain ⟨p,q,r⟩ := band_full (P := triP w) (Q := triQ w) (R := triR w)
    (fun _ _ _ n => right_ne_zero_of_mul ((d _ _ _ n).trans_ne nz))
  by_contra! n
  apply Active.impossible (A := triA w) (B := triB w) (C := triC w)
    (P := fun i j => a / triP w i j) (Q := fun i j => (triQ w i j)⁻¹)
    (R := fun i j => (triR w i j)⁻¹)
  refine ⟨fun _ _ => div_ne_zero nz (p _ _),fun _ _ => inv_ne_zero (q _ _),
    fun _ _ => inv_ne_zero (r _ _),fun x y z m => (divide_band p q r _ _ _ _ _).mp (d x y z m),?_⟩
  intro i e
  have k := (divide_band p q r (hh i) (hh i) (hh i) (ringAmp w _ _ _) a).mpr e
  rw [← total_tri] at k
  unfold w at k
  rw [← c.full,tri_solid] at k
  apply n i
  rcases casesD i with rfl|rfl
  · simpa [spell_zero] using k
  simpa [spell_one] using k

end RingSix
