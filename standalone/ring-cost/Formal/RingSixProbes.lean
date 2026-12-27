import Formal.RingSixTripod

/-!
Every linear form used in the four-cell test is a linear combination
of actual input columns. The coefficient of a column can diverge as
long as the resulting column vector stays bounded.
-/
noncomputable section
namespace RingSix
open Finset

variable {E I : Type} [Fintype I] [DecidableEq I]

def col (B : I → I → K) (i : I) (j : I) := B j i
def canTest (G : I → I → K) (x : I → K) := ∃ y, ∀ i, x i = read (G i) y

theorem col_test (B : I → I → K) (a : I) : canTest B (col B a) := by
  refine ⟨fun i => if a = i then 1 else 0,fun j => ?_⟩
  simp [col,read,mul_ite]

variable {G : I → I → K} {x : I → K}

omit [DecidableEq I] in
theorem canTest.mult (h : canTest G x) (c : K) : canTest G (fun i => c*x i) := by
  obtain ⟨y,rfl'⟩ := h
  refine ⟨fun j => c*y j,fun i => ?_⟩
  dsimp only
  rw [rfl',read,read,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] in
theorem canTest.sum {Y : Type} [Fintype Y] {v : Y → I → K} (h : ∀ j, canTest G (v j)) :
    canTest G (fun i => ∑ j, v j i) := by
  choose a p using h
  refine ⟨fun i => ∑ j, a j i,fun i => ?_⟩
  simp only [p,read,mul_sum]
  exact sum_comm

omit [DecidableEq I] in
theorem read_sum {Y : Type} [Fintype Y] (f : Y → I → K) (r : I → K) :
    read r (fun i => ∑ j, f j i) = ∑ j, read r (f j) := by
  simp only [read,mul_sum]
  exact sum_comm

omit [DecidableEq I] in
theorem read_scale (x z : I → K) (a : K) :
    read z (fun j => a*x j) = a*read z x := by
  rw [read,read,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] in
theorem read_bdd {x z : I → K} (b : ∀ i, Bdd (x i)) (c : ∀ i, Bdd (z i)) :
    Bdd (read z x) := Bdd.sum (fun i _ => (c i).mul (b i))

theorem form_sum (g : Form) (M : RingSix.M ℂ) :
    g M = ∑ p : H, M p.1 p.2*g (cell p.1 p.2) := by
  have d : ∑ p : H, M p.1 p.2 • cell p.1 p.2 = M := by
    funext i j
    simp only [sum_apply,Pi.smul_apply,cell,smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem (i,j) (mem_univ _)]
    · simp
    rintro ⟨a,b⟩ _ n
    change M a b * (if i = a ∧ j = b then (1:ℂ) else 0) = 0
    rw [if_neg (fun h => n (Prod.ext h.1.symm h.2.symm)),mul_zero]
  simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg g d).symm

def columnForm (G : I → I → K) (m : M I) (a : K) (g : Form) (j : I) : K :=
  ∑ p : H, a*G j (m p.1 p.2)*liftC (g (cell p.1 p.2))

theorem column_supported (m : M I) {a : K} (h : ∀ i j y, Bdd (a*G y (m i j))) (g : Form) :
    supportedAt G (columnForm G m a g) := by
  refine ⟨fun j => Bdd.sum (fun p _ => (h _ _ j).mul (lift_bdd _)),?_⟩
  apply canTest.sum (v := fun (p : H) j => a*G j (m p.1 p.2)*liftC (g (cell p.1 p.2)))
  intro p
  simp only [mul_comm _ (liftC _)]
  exact ((col_test G _).mult _).mult _

omit [DecidableEq I] in
theorem column_eval {G : ArrayAt E I K} (i : E) (m : M I) {a : K}
    (h : ∀ j k y, Bdd (a*G i y (m j k))) (g : Form) {z : Local E I K} (b : boundedRows z) :
    sh (read (z i) (columnForm (G i) m a g)) = g (sm (a • gather G z i m)) := by
  let W (p : H) y := a * G i y (m p.1 p.2) * liftC (g (cell p.1 p.2))
  have bd (p : H) : Bdd (read (z i) (W p)) :=
    read_bdd (fun y => (h _ _ y).mul (lift_bdd _)) (b _)
  rw [show read (z i) (columnForm (G i) m a g) = _ from read_sum W (z i),sh_sum (f := fun p => read (z i) (W p)) (fun p _ => bd p),form_sum]
  apply sum_congr rfl
  intro p _
  let c := g (cell p.1 p.2)
  have d : read (z i) (W p) = a*gather G z i m p.1 p.2*liftC c := by
    simp only [W,gather,picked,read,mul_sum,sum_mul,c]
    exact sum_congr rfl fun _ _ => by ring
  have v : Bdd (a*gather G z i m p.1 p.2) := by
    unfold gather picked
    rw [← read_scale]
    exact read_bdd (fun y => h _ _ y) (b _)
  rw [d,sh_mul v (lift_bdd _),show sh (liftC c) = c from (lim_const _).sh]
  rfl

end RingSix
