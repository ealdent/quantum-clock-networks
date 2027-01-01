import SplitDispersionData

/-! # The affine field line on a finite periodic grid -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
variable {n : ℕ}

private theorem pol_sym (i j : I) : pol i j = pol j i := by
  simp only [pol,and_comm]

variable (u v : Cell n → ℝ)

theorem line_metric (x : Cell n) (t : ℝ) (i j : I) :
    read (line (diagStep n) (direction u v) t) x (q i j) =
      delta i j + (t * u x) * pol i j := by
  simp only [q,symField,read_mul,read_half,read_add,id_eq,read_letter,line,diagStep,direction,
    Bool.false_eq_true,↓reduceIte,delta_sym j i,pol_sym j i]
  ring

theorem line_momentum (x : Cell n) (t : ℝ) (i j : I) :
    read (line (diagStep n) (direction u v) t) x (p i j) =
      (t * v x) / 2 * pol i j := by
  simp only [read_p,momentumAt,line,diagStep,direction,↓reduceIte,pol_sym j i]
  ring

theorem line_first (x : Cell n) (t : ℝ) (r : Radius) (a i j : I) :
    read (line (diagStep n) (direction u v) t) x (dq r a i j) =
      (t * difference r a u x) * pol i j := by
  simp only [dq,symField,read_mul,read_half,read_add,read_diff,read_letter,line,diagStep,
    direction,Bool.false_eq_true,↓reduceIte,pol_sym j i,difference]
  ring

theorem line_second (x : Cell n) (t : ℝ) (a b i j : I) :
    read (line (diagStep n) (direction u v) t) x (ddq a b i j) =
      (t * difference r1 a (difference r1 b u) x) * pol i j := by
  simp only [ddq,symField,read_mul,read_half,read_add,read_diff,read_letter,line,diagStep,
    direction,Bool.false_eq_true,↓reduceIte,pol_sym j i,difference]
  ring

theorem secondAlong_ddq (hu : Axial u) :
    SecondAlong ddq u v (difference r1 0 (difference r1 0 u)) := by
  intro x t a b i j
  rw [line_second]
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · subst a
      rw [if_pos ⟨rfl,rfl⟩]
    rw [if_neg (fun h => ha h.1),(hu.difference _ _).off _ ha,mul_zero]
  have he : difference r1 b u = 0 := funext (hu.off r1 hb)
  rw [he]
  simp [difference,hb]

private theorem axial_first (hu : Axial u) (x : Cell n) (t : ℝ) (r : Radius) (a i j : I) :
    read (line (diagStep n) (direction u v) t) x (dq r a i j) =
      along (t * difference r 0 u x) a * pol i j := by
  rw [line_first,along]
  by_cases ha : a = 0
  · subst a
    rw [if_pos rfl]
  rw [hu.off r ha,mul_zero,if_neg ha]

theorem line_data {L : Second} {J : Cell n → ℝ} (hu : Axial u)
    (hJ : SecondAlong L u v J) (x : Cell n) (t : ℝ) :
    DataAt L (line (diagStep n) (direction u v) t) x (t * u x) (t * v x)
      (t * difference r1 0 u x) (t * difference r2 0 u x) (t * J x) :=
  ⟨line_metric u v x t,line_momentum u v x t,axial_first u v hu x t r1,
    axial_first u v hu x t r2,hJ x t⟩

#print axioms line_metric
#print axioms line_momentum
#print axioms line_first
#print axioms line_second
#print axioms secondAlong_ddq
#print axioms line_data
end ADM.Split.Dispersion
