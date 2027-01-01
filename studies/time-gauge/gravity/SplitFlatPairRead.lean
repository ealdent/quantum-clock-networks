import SplitFlatPairTensor

/-! # Evaluation of the actual split ADM stencil at sites with flat central metric -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat
variable {n : ℕ}

/-- Metric I + u T and vanishing momentum at all sites. -/
def perturb (u : Cell n → ℝ) : Raw n :=
  fun a => if a.2.2 then 0 else
    delta a.2.1.1 a.2.1.2 + u a.1 * pol a.2.1.1 a.2.1.2

def difference (r : Radius) (i : I) (u : Cell n → ℝ) (s : Cell n) :=
  (2*r.h n)⁻¹ * (u (s + rot n (arm i r n)) - u (s + rot n (-arm i r n)))

def gradient (u : Cell n → ℝ) (s : Cell n) (r : Radius) : Vec ℝ :=
  fun i => difference r i u s

def second (u : Cell n → ℝ) (s : Cell n) : Tensor ℝ :=
  fun i j => difference r1 i (difference r1 j u) s

private theorem pol_sym (i j : I) : pol i j = pol j i := by
  simp only [pol,and_comm]

private theorem read_sub (x : Raw n) (s : Cell n) (e f : E) :
    read x s (.sub e f) = read x s e - read x s f := rfl

variable (u : Cell n → ℝ) (s : Cell n)

private theorem field_q (i j : I) :
    read (perturb u) s (q i j) = delta i j + u s * pol i j := by
  simp only [q,symField,read_mul,read_half,read_add,id_eq,read_letter,perturb,
    Bool.false_eq_true,↓reduceIte,delta_sym j i,pol_sym j i]
  ring

private theorem field_dq (r : Radius) (a i j : I) :
    read (perturb u) s (dq r a i j) = gradient u s r a * pol i j := by
  simp only [dq,symField,read_mul,read_half,read_add,read_diff,read_letter,perturb,
    Bool.false_eq_true,↓reduceIte,pol_sym j i,gradient,difference]
  ring

private theorem field_ddq (a b i j : I) :
    read (perturb u) s (ddq a b i j) = second u s a b * pol i j := by
  simp only [ddq,symField,read_mul,read_half,read_add,read_diff,read_letter,perturb,
    Bool.false_eq_true,↓reduceIte,pol_sym j i,second,difference]
  ring

private theorem field_first (r : Radius) (l i j : I) :
    read (perturb u) s (firstE r l i j) = christ (gradient u s r) l i j := by
  simp only [firstE,read_mul,read_half,read_sub,read_add,field_dq,christ]

private theorem field_firstD (a l i j : I) :
    read (perturb u) s (firstDE a l i j) = christ (second u s a) l i j := by
  simp only [firstDE,read_mul,read_half,read_sub,read_add,field_ddq,christ]

theorem field_kinetic : read (perturb u) s kinetic = 0 := by
  have h (i j : I) : read (perturb u) s (p i j) = 0 := by
    simp [read_p,momentumAt,perturb]
  simp only [kinetic,pairE,read_mul,read_sub,read_total,h,zero_mul,mul_zero,
    sum_const_zero,sub_zero]

variable (hs : u s = 0)
include hs

private theorem field_delta : read (perturb u) s deltaE = 1 := by
  simp +decide [deltaE,read_mul,read_sub,read_add,field_q,hs,delta]

private theorem field_cof (i j : I) :
    read (perturb u) s (cofE i j) = delta i j := by
  fin_cases i <;> fin_cases j <;> simp +decide [cofE,read_mul,read_sub,field_q,hs,delta]

private theorem field_gamma (r : Radius) (k i j : I) :
    read (perturb u) s (gammaE r k i j) = christ (gradient u s r) k i j := by
  simp [gammaE,read_total,read_mul,field_cof u s hs,field_first,delta]

private theorem field_gammaD (a k i j : I) :
    read (perturb u) s (gammaDE a k i j) =
      dChrist (gradient u s r1) (gradient u s r2) (second u s) a k i j := by
  simp [gammaDE,read_total,read_mul,read_sub,field_cof u s hs,field_delta u s hs,
    field_firstD,field_gamma u s hs,field_dq,delta,dChrist]

private theorem field_ricci (i : I) :
    read (perturb u) s (ricciE i i) =
      diagonal (gradient u s r1) (gradient u s r2) (second u s) i := by
  simp only [ricciE,read_total,read_mul,read_sub,read_add,field_gammaD u s hs,
    field_gamma u s hs,diagonal]

/-- This identity holds for any profile which vanishes at the site s.
It uses the actual first and second differences, including their radii. -/
theorem normal_flat : read (perturb u) s (normal 1) =
    second u s 2 2 - second u s 1 1 -
      (3/2:ℝ) * gradient u s r1 0 * gradient u s r2 0 := by
  rw [normal,read_mul,read_coeff,map_one,one_mul,read_add,field_kinetic,zero_add]
  simp only [potential,pairE,read_sub,read_coeff,map_zero,zero_sub,read_total,read_mul,
    field_cof u s hs,delta,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,
    field_ricci u s hs,flat_contraction]

#print axioms perturb
#print axioms difference
#print axioms gradient
#print axioms second
#print axioms field_kinetic
#print axioms normal_flat
end ADM.Split.FlatPair
