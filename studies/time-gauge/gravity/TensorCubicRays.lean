import TensorCubicVertex
import LatticeTTSpan
import TensorCubicDilation

/-! # Disjoint physical channels from a common dilation of the 3-4-5 triangle -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

def rayA (n : ℕ) : Ray := ⟨k₁ (n+1),by left; simp [k₁]⟩
def rayB (n : ℕ) : Ray := ⟨k₂ (n+1),by right; left; simp [k₂]⟩
def rayD (n : ℕ) : Ray := ⟨-k₃ (n+1),by left; simp [k₃]⟩

theorem a_injective : Function.Injective rayA := by
  intro n m h
  have a := congrArg (fun r : Ray => r.val 0) h
  simp [rayA,k₁] at a
  omega

theorem ab (n m : ℕ) : rayA n ≠ rayB m := by
  intro h
  have a := congrArg (fun r : Ray => r.val 0) h
  simp [rayA,rayB,k₁,k₂] at a
  omega

theorem ad (n m : ℕ) : rayA n ≠ rayD m := by
  intro h
  have a := congrArg (fun r : Ray => r.val 1) h
  simp [rayA,rayD,k₁,k₃] at a
  omega

theorem bd (n m : ℕ) : rayB n ≠ rayD m := by
  intro h
  have a := congrArg (fun r : Ray => r.val 0) h
  simp [rayB,rayD,k₂,k₃] at a
  omega

def triangle345 (n : ℕ) (i j l : Fin 2) : Triad where
  a := (rayA n,i)
  b := (rayB n,j)
  d := (rayD n,l)
  ab := ab n n
  ad := ad n n
  bd := bd n n
  sum := eq_neg_of_add_eq_zero_left (triangle _)

def base : Triple := ⟨3,4,5,by norm_num,by norm_num,by norm_num⟩

theorem modes (n : ℕ) (i j l : Fin 2) : frequencies (triangle345 n i j l) = base.dilate n := by
  simp only [frequencies,triangle345,siteK,TensorForm.K,idx,rayA,rayB,rayD,
    frequency_neg,freq₁,freq₂,freq₃,Nat.cast_add,Nat.cast_one,Triple.dilate,N,base]
  congr 1 <;> ring

theorem choose_modes (n : ℕ) :
    ∃ g : Triad, g.a.1 = rayA n ∧ g.b.1 = rayB n ∧ g.d.1 = rayD n ∧
      frequencies g = base.dilate n ∧ (697/100*N n^2)^2 ≤ 8 * V g ^ 2 := by
  obtain ⟨i,j,l,h⟩ := exists_pol_sq (Nat.succ_pos n)
  refine ⟨triangle345 n i j l,rfl,rfl,rfl,modes _ _ _ _,?_⟩
  simp only [V,planeMode,triangle345,rayA,rayB,rayD,reflect_cos,N]
  simpa only [Nat.cast_succ] using h

#print axioms modes
#print axioms choose_modes

end ADM.Quantum.HJ.TensorCubic
