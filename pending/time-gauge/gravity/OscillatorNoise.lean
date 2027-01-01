import OscillatorGaussian
import GowdyProductLocal

/-! # A single Hilbert representation for the two independent translations

Only slots zero, one and two are touched. The remaining reference
factors permit reuse of the general infinite tensor construction.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


namespace Noise
open ADM.Gowdy.Product (Vacuum Op site site_refl site_trans site_ket site_commute site_smul
  ket reference reference_norm inner_ket change_apply)

def base : Vacuum Space := ⟨embed 1,embed_one⟩
abbrev H := ADM.Gowdy.Product.Space base
def seed : H := ket (reference base)
theorem seed_unit : ‖seed‖ = 1 := reference_norm _

def triple (A B C : Unitary) : Op H :=
  ((site base 2 C).trans (site base 1 B)).trans (site base 0 A)

theorem triple_apply (A B C : Unitary) (ψ : H) :
    triple A B C ψ = site base 0 A (site base 1 B (site base 2 C ψ)) := rfl

theorem triple_mul (A B C A' B' C' : Unitary) (ψ : H) :
    triple A B C (triple A' B' C' ψ) =
      triple (A'.trans A) (B'.trans B) (C'.trans C) ψ := by
  simp only [triple_apply,site_trans,LinearIsometryEquiv.trans_apply]
  rw [site_commute base (show 2 ≠ 0 by decide),site_commute base (show 1 ≠ 0 by decide),
    site_commute base (show 2 ≠ 1 by decide)]

theorem triple_gram (F G L F' G' L' : Unitary) :
    ⟪triple F G L seed,triple F' G' L' seed⟫_ℂ =
      ⟪F (embed 1),F' (embed 1)⟫_ℂ * ⟪G (embed 1),G' (embed 1)⟫_ℂ *
      ⟪L (embed 1),L' (embed 1)⟫_ℂ := by
  simp only [triple_apply,seed,site_ket]
  rw [inner_ket (N:=3)]
  · simp [Finset.prod_range_succ,change_apply,reference,base]
  all_goals
    intro i hi
    simp only [change_apply,Finset.mem_singleton,if_neg (show i ≠ 0 by omega),
      if_neg (show i ≠ 1 by omega),if_neg (show i ≠ 2 by omega)]
    rfl

def move (s : ℝ) (f : R) := U (Real.sqrt s • f)

theorem move_add (s : ℝ) (f u : R) :
    (move s u).trans (move s f) = move s (f+u) := by
  ext x
  rw [LinearIsometryEquiv.trans_apply,move,move,move,U_add,smul_add]

/-- The response acts on the vacuum factor, tensored with two
commuting phase actions of independent scalar Gaussian coordinates. -/
def action (m s : ℝ) (f g : R) : Op H :=
  triple (W m f g) (move (s-floorVariance m) f) (move (m^2*(s-floorVariance m)) g)

theorem action_zero (m s : ℝ) (ψ : H) : action m s 0 0 ψ = ψ := by
  have e : W m 0 0 = LinearIsometryEquiv.refl ℂ Space := by
    ext x
    exact W_zero _ _
  have a (t : ℝ) : move t 0 = LinearIsometryEquiv.refl ℂ Space := by
    ext x
    rw [move,smul_zero,U_zero]
    rfl
  rw [action,triple_apply,e,a,a,site_refl,site_refl,site_refl]

theorem action_add {m : ℝ} (hm : 0 < m) (s : ℝ) (f g u v : R) (ψ : H) :
    action m s f g (action m s u v ψ) =
      Complex.exp (-Complex.I * symp f g u v / 2) • action m s (f+u) (g+v) ψ := by
  rw [action,action,action,triple_mul,move_add,move_add,triple_apply,triple_apply]
  apply site_smul
  exact W_add hm f g u v

theorem gram {m s : ℝ} (hm : 0 < m) (hs : floorVariance m ≤ s) (f g u v : R) :
    ⟪action m s f g seed,action m s u v seed⟫_ℂ = twisted (m^2) s f g u v := by
  rw [action,action,triple_gram,three_factors hm hs]
  rfl

theorem vacuum {m s : ℝ} (hm : 0 < m) (hs : floorVariance m ≤ s) (f g : R) :
    ⟪seed,action m s f g seed⟫_ℂ = chi (m^2) s f g := by
  have e := gram hm hs 0 0 f g
  rwa [action_zero,twisted,symp,B_zero_left,B_zero_left,sub_self,mul_zero,zero_div,
    Complex.exp_zero,one_mul,sub_zero,sub_zero] at e

#print axioms triple_gram
#print axioms action_zero
#print axioms action_add
#print axioms gram
#print axioms vacuum
end Noise
end ADM.Quantum.HalfFock.Oscillator
