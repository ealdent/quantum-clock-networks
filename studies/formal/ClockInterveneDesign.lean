import Formal.ClockIntervenePermute
import Formal.ClockInterveneProjection

/-! A random relabelling chooses which d of the m clock levels to occupy. Every individual draw preserves the meter comparison and conserves energy. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
namespace Budget
open scoped Classical
open Bridge Harmonics
variable {m d l : ℕ}
open Approximation
def fraction (m d : ℕ) :=
  ((m:ℝ)-1) / (((m:ℝ)-d)+d*((m:ℝ)-1))

theorem positive [NeZero d] (k : d < m) :
    0 < (m:ℝ)-1 ∧ 0 < (m:ℝ)-d ∧ 0 < ((m:ℝ)-d)+d*((m:ℝ)-1) := by
  have a : 0 < (m:ℝ)-1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < m from lt_of_le_of_lt (NeZero.pos d) k))
  have b : 0 < (m:ℝ)-d := sub_pos.mpr (by exact_mod_cast k)
  exact ⟨a,b,by positivity⟩

variable [NeZero d]

def recipe (k : d < m) (σ : Shuffle m) : Design m d where
  place := (Fin.castLEEmb k.le).trans σ.toEmbedding
  spare := σ ⟨d,k⟩
  separate := fun j e => j.isLt.ne (congrArg Fin.val (σ.injective e))
  keep := fraction m d
  interval := by
    obtain ⟨a,b,e⟩ := positive k
    unfold fraction
    have u : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from NeZero.pos d)
    exact ⟨by positivity,(div_le_iff₀ e).mpr (by nlinarith)⟩

variable [NeZero m]

def curve (g : Design m d) (n : ℕ) := prediction g (Fin.last n)
theorem realizes (g : Design m d) : source m d (curve g) := by
  refine ⟨Unit,Fin d,Option (Fin d),inferInstance,inferInstance,inferInstance,
    0,0,cost g,outer (start g),send g,unused g,by simp,state _,?_,isometry _,?_,fun _ => rfl⟩
  · rw [add_zero]
    exact Approximation.stationary g
  · rw [add_zero]
    exact conserved g

def average (k : d < m) (n : ℕ) :=
  ∑ σ : Shuffle m, (count m)⁻¹ * curve (recipe k σ) n

theorem possible (k : d < m) : lottery m d (average k) := by
  refine ⟨Shuffle m,inferInstance,fun _ => (count m)⁻¹,fun σ => curve (recipe k σ),
    fun _ => inv_nonneg.mpr (count_pos _).le,?_,fun σ => realizes _,rfl⟩
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (count_pos m).ne'

def tones (m n : ℕ) (j : Fin m) := Ladder.mode m n ^ j.val

theorem average_form (k : d < m) (n : ℕ) :
    average k n = (count m)⁻¹ * ((∑ σ : Shuffle m,
      ‖∑ i : Fin d, tones m n (σ (Fin.castLE k.le i))‖^2) *
      (d:ℝ)⁻¹ * fraction m d * ((m:ℝ)⁻¹)^2) := by
  simp only [average,curve,formula,sum_mul,mul_sum]
  rfl

theorem tones_unit (m n : ℕ) (j : Fin m) : ‖tones m n j‖ = 1 := by
  rw [tones,Ladder.powers]
  have h := congrArg Complex.re (Ladder.unit m (n*j.val))
  rw [mul_conj,ofReal_re,normSq_eq_norm_sq,one_re] at h
  nlinarith [norm_nonneg (Ladder.mode m (n*j.val))]

theorem tones_off {n : ℕ} (h : ¬m ∣ n) : ∑ j, tones m n j = 0 := by
  let a : Fin m := ⟨n % m,Nat.mod_lt _ (NeZero.pos _)⟩
  have e : a ≠ 0 := fun f => h (Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val f))
  have u := Ladder.orthogonality a 0
  have t (j : Fin m) : Ladder.χ (0 : Fin m) j = 1 := by
    simp [Ladder.χ,Ladder.mode,Pulse.wave]
  simp only [t,map_one,mul_one] at u
  simpa only [tones,Ladder.χ,show a.val = n % m from rfl,
    Ladder.reduce,diagOne,e,if_false,mul_zero] using u

theorem tones_on {n : ℕ} (h : m ∣ n) (x : Fin m) : tones m n x = 1 := by
  rw [tones,← Ladder.reduce,Nat.mod_eq_zero_of_dvd h]
  simp [Ladder.mode,Pulse.wave]

end Budget
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
