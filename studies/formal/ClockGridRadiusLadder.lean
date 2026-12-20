import Formal.ClockGridRadiusExtract

/-!
Restoring an integer pattern on a fine enough grid leaves the ladder strictly increasing. All deviations and the complementary grid are controlled exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridRadius
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}

variable {X Y : I → Fin d}

open CompactGrid (Supports Least)
open FiniteLadder (OnGrid)
open SumCapacity (Can)
variable {v : Fin d → ℤ} {R : ℕ}

variable {S : Finset (Fin r → Site d)}


theorem shifted (b : Fits v R) (p : 0 < D) (i : Fin d) :
    |code D v i - i.val| ≤ (R:ℝ)/D := by
  rw [code,add_sub_cancel_left,abs_div,abs_of_pos (by positivity : (0:ℝ) < D)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast b i) (by positivity)

theorem ordered (b : Fits v R) (m : 2*R < D) : StrictMono (code D v) := by
  have p : 0 < D := by omega
  have t : (R:ℝ)/D < 1/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast m
  intro i j u
  have e : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from u)
  linarith only [e,(abs_le.mp (shifted b p i)).2,(abs_le.mp (shifted b p j)).1,t]

theorem ladder (q : 0 < d) (e : Ends v) (b : Fits v R)
    (m : 2*R < D) (u : (R:ℝ) < D*η) :
    Ladder (code D v) (fun i => (d:ℝ)-1-code D v i) η := by
  let o : Fin d := ⟨0,q⟩
  let z : Fin d := ⟨d-1,by omega⟩
  have p : o.val = 0 := rfl
  have t : z.val+1 = d := by dsimp [z];omega
  have c : 0 < D := by omega
  refine BandDetune.complement (ordered b m) p t ?_ ?_ (fun i =>
    (shifted b c i).trans_lt ((div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm])))
  · simp [code,e o (Or.inl p),p]
  simp [code,e z (Or.inr t)]

theorem mesh (p : 0 < D) (a : Ladder (code D v) B η) : OnGrid (code D v) D := by
  intro i
  let n : ℤ := D*i.val + v i
  have e : (D:ℝ)*code D v i = n := by
    rw [code,mul_add,mul_div_cancel₀ _ (by positivity)]
    simp [n]
  have y : (0:ℝ) ≤ n := e ▸ mul_nonneg (by positivity) (a.range i).1
  refine ⟨n.toNat,e.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ n by exact_mod_cast y)).symm

end ClockNetwork.GridRadius
