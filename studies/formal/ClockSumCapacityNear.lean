import Formal.ClockSumCapacityDigits

/-!
Under a calibration tolerance, both parts of the energy sum are restricted. This gives a multiplicative precision bound for narrow perturbations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SumCapacity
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

open FiniteLadder
attribute [-instance] Fintype.decidablePiFintype
variable {u : Fin d → Z} {D L : ℕ}


theorem near (p : 0 < D) (g : OnGrid A D) (a : Ladder A B η) (n : ℕ) :
    (sums A n).card ≤ (n*(d-1)+1)*(n*(2*⌊(D:ℝ)*η⌋₊)+1) := by
  let m := ⌊(D:ℝ)*η⌋₊
  choose w q l using fun i => digit g a p i
  let f := fun z : ℕ × ℕ => ((D:ℝ) * z.1 + z.2 - (n:ℝ)*m)/D
  let T := range (n*(d-1)+1) ×ˢ range (n*(2*m)+1)
  have b : sums A n ⊆ T.image f := by
    intro s h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨(∑ i, (x i).val,∑ i, w (x i)),mem_product.mpr
      ⟨parts Fin.val (fun _ => by omega) x,parts w q x⟩,?_⟩
    dsimp only [f,PhaseDrift.frequency]
    rw [div_eq_iff (by positivity : (D:ℝ) ≠ 0),sub_eq_iff_eq_add,mul_comm _ (D:ℝ)]
    have t := sum_congr (s₁:=univ) rfl (fun i _ => (l (x i)).symm)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    rw [Nat.cast_sum,Nat.cast_sum]
    exact t
  refine (card_le_card b).trans (card_image_le.trans ?_)
  unfold T
  rw [card_product,card_range,card_range]

theorem precision (p : 0 < r) (q : r < d) (a : Ladder A B η)
    (b : 0 < D) (g : OnGrid A D)
    (z : ExactCost (ExchangeRead.localFreq A) (band d r) (r+1)) :
    d ^ r ≤ r ^ r * ((r*(d-1)+1)*(r*(2*⌊(D:ℝ)*η⌋₊)+1)) := by
  have m : ¬Can (ExchangeRead.localFreq A) (band d r) r :=
    fun y => (Nat.not_succ_le_self r) ((z.1 r).mp y)
  have v := count (BandClock.source p q.le) (band_letters p a.first.injective) m
  rw [BandClock.rank p q] at v
  exact v.trans (Nat.mul_le_mul_left _ (near b g a r))

theorem calibrated48 {A B : Fin 48 → ℝ} (a : Ladder A B η)
    (b : 0 < D) (g : OnGrid A D)
    (z : ExactCost (ExchangeRead.localFreq A) (band 48 3) 4) : 5 ≤ (D:ℝ)*η := by
  have e := precision (by decide : 0 < 3) (by decide) a b g z
  have m : 5 ≤ ⌊(D:ℝ)*η⌋₊ := by norm_num at e;omega
  exact_mod_cast (Nat.le_floor_iff' (by decide : (5:ℕ) ≠ 0)).mp m

end ClockNetwork.SumCapacity
