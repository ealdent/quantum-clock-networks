import Formal.ClockBlindCostWorst

/-!
Positive integer certificate for the four alternating populations tested at seven geometrically spaced values of one minus cosine. The kernel checks all twenty-one moment identities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SevenSteps
open Readout Resonance Register Offset Apparatus Grouped

open PortCut (candidates Ordered)
open PortPoly (skew)
open LagMoment (Terms)
open BlindStep (Reads Physical)
open scoped Real
variable {a e n : ℕ} {i : Fin 4} {j : Fin 7} {t p δ : ℝ}
variable {f g : ℝ → ℝ → ℝ} {S T : Set ℝ}

def weight : Fin 4 → Fin 7 → ℕ :=
  ![![2872434368391910265197082831550888019849379840,
      1913721488945205213487726937784123572254408704,
      8514867928767903775420467096673396190085120,
      34460999929621406324800008619041533238804480,
      8315282446879684366541804693850048430080,
      45894684854830169609613573322805084160,
      94945583758708959457071107809059110440],
    ![23324392050108128527629453003208317715796312064,
      6501964343672616589117950344282204842413312000,
      432344244255840967372318905849019845122954688,
      474117847367289114764361882736879911567360,
      120821357711910612881278153185871251434112,
      6278846327684014476227412224774267742825,
      23817694084297720017942755510678091609],
    ![50434855843833032171048144587861722859170693120,
      8646070429888655850629734811607941070716928000,
      108545640653430730433281248769813254320947200,
      1048331515302507193640818162741319360348160,
      46534314122801056352577889603725928759296,
      5882448616109799889910777999094048537600,
      5022411807891139063779446101280151192],
    ![30639833103406378723712809407774907029598371840,
      3111402967828178441035037990599142922250616832,
      8514867928767903775420467096673396190085120,
      649524289782556761171780858052882032404640,
      8315282446879684366541804693850048430080,
      2190208680217493999455840144401428823582,
      143870485438339089685309007281520640]]

def radius : Fin 4 → ℕ := ![9,16,21,24]
def value (j : Fin 7) : ℕ := 2^j.val

def seven {α : Type} [Add α] (f : Fin 7 → α) :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

def moment (a e : ℕ) (i : Fin 4) :=
  radius i ^ a * seven (fun j => weight i j * value j ^ e)

theorem positive (i : Fin 4) (j : Fin 7) : 0 < weight i j := by
  revert i j
  decide

set_option maxHeartbeats 800000 in
theorem exact_moments (h : a ≤ e) (q : e ≤ 2*a) (c : a ≤ 5) :
    moment a e 0 + moment a e 2 = moment a e 1 + moment a e 3 := by
  have u : ∀ i : Fin 6, ∀ j : Fin 11, i.val ≤ j.val → j.val ≤ 2*i.val →
      moment i j 0 + moment i j 2 = moment i j 1 + moment i j 3 := by decide
  exact u ⟨a,by omega⟩ ⟨e,by omega⟩ h q

end ClockNetwork.SevenSteps
