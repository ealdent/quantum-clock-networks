import SplitADMSites

/-! # The determinant, adjugate and DeWitt polynomial are on-site -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM TorusSpace
variable {n : ℕ} (x : Site n)

theorem fit_delta : Fits x (Frozen x) deltaE := by
  have minor (a b c d : I) := ((fit_q x a c).freeze (fit_q x b d)).sub
    ((fit_q x a d).freeze (fit_q x b c))
  exact (((fit_q x 0 0).freeze (minor 1 2 1 2)).sub
    ((fit_q x 0 1).freeze (minor 1 2 0 2))).add ((fit_q x 0 2).freeze (minor 1 2 0 1))

theorem fit_cof (i j : I) : Fits x (Frozen x) (cofE i j) := by
  fin_cases i <;> fin_cases j <;>
    exact ((fit_q x _ _).freeze (fit_q x _ _)).sub ((fit_q x _ _).freeze (fit_q x _ _))

theorem fit_mom (i j : I) : Fits x (central x) (p i j) := by
  refine (fit_p x i j).mono ?_
  rintro _ ⟨a,rfl,_,ha⟩
  simpa [central] using ha

theorem fit_lower (i j : I) : Fits x (central x) (loweredE i j) :=
  Fits.total fun k => (fit_q x i k).center.stay
    (Fits.total fun l => (fit_q x j l).center.stay (fit_mom x k l))

theorem fit_contract {f g : Tensor E} (h : ∀ i j, Fits x (central x) (f i j))
    (k : ∀ i j, Fits x (central x) (g i j)) : Fits x (central x) (pairE f g) :=
  Fits.total fun i => Fits.total fun j => (h i j).stay (k i j)

theorem fit_kinetic : Fits x (central x) kinetic := by
  have h := (fit_delta x).center
  have k := fit_contract x (f:=q) (fun i j => (fit_q x i j).center) (fit_mom x)
  exact (h.stay h).stay ((fit_contract x (fit_mom x) (fit_lower x)).sub ((k.stay k).coeff_left _))

#print axioms fit_delta
#print axioms fit_cof
#print axioms fit_mom
#print axioms fit_lower
#print axioms fit_contract
#print axioms fit_kinetic

end ADM.Split
