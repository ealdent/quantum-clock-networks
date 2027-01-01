import SplitDispersionBase

/-! # Exact tensor contractions with independent gradient and second derivative entries -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
variable {n : ℕ}

def detQ (U : ℝ) := 1 - U^2

def cofactor (U : ℝ) (k : I) : ℝ :=
  if k = 0 then detQ U else if k = 1 then 1 - U else 1 + U

def along (a : ℝ) (i : I) : ℝ := if i = 0 then a else 0

def hessian (J : ℝ) (a b : I) : ℝ := if a = 0 ∧ b = 0 then J else 0

/-- Numerator of the Christoffel symbol. -/
def connection (U A : ℝ) (k i j : I) :=
  cofactor U k * christ (along A) k i j

def connectionD (U A B J : ℝ) (a k i j : I) :=
  cofactor U k * (detQ U * christ (hessian J a) k i j -
    ∑ l, along A a * pol k l * connection U B l i j)

def ricciDiag (U A B J : ℝ) (i : I) :=
  ∑ k, (connectionD U A B J k k i i +
    (∑ l, connection U A l k l) * connection U B k i i -
    (∑ l, connection U A k i l * connection U B l k i) -
    connectionD U A B J i k i k)

theorem potential_contraction (U A B J : ℝ) :
    -(∑ i, cofactor U i * ricciDiag U A B J i) =
      -2 * U * (detQ U)^2 * J - detQ U * (3/2 + U^2/2) * A * B := by
  simp +decide [ricciDiag,connectionD,connection,cofactor,christ,along,hessian,pol,detQ,
    Fin.sum_univ_three]
  ring

#print axioms detQ
#print axioms cofactor
#print axioms along
#print axioms hessian
#print axioms connection
#print axioms connectionD
#print axioms ricciDiag
#print axioms potential_contraction
end ADM.Split.Dispersion
