import EinsteinVertexBase

/-! Algebraic density of the third metric coefficient, with an explicit
half d so the same expressions work over any coefficient ring. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

section
variable {S : Type} [CommRing S]

/-- Input H i j k is the i-th spatial derivative of the jk component. -/
def first (d : S) (H : Connection S) : Connection S := fun a i j =>
  d * (H i a j + H j a i - H a i j)

def raised (A : Tensor S) (G : Connection S) : Connection S := fun a i j =>
  ∑ l, A a l * G l i j

/-- Derivative of half the matrix square, with the first slot undifferentiated. -/
def squareJet (d : S) (A : Tensor S) (H : Connection S) : Connection S := fun i =>
  d • (act (H i) A + act A (H i))

/-- Second connection coefficient. The inverse contributes the second term. -/
def cross (d : S) (A : Tensor S) (H : Connection S) : Connection S :=
  first d (squareJet d A H) - raised A (first d H)

/-- Ordered cubic density. There are two spatial derivatives. -/
def kernel (d : S) (A : Tensor S) (H K : Connection S) : S :=
  contract (-A) (first d H) (first d K) +
  contract delta (cross d A H) (first d K) +
  contract delta (first d H) (cross d A K)

theorem contract_eq (A : Tensor S) (H K : Connection S) :
    contract A H K = ∑ k, ∑ i, ∑ j, ∑ l,
      A i j * (H k i l * K l k j - H l k l * K k i j) := by
  simp only [contract,pair,act,trace,slice,diag,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,sum_mul,mul_sub,mul_sum,sum_sub_distrib]

theorem first_add (d : S) (H K : Connection S) :
    first d (H+K) = first d H + first d K := by
  funext a i j
  simp only [first,Pi.add_apply]
  ring

theorem first_mul (d x : S) (H : Connection S) :
    first d (x • H) = x • first d H := by
  funext a i j
  simp only [first,Pi.smul_apply,smul_eq_mul]
  ring

theorem raised_add₁ (A B : Tensor S) (H : Connection S) :
    raised (A+B) H = raised A H + raised B H := by
  funext a i j
  simp only [raised,Pi.add_apply,add_mul,sum_add_distrib]

theorem raised_add₂ (A : Tensor S) (H K : Connection S) :
    raised A (H+K) = raised A H + raised A K := by
  funext a i j
  simp only [raised,Pi.add_apply,mul_add,sum_add_distrib]

theorem raised_mul₁ (x : S) (A : Tensor S) (H : Connection S) :
    raised (x • A) H = x • raised A H := by
  funext a i j
  simp only [raised,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem raised_mul₂ (x : S) (A : Tensor S) (H : Connection S) :
    raised A (x • H) = x • raised A H := by
  funext a i j
  simp only [raised,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm x]

private theorem act_mul₁ (x : S) (A B : Tensor S) :
    act (x • A) B = x • act A B := by
  funext i j
  simp only [act,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

private theorem act_mul₂ (x : S) (A B : Tensor S) :
    act A (x • B) = x • act A B := by
  funext i j
  simp only [act,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm x]

theorem cross_add₁ (d : S) (A B : Tensor S) (H : Connection S) :
    cross d (A+B) H = cross d A H + cross d B H := by
  have e : squareJet d (A+B) H = squareJet d A H + squareJet d B H := by
    funext i
    simp only [squareJet,act_add,add_act,smul_add,Pi.add_apply]
    abel
  rw [cross, e, first_add, raised_add₁, cross, cross]
  abel

theorem cross_add₂ (d : S) (A : Tensor S) (H K : Connection S) :
    cross d A (H+K) = cross d A H + cross d A K := by
  have e : squareJet d A (H+K) = squareJet d A H + squareJet d A K := by
    funext i
    simp only [squareJet,Pi.add_apply,act_add,add_act,smul_add]
    abel
  rw [cross, e, first_add, first_add, raised_add₂, cross, cross]
  abel

theorem cross_mul₁ (d x : S) (A : Tensor S) (H : Connection S) :
    cross d (x • A) H = x • cross d A H := by
  have e : squareJet d (x • A) H = x • squareJet d A H := by
    funext i
    simp only [squareJet,Pi.smul_apply,act_mul₁,act_mul₂,smul_add,smul_comm x d]
  rw [cross, e, first_mul, raised_mul₁, cross, smul_sub]

theorem cross_mul₂ (d x : S) (A : Tensor S) (H : Connection S) :
    cross d A (x • H) = x • cross d A H := by
  have e : squareJet d A (x • H) = x • squareJet d A H := by
    funext i
    simp only [squareJet,Pi.smul_apply,act_mul₁,act_mul₂,smul_add,smul_comm x d]
  rw [cross, e, first_mul, first_mul, raised_mul₂, cross, smul_sub]

theorem contract_add₁ (A B : Tensor S) (H K : Connection S) :
    contract (A+B) H K = contract A H K + contract B H K := by
  simp only [contract_eq,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring


theorem contract_add₂ (A : Tensor S) (H K M : Connection S) :
    contract A (H+M) K = contract A H K + contract A M K := by
  simp only [contract_eq,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring


theorem contract_add₃ (A : Tensor S) (H K M : Connection S) :
    contract A H (K+M) = contract A H K + contract A H M := by
  simp only [contract_eq,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring


theorem contract_mul₁ (x : S) (A : Tensor S) (H K : Connection S) :
    contract (x • A) H K = x * contract A H K := by
  simp only [contract_eq,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring


theorem contract_mul₂ (x : S) (A : Tensor S) (H K : Connection S) :
    contract A (x • H) K = x * contract A H K := by
  simp only [contract_eq,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring


theorem contract_mul₃ (x : S) (A : Tensor S) (H K : Connection S) :
    contract A H (x • K) = x * contract A H K := by
  simp only [contract_eq,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring


theorem kernel_add₁ (d : S) (A B : Tensor S) (H K : Connection S) :
    kernel d (A+B) H K = kernel d A H K + kernel d B H K := by
  simp only [kernel,neg_add, cross_add₁, contract_add₁, contract_add₂, contract_add₃]
  abel

theorem kernel_add₂ (d : S) (A : Tensor S) (H K M : Connection S) :
    kernel d A (H+M) K = kernel d A H K + kernel d A M K := by
  simp only [kernel,first_add, cross_add₂, contract_add₂]
  abel

theorem kernel_add₃ (d : S) (A : Tensor S) (H K M : Connection S) :
    kernel d A H (K+M) = kernel d A H K + kernel d A H M := by
  simp only [kernel,first_add, cross_add₂, contract_add₃]
  abel

theorem kernel_mul₁ (d : S) (x : S) (A : Tensor S) (H K : Connection S) :
    kernel d (x • A) H K = x * kernel d A H K := by
  simp only [kernel,← smul_neg, cross_mul₁, contract_mul₁, contract_mul₂, contract_mul₃]
  ring

theorem kernel_mul₂ (d : S) (x : S) (A : Tensor S) (H K : Connection S) :
    kernel d A (x • H) K = x * kernel d A H K := by
  simp only [kernel,first_mul, cross_mul₂, contract_mul₂]
  ring

theorem kernel_mul₃ (d : S) (x : S) (A : Tensor S) (H K : Connection S) :
    kernel d A H (x • K) = x * kernel d A H K := by
  simp only [kernel,first_mul, cross_mul₂, contract_mul₃]
  ring

end
#print axioms kernel_add₁
#print axioms kernel_mul₂
#print axioms kernel_mul₃
end ADM.Quantum.EinsteinVertex
