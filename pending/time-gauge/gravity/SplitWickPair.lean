import SplitWickSingle

/-! # All double contractions for a quadratic word -/
noncomputable section
namespace ADM.SplitWick.Family
variable {ι A : Type} [Ring A] [Algebra ℂ A] (F : Family ι A)
set_option maxHeartbeats 500000

theorem exact_linear (a : ι) (m : List ι) : F.Exact [a] m :=
  F.exact_head a [] m (by simp [Apart])

theorem expand_quadratic (D : ι → ι → ℂ) (a b : ι) (m : List ι) :
    F.expand D [a,b] [] m = F.W (a::b::m) +
      contract (D b) (fun r => F.W (a::r)) m +
      contract (D a) (fun r => F.W (b::r)) m +
      contract (D a) (contract (D b) F.W) m := by
  simp only [expand,List.nil_append,List.cons_append,contract_add]
  rw [F.W_swap b a m]
  abel

/-- For a quadratic against an arbitrary word the remainder after
the single contraction is exactly two ordered double deletions. -/
theorem quadratic (a b : ι) (m : List ι) :
    F.W [a,b] * F.W m - F.W m * F.W [a,b] =
      F.single [a,b] m + (contract (F.C a) (contract (F.C b) F.W) m -
        contract (flip F.C a) (contract (flip F.C b) F.W) m) := by
  rw [commutator,expand_quadratic,expand_quadratic]
  simp only [single,slots_cons,slots_nil,List.nil_append,List.cons_append,add_zero]
  simp only [contract,flip,sub_smul,slots_sub]
  abel

theorem pair (a b c d : ι) :
    F.W [a,b] * F.W [c,d] - F.W [c,d] * F.W [a,b] =
      F.single [a,b] [c,d] +
        ((F.C a c * F.C b d + F.C a d * F.C b c) -
         (F.C c a * F.C d b + F.C c b * F.C d a)) • (1:A) := by
  rw [quadratic]
  simp only [contract_cons,contract_nil,W_nil,flip,add_zero]
  module

theorem exact_pair (a b c d : ι)
    (h : F.C a c * F.C b d + F.C a d * F.C b c = F.C c a * F.C d b + F.C c b * F.C d a) :
    F.Exact [a,b] [c,d] := by
  rw [Exact,pair,h,sub_self,zero_smul,add_zero]

/-- At one unsplit site the two orders leave a nonzero central term
for canonical contractions with nonzero b. -/
theorem same_site (p q : ι) (b : ℂ)
    (hpq : F.C p q = -(Complex.I*b/2)) (hqp : F.C q p = Complex.I*b/2)
    (hqq : F.C q q = b/2) :
    F.W [p,q] * F.W [q,q] - F.W [q,q] * F.W [p,q] =
      (-2*Complex.I*b) • F.W [q,q] - (Complex.I*b^2) • (1:A) := by
  rw [pair]
  simp only [single,slots_cons,slots_nil,List.nil_append,List.cons_append,hpq,hqp,hqq]
  module

#print axioms exact_linear
#print axioms expand_quadratic
#print axioms quadratic
#print axioms pair
#print axioms exact_pair
#print axioms same_site
end ADM.SplitWick.Family
