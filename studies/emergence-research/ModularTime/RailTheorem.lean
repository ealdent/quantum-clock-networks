import ModularTime.RailSurvival

noncomputable section
namespace ModularTime.Transport
open Filter Topology

open Finset
variable {I V : Type*} [AddCommGroup V] [Module ℂ V]
  {D E : I → Module.End ℂ V} {x : V} {q : ℕ → V →ₗ[ℂ] ℂ}
  {v : ℕ → V} {n : ℕ}

def moments (A : Module.End ℂ V) (f : V →ₗ[ℂ] ℂ) (u : V) (m : ℕ) := f ((A^m) u)

/-- From the nearest-neighbour recurrence and a last diagonal change to
the first surviving coefficient in the squared modulus. The index n is
the number of links, one less than the number of sites. -/
theorem terminal_effect (h : Terminal D E x q v n) (a : I) (pos : 0<n)
    {s r : ℝ} (first : h.right.stay a 0=s)
    (weight : (∏ i ∈ range n, h.left.up a i)*h.change a*
        (∏ i ∈ range n, h.right.up a i)=(r:ℂ))
    (opposite : (∑ i ∈ range (n+1), h.left.stay a i)+
                 (∑ i ∈ range (n+1), h.right.stay a i)=0) :
    let f := intensity (amplitude (moments (D a) (q 0) x))
    let g := intensity (amplitude (moments (E a) (q 0) x))
    (∀ k, k ≤ 2*n+1 → f k=g k) ∧
      f (2*n+2)-g (2*n+2)=2*(-1:ℂ)^n*s*r/((2*n+1).factorial:ℂ) := by
  have eq (j : ℕ) (k : j ≤ 2*n) :
      moments (D a) (q 0) x j=moments (E a) (q 0) x j := by
    simpa only [product_replicate,moments] using h.quiet (List.replicate j a) (by simpa)
  have zero : moments (D a) (q 0) x 0=1 := by simp [moments,h.right.at_zero]
  have one : moments (D a) (q 0) x 1=s := by
    rw [eq 1 (by omega)]
    simp only [moments,pow_one,h.right.first,h.right.at_zero,h.right.above,
      first,mul_zero,mul_one,add_zero]
  have odd := (h.first_change a).trans weight
  have even := h.second_change a
  rw [opposite,mul_zero,sub_eq_zero] at even
  obtain ⟨t,u⟩ := series_change pos eq zero one odd even
  refine ⟨?_,u⟩
  intro k bound
  by_cases small : k ≤ 2*n
  · apply intensity_eq
    intro j hj
    rw [amplitude,amplitude,eq j (hj.trans small)]
  rw [show k=2*n+1 by omega]
  exact t

end ModularTime.Transport

