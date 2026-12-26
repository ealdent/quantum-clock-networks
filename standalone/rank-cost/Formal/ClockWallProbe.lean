import Formal.ClockLocalSlides

/-!
Observe whether a wall is present at a single specified site.
The skew commutator with the full Hamiltonian reduces to local
slides on the two incident links.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Readout
open scoped ComplexConjugate

def mark (x : Basis n q) : ℂ := if Wall.broken x.1 0 then 1 else 0
def filterSite (u : Wave n q) := fun x => mark x * u x
def siteForm (u v : Wave n q) := dot u (filterSite v)
def exchange (u v : Wave n q) := siteForm u (H v) - siteForm (H u) v

variable (u v w : Wave n q)

omit [NeZero q] in
theorem mark_real (x : Basis n q) : conj (mark x) = mark x := by
  unfold mark; split <;> simp

theorem mark_dot : dot (filterSite u) v = siteForm u v := by
  simp only [siteForm,dot,filterSite,map_mul,mark_real,mul_assoc]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem site_adjoint : conj (siteForm u v) = siteForm v u := by
  rw [siteForm,dual,mark_dot]

theorem site_linear (a b : ℂ) :
    siteForm u (fun x => a*v x + b*w x) = a*siteForm u v + b*siteForm u w := by
  rw [← mark_dot,← mark_dot,← mark_dot,linear_dot]

theorem exchange_adjoint : conj (exchange u v) = -exchange v u := by
  rw [exchange,exchange,map_sub,site_adjoint,site_adjoint,neg_sub]

theorem exchange_linear (a b : ℂ) :
    exchange u (fun x => a*v x + b*w x) = a*exchange u v + b*exchange u w := by
  have k : H (fun x => a*v x+b*w x) = fun x => a*H v x+b*H w x :=
    funext fun x => linear v w x a b
  rw [exchange,k,site_linear,site_linear,exchange,exchange]; ring

omit [NeZero q] in
theorem live_link (x y : Basis n q) :
    mark x * (if Wall.Bond (rule n) x y then v x - v y else 0) -
      (if Wall.Bond (rule n) x y then filterSite v x - filterSite v y else 0) =
      if changes x y then (mark y - mark x) * v y else 0 := by
  by_cases d : Wall.Bond (rule n) x y
  · by_cases p : Wall.broken x.1 0 <;> by_cases k : Wall.broken y.1 0 <;>
      simp [changes,d,filterSite,mark,p,k]
  simp [changes,d]

theorem live_rows (x : Basis n q) :
    filterSite (H v) x - H (filterSite v) x =
      ∑ y, if changes x y then (mark y - mark x) * v y else 0 := by
  change mark x * H v x - _ = _
  rw [explicit,explicit,mul_add,mul_sum,add_sub_add_comm,
    show mark x * (↑(Wall.price (rule n) x) * v x) =
      ↑(Wall.price (rule n) x) * filterSite v x from mul_left_comm ..,
    sub_self,zero_add,← sum_sub_distrib]
  exact sum_congr rfl fun y _ => live_link v x y

theorem local_exchange :
    exchange u v =
      ∑ x, ∑ y, if changes x y then conj (u x) * ((mark y - mark x) * v y) else 0 := by
  rw [exchange,siteForm,siteForm,← hermitian,dot,dot,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sub,live_rows,mul_sum]
  exact sum_congr rfl fun y _ => by split <;> simp

end ClockNetwork.Resonance
