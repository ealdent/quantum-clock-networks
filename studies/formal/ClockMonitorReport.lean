import Formal.ClockMonitorResponse

/-!
Allow the same observer for any pair of private
source vectors. Distinguish testing each answer at
one law from testing every group under every law.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (L : Model d X Y) (N : ZMod d → Test d Y) (r : Y → ℂ)
variable (h : weight r = 1) (b : ℝ) (z : 0 ≤ b) (see : Bool)
variable (φ ψ : Source d) (hφ : weight φ = 1) (hψ : weight ψ = 1)

def measurement := (∀ i c, Effect (N i c)) ∧ ∀ c, ∑ i, N i c = 1
def access := see = true ∨ ∀ i, N i true = N i false
def limited := measurement N ∧ access N see ∧ ∀ i, safe L (N i) φ ψ b
def protectedAll := measurement N ∧ access N see ∧
  ∀ α β : Source d, weight α = 1 → weight β = 1 →
    ∀ S : Finset (ZMod d), safe L (fun c => ∑ i ∈ S, N i c) α β b
def score := Event.score L r (fun i => watch (N i) X)
def accuracy := (∑ i, chance (N i) r true i)/(d:ℝ)

omit [Fintype X] [Fintype Y] [NeZero d] in
theorem watch_sum (S : Finset (ZMod d)) :
    (∑ i ∈ S, watch (N i) X) = watch (fun c => ∑ i ∈ S, N i c) X := by
  apply LinearMap.ext
  intro u
  funext t
  rcases t with ⟨⟨p,l,k,j⟩,y⟩
  simp only [LinearMap.sum_apply,sum_apply,at_view]

include hφ hψ in
theorem restrict (g : protectedAll L N b see) : limited L N b see φ ψ := by
  refine ⟨g.1,g.2.1,fun i => ?_⟩
  simpa using g.2.2 φ ψ hφ hψ {i}

variable (m : measurement N)
include m in
theorem complete :
    (∀ i, Effect (watch (N i) X)) ∧ ∑ i, watch (N i) X = 1 := by
  refine ⟨fun i => watch_effect (N i) (m.1 i),?_⟩
  rw [watch_sum]
  apply LinearMap.ext
  intro u
  funext t
  rcases t with ⟨⟨p,l,k,j⟩,y⟩
  rw [at_view,m.2]
  rfl

include h m
theorem sure (c : Bool) (j : ZMod d) : ∑ i, chance (N i) r c j = 1 := by
  let v := packet j r
  have a : ∑ i, dot v (N i c v) = dot v ((∑ i, N i c) v) := by
    rw [LinearMap.sum_apply,dot]
    simp only [dot,sum_apply,mul_sum]
    exact sum_comm
  change ∑ i, (dot v (N i c v)).re = _
  rw [← Complex.re_sum,a,m.2,Module.End.one_apply,dot_self,Complex.ofReal_re,packet_mass r h]

theorem actual :
    score L N r = (4/(d:ℝ) + accuracy N r)/5 := by
  let f (i : ZMod d) := (4*chance (N i) r false 0 + chance (N i) r true i)/5
  have w (x : ZMod d) : ∑ y, f (Event.lag (x,y)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.subLeft x) f
  have g (q : Choice d) : outcome L (watch (N (Event.lag q)) X) r q = f (Event.lag q) :=
    response L _ r q
  rw [score,Event.score,Fintype.sum_prod_type]
  simp only [g,w,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  unfold f accuracy
  rw [← sum_div,sum_add_distrib,← mul_sum,sure N r h m]
  have p := Event.pos_d (d:=d)
  field_simp

end ClockNetwork.Monitor
