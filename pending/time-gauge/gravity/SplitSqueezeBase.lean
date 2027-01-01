import SplitFlatSharp

/-! # A canonical family with independent metric and momentum widths -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

variable {ι : Type}

def stretch (w : ι → ℝ) (G : Family ι Repeat.End) : Family ι Repeat.End where
  φ a := (w a:ℂ) • G.φ a
  C a b := ((w a:ℂ) * (w b:ℂ)) * G.C a b
  ccr a b := by
    rw [mul_comm (w b:ℂ) (w a:ℂ),←mul_sub,←smul_smul,←G.ccr]
    simp only [smul_mul_assoc,mul_smul_comm]
    module

theorem stretch_word (w : ι → ℝ) (G : Family ι Repeat.End) (l : List ι) :
    (stretch w G).W l = (mono w l:ℂ) • G.W l := by
  suffices ∀ k : ℕ, ∀ l : List ι, l.length ≤ k →
    (stretch w G).W l = (mono w l:ℂ) • G.W l from this _ l le_rfl
  intro k
  induction k with
  | zero =>
    intro s hs
    simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hs),mono]
  | succ k ih =>
    rintro (_ | ⟨a,s⟩) hs
    · simp [mono]
    have h := Nat.le_of_succ_le_succ hs
    rw [Family.W_cons, Family.W_cons,mono_cons,Complex.ofReal_mul,
      show (stretch w G).φ a = (w a:ℂ) • G.φ a from rfl,ih s h,smul_mul_assoc,
      mul_smul_comm,smul_smul,smul_sub]
    congr 1
    rw [SplitWick.contract,SplitWick.contract,←slots_smul]
    apply slots_congr
    intro b t ht
    rw [ih t ((cut_info ht).2.1.le.trans h),smul_smul,smul_smul]
    obtain ⟨u,v,rfl,rfl⟩ := cut_iff.mp ht
    congr 1
    simp only [stretch,mono,List.map_append,List.prod_append,List.map_cons,
      List.prod_cons,Complex.ofReal_mul]
    ring

theorem stretch_wick (w : ι → ℝ) (G : Family ι Repeat.End) {P : Block ι} {a : ℝ}
    (h : P.On (fun l => mono w l = a)) :
    P.wick (stretch w G) = (a:ℂ) • P.wick G := by
  rw [Block.wick,Block.wick,Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  by_cases hc : P.c i = 0
  · simp [hc]
  rw [stretch_word,h i hi hc,smul_comm]

def weight (r : ℝ) (a : Addr n Slot) := if a.2.2 then r else 1

def system (n : ℕ) (d r : ℝ) :=
  stretch (weight r) (Semi.displaced (Fock n) (diagStep n) d)

theorem fields (d r : ℝ) (a : Addr n Slot) :
    (system n d r).φ a = (diagStep n a:ℂ) • (1:Repeat.End) +
      ((if a.2.2 then d*r else d:ℝ):ℂ) • (Fock n).φ a := by
  simp only [system,stretch,Semi.displaced_φ,weight,diagStep]
  split
  · rw [Complex.ofReal_zero,zero_smul,zero_add,zero_add,smul_smul,Complex.ofReal_mul,mul_comm]
  · rw [Complex.ofReal_one,one_smul]

theorem canonical (n : ℕ) (d r : ℝ) :
    CCR (fun a b => d^2 * r * symp n a b) (system n d r) := by
  intro a b
  change (weight r a:ℂ) * (weight r b:ℂ) * ((d:ℂ)^2 * (Fock n).C a b) -
    (weight r b:ℂ) * (weight r a:ℂ) * ((d:ℂ)^2 * (Fock n).C b a) = _
  rw [mul_comm (weight r b:ℂ),←mul_sub,←mul_sub,W.quantum_law n Slot a b]
  cases ha : a.2.2 <;> cases hb : b.2.2 <;>
    simp only [weight,symp,ha,hb,ite_true,Bool.false_eq_true,ite_false,Bool.true_eq_false] <;>
    split <;> push_cast <;> ring

#print axioms stretch_word
#print axioms stretch_wick
#print axioms fields
#print axioms canonical

end ADM.Split.Squeeze
