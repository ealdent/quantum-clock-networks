import Formal.ClockInterveneSeedRotations

/-! Classical shared preparation cost under exact conservation. Just the joint hit at the equal settings forces 2m−1 possible values, even allowing arbitrary detector and spectra. This many suffice for all labeled answers. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
namespace Seed
open Internal Bridge
variable {I J O : Type} {m : ℕ}
open Renew Pattern
def settings (m : ℕ) := span m + span m

instance labels [NeZero m] : NeZero (settings m) :=
  ⟨by have := NeZero.pos (span m); unfold settings; omega⟩

variable [NeZero m]

def test (m : ℕ) [NeZero m] :=
  play (Pattern.response m) (fun x => P x.1) (fun x => Q x.1) (step m)
    (prepare (settings m) true true (freshSource (Fin m)))

theorem table (i : Fin (settings m)) :
    test m ((i,i),true,true) = portion (settings m) * peak m i.val := by
  rw [test,formula,reduction (fresh _ _ _ _),sampled,actual_peak]

variable [Fintype A] [Fintype B] [Fintype O]

theorem tolerance (H K : A → ℝ) (F : B → ℝ) (t : ℝ) (T : Detector (A × B) O) (o : O)
    {R : Table (Question (settings m) × A × B)} (u : State R)
    (h : Invariant (ignoreLabel (sumLaw (H+K) F)) R)
    {k : ℕ} (c : costAtMost (right R) k) (lt : k < span m)
    {ε : ℝ} (e : ∀ i, |play T (fun x => H x.1) (fun x => K x.1) t R ((i,i),o) -
        test m ((i,i),true,true)| ≤ portion (settings m) * ε) :
    1 / ((span m:ℝ) * (m:ℝ)^3) ≤ ε := by
  have w : Invariant (sumLaw (H+K) F) (right R) :=
    fun x y a => sum_eq_zero fun i _ => h (i,x) (i,y) a
  apply imposed (right_state u) w c lt t T o
  intro n _ b
  let i : Fin (settings m) := ⟨n,b⟩
  specialize e i
  rw [formula,table,sampled,← mul_sub,abs_mul,abs_of_pos portion_pos] at e
  exact le_of_mul_le_mul_left e portion_pos

/-- Competitor gets the same two independent settings. Its turned
and untouched systems can be larger and its response can be joint. -/
def imitation (m k : ℕ) [NeZero m] :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (H K : A → ℝ) (F : B → ℝ) (t : ℝ) (T : Detector (A × B) Pair)
    (R : Table (Question (settings m) × A × B)),
    State R ∧ Invariant (ignoreLabel (sumLaw (H+K) F)) R ∧ costAtMost (right R) k ∧
    Bridge.conserving (sumLaw (H+K) F) T ∧
    play T (fun x => H x.1) (fun x => K x.1) t R = test m

theorem minimum (k : ℕ) : imitation m k ↔ span m ≤ k := by
  constructor
  · rintro ⟨A,B,a,b,H,K,F,t,T,R,u,h,c,_,fit⟩
    by_contra! lt
    have e := tolerance H K F t T (true,true) u h c lt (ε := 0) (fun _ => by simp [fit])
    have g := NeZero.pos m
    have f := NeZero.pos (span m)
    exact (by positivity : (0:ℝ) < 1 / ((span m:ℝ) * (m:ℝ)^3)).not_ge e
  intro b
  obtain ⟨s,v,⟨I,i,p,r,y,u,z⟩,_⟩ := same_hardware (m := m)
  refine ⟨Port m,Port m,inferInstance,inferInstance,P,Q,F,step m,Pattern.response m,
    prepare (settings m) true true (replacement m),(prepared_state _ _ s).1,
    include_coins _ _ _ v,?_,Pattern.fixed,?_⟩
  · rw [reduction (fresh _ _ _ _)]
    exact ⟨I,i,p,r,y,u.trans b,z⟩
  rw [test,Renew.initial,Renew.initial]
  exact substitute _ _ _ _ _ (freshSource (Fin m)) _ _ _ Pattern.fixed
end Seed
end Decision

end ClockNetwork.Intervene.Visibility
