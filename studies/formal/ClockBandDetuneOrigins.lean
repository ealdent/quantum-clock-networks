import Formal.ClockBandDetuneCost

/-!
For any finite system, whether or not occupations are
resolved, exact annihilation on any interval of possible
origins extends to all origins. This uses one-variable
interpolation only and keeps the schedule fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandDetune
open Readout Resonance Register Offset Apparatus Grouped

open PhaseDrift
open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


omit [Fintype Z] in
theorem add_time (F : Z → ℝ) (s v : ℝ) :
    Batch.start F v (ExchangeRead.phase F s) = ExchangeRead.phase F (s+v) := by
  funext i
  simp only [Batch.start,Pi.mul_apply,ExchangeRead.phase,mul_add,ToneRead.add]

theorem whole (h : State ρ) (b : Effect M) (l : s < t)
    (z : ∀ d, Origins F s t d → Batch.chance M F ρ a d f = 0) :
    ∀ d, Unknown F d → Batch.chance M F ρ a d f = 0 := by
  obtain ⟨v,q,u⟩ := PhaseDrift.small (PhaseDrift.frequency (I:=I) F)
    (PhaseDrift.width F I) (sub_pos.mpr l)
  rintro _ ⟨w,rfl⟩
  have g := Epoch.unit F s
  rw [show ExchangeRead.phase F w = Batch.start F (w-s) (ExchangeRead.phase F s) by
    rw [add_time,add_sub_cancel]]
  refine (Batch.zero h (Batch.unit F a f (unit_start F (w-s) g)) b).mpr ?_
  intro x
  rw [PhaseDrift.rotate]
  refine sweep q ?_ (fun y => spin (y*(w-s)))
  intro k
  have e := z _ (inside s t F _ ⟨_,u k,rfl⟩)
  have p := (Batch.zero h (Batch.unit F a f (unit_start F _ g)) b).mp e x
  rw [PhaseDrift.rotate] at p
  exact p

theorem somewhere (h : State ρ) (b : Effect M) (l : s < t)
    (y : Unknown F d) (k : 0 < Batch.chance M F ρ a d f) :
    ∃ e, Origins F s t e ∧ 0 < Batch.chance M F ρ a e f := by
  by_contra! z
  apply k.ne'
  apply whole h b l _ d y
  intro e p
  refine le_antisymm (z e p) ?_
  obtain ⟨v,_,rfl⟩ := p
  exact (Frozen.interval (Batch.prepared h (Batch.unit F a f (Epoch.unit F v))).positive b).1

theorem any_interval (h : State ρ) (l : s < t) :
    Possible (Origins F s t) F ρ n ↔ Possible (Unknown F) F ρ n := by
  constructor
  · rintro ⟨I,c,k,a,M,f,b,z,e,⟨v,_,g⟩,p⟩
    exact ⟨I,c,k,a,M,f,b,whole h b l z,e,⟨v,g⟩,p⟩
  rintro ⟨I,c,k,a,M,f,b,z,e,g,p⟩
  refine ⟨I,c,k,a,M,f,b,?_,somewhere h b l g p⟩
  rintro d ⟨v,_,u⟩
  exact z d ⟨v,u⟩

end ClockNetwork.BandDetune
