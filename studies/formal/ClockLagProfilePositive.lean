import Formal.ClockLagProfileEvaluate

/-!
Integer polynomial certificates for separating the two signs at the minimal cap for each of the first six prefixes. Division and floating point are absent in the sign checks.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagProfile
open Readout Resonance Register Offset Apparatus Grouped

open SevenSteps (family population radius valid value gap steps listed short rate)
open PortPoly (skew)
open LagShape (Domain Level Test Least Rate)
open LotList (row moment)
open scoped Real
variable {a e m n k N D : ℕ} {δ t p u : ℝ} {T : Set ℝ} {f g : ℝ → ℝ → ℝ}
variable {W : Fin 4 → Fin m → ℕ}

def table1 : Table :=
  [(0,0,15813),
   (1,1,-1608),
   (1,2,-1608),
   (2,2,1810),
   (2,3,-1608),
   (3,3,-4)]

set_option maxHeartbeats 1400000 in
theorem success1 : Test family (ratios 1) 9 3 :=
  certify (xs:=table1) (D:=3) (by unfold Allowed;decide) (by unfold Correct;decide)

def table2 : Table :=
  [(0,0,63252),
   (1,1,-19296),
   (1,2,6432),
   (2,2,-19296),
   (2,3,30459),
   (2,4,-10355),
   (3,3,-30),
   (3,4,14)]

set_option maxHeartbeats 1400000 in
theorem success2 : Test family (ratios 2) 9 4 :=
  certify (xs:=table2) (D:=3) (by unfold Allowed;decide) (by unfold Correct;decide)

def table3 : Table :=
  [(0,0,-121206903552),
   (1,1,-121206903552),
   (1,2,223344817920),
   (2,2,14685164376),
   (2,3,-38204331408),
   (2,4,6797174712),
   (3,3,348273750),
   (3,4,810004195),
   (3,5,-201271353),
   (4,4,-23411806),
   (4,5,5473758)]

set_option maxHeartbeats 1400000 in
theorem success3 : Test family (ratios 3) 11 5 :=
  certify (xs:=table3) (D:=4) (by unfold Allowed;decide) (by unfold Correct;decide)

def table4 : Table :=
  [(0,0,1080306339840),
   (1,1,-1387626024960),
   (1,2,1243591888896),
   (2,2,108811477824),
   (2,3,-120670175520),
   (2,4,10840010208),
   (3,3,-1940001480),
   (3,4,3072101550),
   (3,5,-523949325),
   (3,6,23264039),
   (4,4,-14467668),
   (4,5,-3707940),
   (4,6,657016)]

set_option maxHeartbeats 1400000 in
theorem success4 : Test family (ratios 4) 11 6 :=
  certify (xs:=table4) (D:=4) (by unfold Allowed;decide) (by unfold Correct;decide)

def table5 : Table :=
  [(0,0,7683212086200267079680),
   (1,1,-242120089539058139136),
   (1,2,-1985041090514062393344),
   (2,2,77043857298206077440),
   (2,3,135618660955988156160),
   (2,4,29918227150218412800),
   (3,3,-5787386416247328720),
   (3,4,-6068840954003769150),
   (3,5,-739712076928325703),
   (3,6,48880054654963413),
   (4,4,215097212456694360),
   (4,5,101013860507095260),
   (4,6,-6041402955854900),
   (5,5,-3112977542758416),
   (5,6,176390428896656)]

set_option maxHeartbeats 1400000 in
theorem success5 : Test family (ratios 5) 13 6 :=
  certify (xs:=table5) (D:=5) (by unfold Allowed;decide) (by unfold Correct;decide)

def table6 : Table :=
  [(0,0,2057630474198148944002465923072),
   (1,1,-513499284474968040888588042240),
   (1,2,-50890162087013795267044442112),
   (2,2,55934133346726867792674422784),
   (2,3,1208711257391131324979871744),
   (2,4,-75297396006043172045586432),
   (3,3,-3016247741279214969860259840),
   (3,4,357720497686618948799318016),
   (3,5,-17567388826055612545526784),
   (3,6,290143913876542738670592),
   (4,4,75539963113493850539043840),
   (4,5,-19513911891455178494760000),
   (4,6,1983341300549530085740856),
   (4,7,-85972610597940238719204),
   (4,8,1273323835217645301740),
   (5,5,-655066556253135750706560),
   (5,6,227979985840978323263200),
   (5,7,-28149833174306183882010),
   (5,8,1378962036181719015919),
   (5,9,-21935195684407203381)]

set_option maxHeartbeats 1400000 in
theorem success6 : Test family (ratios 6) 13 9 :=
  certify (xs:=table6) (D:=5) (by unfold Allowed;decide) (by unfold Correct;decide)

end ClockNetwork.LagProfile
