# Does this hold for our universe?

30 December 2026 · Research notes, in progress · Unreviewed, with Lean checks

The [answer so far](../VERDICT.md) has conditions: the universe never changes, all clocks run evenly at one rate, somebody says what the clocks and the parts are, black holes have two sides, and gravity enters in simplified models. This study takes these conditions one by one and tries to replace each of them by something that has been observed, or to show that it cannot be done.

## Done so far

> **What is measured is enough.** Let every clock always show something. The agreement of the clocks is then exactly one minus half of the scatter, which is the mean square difference of the hands of two clocks ([Scatter](Scatter.lean) `agreement`). A single clock is off from the common hand by half of this scatter on average (`half`). At each moment the hands of the single clocks show the moment, with an error that follows from the scatter and the number of clocks. The clocks need not be alike (`shows`, `nearly`).

> **Clocks need not be perfect.** Let the hands turn unevenly by up to $\varepsilon$. The moments are not blurred by this. They can still be told apart perfectly, and the law still takes each exactly to the next. The imperfection only limits how many moments there are, to about $\frac1{4\varepsilon}$ if the clocks agree well and there are many ([Imperfect](Imperfect.lean) `emerges`, `crowd`).
