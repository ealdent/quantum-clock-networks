# Vacuum evaluation at arbitrary background

Import `SplitFlatVac`. The theorem `ADM.Split.FlatPair.vac_displaced z d P`
gives the vacuum expectation of the displaced Wick block P as its real
polynomial evaluated at z and embedded in ℂ. It covers every grid,
configuration and real amplitude d, including zero.

`displacedSplit` multiplies both the creation and annihilation parts by d
and adds the scalar background to the creation side. Their contraction
therefore scales by d². For a normal-ordered insertion only the scalar
survives between vacuum vectors. `vac_displaced_word` iterates this fact,
and linearity gives the block formula. Products of separately Wick-ordered
blocks can have additional cross contractions.
