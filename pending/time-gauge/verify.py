#!/usr/bin/env python3
"""Replay from this checkout without changing tracked files or fetching packages."""
from concurrent.futures import ThreadPoolExecutor
import os
import re
from pathlib import Path
from shutil import which
import subprocess
import sys
import tempfile
from threading import Semaphore

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "gauge/Monodromy.lean": 10,
    "gauge/Freedom.lean": 5,
    "gauge/Pointer.lean": 4,
    "rigidity/Rigid.lean": 15,
    "rigidity/Loop.lean": 8,
    "rigidity/Wrap.lean": 4,
    "code/Propagator.lean": 6,
    "code/Neutral.lean": 4,
    "code/Average.lean": 5,
    "spectrum/Sumset.lean": 5,
    "spectrum/Commutant.lean": 6,
    "spectrum/Cancellation.lean": 8,
    "jt/Anchor.lean": 8,
    "parts/Restricted.lean": 10,
    "parts/Entangle.lean": 11,
    "cut/Cut.lean": 21,
    "field/Field.lean": 43,
    "field/Negativity.lean": 26,
    "apart/Apart.lean": 29,
    "order/Rule.lean": 15,
    "order/Emerge.lean": 24,
    "order/Arrow.lean": 14,
    "order/Axes.lean": 6,
    "line/Line.lean": 14,
    "line/Law.lean": 16,
    "line/Count.lean": 14,
    "sharp/Sharp.lean": 42,
    "rebuild/Rebuild.lean": 29,
    "relativity/Spacetime.lean": 10,
    "relativity/Slice.lean": 7,
    "relativity/Covariance.lean": 13,
    "relativity/Turn.lean": 10,
    "relativity/Newton.lean": 6,
    "relativity/Cone.lean": 8,
    "relativity/Flat.lean": 11,
    "relativity/Noncommuting.lean": 12,
    "spacetime/Table.lean": 7,
    "spacetime/Invariant.lean": 4,
    "spacetime/Later.lean": 6,
    "spacetime/Round.lean": 8,
    "spacetime/Light.lean": 6,
    "spacetime/Sole.lean": 3,
    "spacetime/Place.lean": 5,
    "spacetime/Arise.lean": 6,
    "spacetime/Model.lean": 5,
    "spacetime/Phase.lean": 6,
    "spacetime/Speed.lean": 8,
    "spacetime/Small.lean": 2,
    "spacetime/Four.lean": 5,
    "spacetime/Exchange.lean": 7,
    "broken/Bend.lean": 4,
    "broken/Curve.lean": 5,
    "broken/Timeless.lean": 8,
    "broken/Sign.lean": 4,
    "broken/Bundle.lean": 3,
    "broken/Frame.lean": 8,
    "broken/Motion.lean": 3,
    "broken/Wave.lean": 4,
    "broken/Kept.lean": 3,
    "broken/Seen.lean": 4,
    "broken/Frozen.lean": 4,
    "broken/Source.lean": 2,
    "broken/Gap.lean": 3,
    "matter/Vary.lean": 3,
    "matter/One.lean": 6,
    "matter/Flow.lean": 8,
    "matter/Energy.lean": 3,
    "matter/Expand.lean": 4,
    "matter/Cosmos.lean": 7,
    "matter/Filled.lean": 8,
    "matter/Swing.lean": 10,
    "matter/Tied.lean": 5,
    "divisions/Gram.lean": 5,
    "divisions/Schmidt.lean": 13,
    "divisions/Family.lean": 10,
    "divisions/Orbits.lean": 8,
    "divisions/Kernel.lean": 8,
    "divisions/Splits.lean": 9,
    "divisions/Divisions.lean": 17,
    "divisions/Unique.lean": 11,
    "divisions/Change.lean": 20,
    "divisions/Example.lean": 15,
    "divisions/General.lean": 25,
    "divisions/Near.lean": 11,
    "divisions/Reading.lean": 17,
    "own/Pull.lean": 4,
    "own/Load.lean": 2,
    "own/Both.lean": 6,
    "own/Alone.lean": 14,
    "own/Grow.lean": 11,
    "many/Settle.lean": 2,
    "many/Shared.lean": 7,
    "many/Exact.lean": 5,
    "many/Never.lean": 9,
    "many/Fade.lean": 3,
    "many/Zero.lean": 4,
    "many/Clock.lean": 4,
    "many/Modes.lean": 9,
    "many/Edge.lean": 5,
    "many/Whole.lean": 7,
    "waves/Thin.lean": 2,
    "waves/Mixed.lean": 6,
    "waves/Stretch.lean": 6,
    "waves/Stays.lean": 3,
    "waves/Packet.lean": 4,
    "waves/Paths.lean": 5,
    "waves/Fixed.lean": 4,
    "waves/Runs.lean": 4,
    "waves/Holds.lean": 5,
    "waves/Trial.lean": 4,
    "waves/Equation.lean": 5,
    "waves/Lasts.lean": 6,
    "waves/Shapes.lean": 4,
    "waves/Ours.lean": 7,
    "waves/Ticks.lean": 6,
    "waves/Smooth.lean": 4,
    "waves/Work.lean": 2,
    "waves/Level.lean": 3,
    "waves/Stands.lean": 4,
    "waves/Slopes.lean": 3,
    "waves/Undress.lean": 4,
    "waves/Every.lean": 5,
    "waves/Close.lean": 6,
    "waves/Clocked.lean": 5,
    "waves/Actual.lean": 4,
    "waves/Universe.lean": 9,
    "waves/Kinds.lean": 6,
    "waves/Cutoff.lean": 3,
    "waves/Weigh.lean": 4,
    "waves/Spread.lean": 3,
    "waves/Second.lean": 3,
    "waves/Rises.lean": 3,
    "waves/Slowly.lean": 3,
    "waves/Tight.lean": 3,
    "waves/Local.lean": 3,
    "waves/Inside.lean": 3,
    "waves/Settled.lean": 3,
    "waves/Fairly.lean": 4,
    "waves/Outcome.lean": 6,
    "waves/Six.lean": 8,
    "waves/Limits.lean": 5,
    "endless/Quiet.lean": 6,
    "endless/Crowd.lean": 3,
    "endless/Joint.lean": 2,
    "endless/Entry.lean": 3,
    "endless/Ahead.lean": 4,
    "endless/Matter.lean": 4,
    "endless/Toll.lean": 7,
    "endless/Endless.lean": 6,
    "endless/Sea.lean": 4,
    "endless/Regardless.lean": 5,
    "endless/Spent.lean": 5,
    "endless/Exactly.lean": 4,
    "endless/Arrivals.lean": 3,
    "endless/Dwindle.lean": 2,
    "endless/Explicit.lean": 4,
    "forever/Bracket.lean": 5,
    "forever/Comoving.lean": 4,
    "forever/Carries.lean": 3,
    "forever/Pairs.lean": 7,
    "forever/Throng.lean": 3,
    "forever/Rooted.lean": 4,
    "forever/Radix.lean": 1,
    "forever/Onward.lean": 4,
    "forever/Holding.lean": 4,
    "forever/Sums.lean": 4,
    "forever/Settles.lean": 2,
    "forever/Shares.lean": 3,
    "forever/Covers.lean": 4,
    "forever/Possible.lean": 3,
    "late/Reach.lean": 3,
    "late/Logarithm.lean": 6,
    "late/Calm.lean": 6,
    "late/Between.lean": 9,
    "capped/Excited.lean": 3,
    "capped/Guests.lean": 5,
    "capped/Abides.lean": 3,
    "capped/Closes.lean": 5,
    "capped/Lasting.lean": 4,
    "capped/Wavelength.lean": 5,
    "capped/Sorts.lean": 4,
    "late/Orders.lean": 10,
    "late/Ladder.lean": 3,
    "late/Ties.lean": 8,
    "unlimited/Fields.lean": 2,
    "unlimited/Budget.lean": 5,
    "unlimited/Hush.lean": 3,
    "unlimited/Realm.lean": 3,
    "unlimited/Follow.lean": 5,
    "unlimited/Driven.lean": 4,
    "unlimited/Single.lean": 4,
    "unlimited/Heavier.lean": 5,
    "unlimited/Circle.lean": 3,
    "unlimited/Bounded.lean": 4,
    "unlimited/Unlimited.lean": 5,
    "unlimited/Limitless.lean": 5,
    "unlimited/Quanta.lean": 3,
    "unlimited/Canonical.lean": 6,
    "unlimited/Amplitude.lean": 4,
    "unlimited/Oscillator.lean": 3,
    "unlimited/Gravitons.lean": 3,
    "unlimited/Relic.lean": 2,
    "unlimited/Readout.lean": 4,
    "direct/Sinks.lean": 6,
    "direct/Beside.lean": 5,
    "direct/Upheld.lean": 4,
    "direct/Linear.lean": 3,
    "direct/Paired.lean": 8,
    "direct/York.lean": 5,
    "direct/Positive.lean": 3,
    "direct/Einstein.lean": 3,
    "direct/Alike.lean": 2,
    "direct/Threshold.lean": 1,
    "direct/Dimensions.lean": 5,
    "direct/Steep.lean": 4,
    "direct/Falling.lean": 3,
    "direct/Abating.lean": 4,
    "direct/Together.lean": 4,
    "questions/Overlap.lean": 6,
    "questions/Linked.lean": 3,
    "questions/Price.lean": 4,
    "questions/Solutions.lean": 3,
    "questions/Lowest.lean": 3,
    "direct/Root.lean": 4,
    "questions/Division.lean": 4,
    "questions/Moved.lean": 4,
    "questions/Built.lean": 4,
    "questions/Ruler.lean": 5,
    "questions/Needed.lean": 2,
    "questions/Arises.lean": 3,
    "questions/Allowed.lean": 2,
    "questions/Again.lean": 3,
    "questions/InStep.lean": 3,
    "questions/Disturbed.lean": 4,
    "questions/Factor.lean": 3,
    "questions/Blurred.lean": 4,
    "questions/Carrier.lean": 3,
    "questions/Volume.lean": 5,
    "questions/Direction.lean": 4,
    "questions/Chances.lean": 2,
    "questions/Woven.lean": 3,
    "questions/Steady.lean": 2,
    "questions/Rough.lean": 2,
    "questions/Unfrozen.lean": 3,
    "questions/Another.lean": 2,
    "questions/Coarse.lean": 5,
    "questions/Carried.lean": 6,
    "questions/Lawful.lean": 5,
    "questions/Averaged.lean": 5,
    "questions/Stepwise.lean": 4,
    "questions/Always.lean": 4,
    "questions/Unsure.lean": 4,
    "questions/Pace.lean": 5,
    "questions/Bound.lean": 3,
    "questions/Unchanged.lean": 3,
    "questions/Floor.lean": 2,
    "questions/Solely.lean": 2,
    "questions/Weakly.lean": 2,
    "questions/Almost.lean": 3,
    "questions/Passes.lean": 4,
    "questions/Routes.lean": 8,
    "questions/Agrees.lean": 5,
    "questions/Represent.lean": 5,
    "questions/Solve.lean": 3,
    "questions/Slices.lean": 2,
    "questions/Aloof.lean": 2,
    "questions/Boundless.lean": 5,
    "questions/Typical.lean": 3,
    "questions/Occurs.lean": 2,
    "questions/Measured.lean": 3,
    "questions/Slight.lean": 3,
    "questions/Kasner.lean": 7,
    "questions/Untold.lean": 6,
    "questions/Departs.lean": 6,
    "questions/Vast.lean": 6,
    "questions/Wide.lean": 6,
    "questions/Plenty.lean": 4,
    "questions/Common.lean": 3,
    "questions/Gradual.lean": 5,
    "questions/Swells.lean": 3,
}
# Files that import others here. Each is compiled after the files it lists.
IMPORTS = {
    "order/Emerge.lean": ("order/Rule.lean",),
    "order/Arrow.lean": ("order/Emerge.lean",),
    "order/Axes.lean": ("order/Arrow.lean",),
    "line/Law.lean": ("order/Emerge.lean", "line/Line.lean"),
    "line/Count.lean": ("line/Law.lean",),
    "sharp/Sharp.lean": ("field/Negativity.lean",),
    "rebuild/Rebuild.lean": ("field/Field.lean",),
    "relativity/Slice.lean": ("relativity/Spacetime.lean",),
    "relativity/Covariance.lean": ("relativity/Slice.lean", "line/Line.lean"),
    "relativity/Turn.lean": ("line/Line.lean",),
    "relativity/Newton.lean": ("relativity/Turn.lean",),
    "relativity/Cone.lean": ("relativity/Turn.lean",),
    "relativity/Noncommuting.lean": ("line/Count.lean",),
    "spacetime/Later.lean": ("spacetime/Invariant.lean",),
    "spacetime/Round.lean": ("spacetime/Later.lean",),
    "spacetime/Light.lean": ("spacetime/Round.lean", "spacetime/Table.lean"),
    "spacetime/Sole.lean": ("spacetime/Light.lean",),
    "spacetime/Place.lean": ("spacetime/Table.lean",),
    "spacetime/Arise.lean": ("spacetime/Sole.lean", "spacetime/Place.lean"),
    "spacetime/Model.lean": ("spacetime/Arise.lean",),
    "spacetime/Speed.lean": ("spacetime/Model.lean",),
    "spacetime/Phase.lean": ("spacetime/Model.lean", "relativity/Covariance.lean"),
    "spacetime/Small.lean": ("spacetime/Arise.lean",),
    "spacetime/Four.lean": ("spacetime/Model.lean",),
    "spacetime/Exchange.lean": ("spacetime/Four.lean",),
    "broken/Bend.lean": ("spacetime/Table.lean",),
    "broken/Curve.lean": ("broken/Bend.lean",),
    "broken/Timeless.lean": ("broken/Curve.lean", "spacetime/Exchange.lean"),
    "broken/Sign.lean": ("broken/Timeless.lean",),
    "broken/Frame.lean": ("broken/Bundle.lean", "broken/Timeless.lean"),
    "broken/Motion.lean": ("broken/Frame.lean", "broken/Sign.lean"),
    "broken/Wave.lean": ("broken/Motion.lean",),
    "broken/Kept.lean": ("broken/Wave.lean",),
    "broken/Seen.lean": ("broken/Kept.lean",),
    "broken/Frozen.lean": ("broken/Curve.lean",),
    "broken/Source.lean": ("broken/Timeless.lean",),
    "broken/Gap.lean": ("spacetime/Model.lean",),
    "matter/Vary.lean": ("broken/Frozen.lean",),
    "matter/Energy.lean": ("broken/Source.lean",),
    "matter/One.lean": ("broken/Frame.lean",),
    "matter/Expand.lean": ("broken/Frame.lean", "broken/Sign.lean"),
    "matter/Cosmos.lean": ("matter/Expand.lean",),
    "matter/Filled.lean": ("matter/Cosmos.lean", "matter/Energy.lean", "broken/Frozen.lean"),
    "matter/Flow.lean": ("matter/One.lean", "broken/Sign.lean"),
    "matter/Swing.lean": ("matter/Cosmos.lean", "matter/Flow.lean"),
    "matter/Tied.lean": ("matter/Swing.lean",),
    "divisions/Schmidt.lean": ("divisions/Gram.lean",),
    "divisions/Orbits.lean": ("divisions/Schmidt.lean", "divisions/Family.lean"),
    "divisions/Kernel.lean": ("divisions/Orbits.lean",),
    "divisions/Splits.lean": ("divisions/Gram.lean",),
    "divisions/Divisions.lean": ("divisions/Splits.lean", "divisions/Kernel.lean"),
    "divisions/Unique.lean": ("divisions/Divisions.lean",),
    "divisions/Change.lean": ("divisions/Unique.lean",),
    "divisions/Example.lean": ("divisions/Change.lean",),
    "divisions/General.lean": ("divisions/Unique.lean",),
    "divisions/Near.lean": ("divisions/Unique.lean",),
    "divisions/Reading.lean": ("divisions/Example.lean",),
    "own/Pull.lean": ("matter/Flow.lean", "broken/Source.lean"),
    "own/Load.lean": ("own/Pull.lean",),
    "own/Both.lean": ("own/Load.lean", "matter/Swing.lean"),
    "own/Alone.lean": ("own/Both.lean", "matter/Filled.lean"),
    "many/Shared.lean": ("many/Settle.lean",),
    "many/Exact.lean": ("many/Shared.lean",),
    "many/Never.lean": ("many/Exact.lean",),
    "many/Clock.lean": ("many/Exact.lean",),
    "many/Modes.lean": ("many/Clock.lean", "many/Never.lean"),
    "many/Edge.lean": ("many/Clock.lean", "many/Never.lean"),
    "many/Whole.lean": ("many/Modes.lean", "many/Fade.lean", "many/Edge.lean"),
    "waves/Thin.lean": ("many/Never.lean",),
    "waves/Mixed.lean": ("waves/Thin.lean",),
    "waves/Stretch.lean": ("many/Exact.lean",),
    "waves/Stays.lean": ("many/Settle.lean",),
    "waves/Paths.lean": ("waves/Packet.lean",),
    "waves/Fixed.lean": ("waves/Paths.lean", "many/Shared.lean"),
    "waves/Runs.lean": ("waves/Paths.lean", "waves/Stays.lean", "many/Exact.lean"),
    "waves/Holds.lean": ("waves/Runs.lean",),
    "waves/Trial.lean": ("waves/Runs.lean", "waves/Fixed.lean", "many/Clock.lean"),
    "waves/Equation.lean": ("waves/Runs.lean",),
    "waves/Shapes.lean": ("waves/Packet.lean",),
    "waves/Lasts.lean": ("waves/Trial.lean", "waves/Equation.lean", "waves/Holds.lean"),
    "waves/Ours.lean": ("waves/Lasts.lean", "many/Whole.lean", "waves/Shapes.lean"),
    "waves/Ticks.lean": ("many/Clock.lean", "waves/Mixed.lean"),
    "waves/Smooth.lean": ("waves/Runs.lean", "waves/Fixed.lean"),
    "waves/Work.lean": ("waves/Holds.lean",),
    "waves/Level.lean": ("waves/Smooth.lean", "waves/Equation.lean"),
    "waves/Stands.lean": ("waves/Level.lean", "waves/Work.lean"),
    "waves/Slopes.lean": ("waves/Stands.lean",),
    "waves/Close.lean": ("waves/Every.lean",),
    "waves/Clocked.lean": ("waves/Close.lean",),
    "waves/Actual.lean": ("waves/Clocked.lean",),
    "waves/Universe.lean": ("waves/Actual.lean", "waves/Ours.lean"),
    "waves/Kinds.lean": ("waves/Universe.lean",),
    "waves/Undress.lean": ("waves/Slopes.lean", "waves/Trial.lean"),
    "waves/Every.lean": ("waves/Undress.lean", "waves/Lasts.lean"),
    "waves/Cutoff.lean": ("waves/Packet.lean",),
    "waves/Weigh.lean": ("waves/Undress.lean",),
    "waves/Spread.lean": ("waves/Weigh.lean",),
    "waves/Second.lean": ("waves/Spread.lean",),
    "waves/Rises.lean": ("waves/Second.lean", "waves/Actual.lean"),
    "waves/Slowly.lean": ("waves/Rises.lean",),
    "waves/Tight.lean": ("waves/Slowly.lean", "waves/Cutoff.lean"),
    "waves/Local.lean": ("waves/Tight.lean", "waves/Every.lean"),
    "waves/Inside.lean": ("waves/Local.lean",),
    "waves/Settled.lean": ("waves/Inside.lean",),
    "waves/Fairly.lean": ("waves/Spread.lean", "waves/Universe.lean", "waves/Kinds.lean"),
    "waves/Outcome.lean": ("waves/Settled.lean",),
    "waves/Six.lean": ("waves/Outcome.lean", "waves/Fairly.lean"),
    "waves/Limits.lean": ("waves/Six.lean",),
    "endless/Crowd.lean": ("endless/Quiet.lean",),
    "endless/Joint.lean": ("waves/Stays.lean",),
    "endless/Entry.lean": ("many/Exact.lean", "endless/Crowd.lean"),
    "endless/Ahead.lean": ("waves/Runs.lean", "endless/Entry.lean"),
    "endless/Matter.lean": ("endless/Ahead.lean",),
    "endless/Toll.lean": ("endless/Matter.lean",),
    "endless/Arrivals.lean": ("endless/Regardless.lean", "many/Exact.lean"),
    "endless/Endless.lean": ("endless/Joint.lean", "endless/Toll.lean"),
    "endless/Sea.lean": ("endless/Endless.lean",),
    "endless/Spent.lean": ("endless/Sea.lean", "endless/Regardless.lean"),
    "endless/Exactly.lean": ("endless/Spent.lean",),
    "endless/Dwindle.lean": ("endless/Exactly.lean",),
    "endless/Explicit.lean": ("endless/Exactly.lean",),
    "forever/Comoving.lean": ("forever/Bracket.lean",),
    "forever/Carries.lean": ("forever/Comoving.lean",),
    "forever/Pairs.lean": ("forever/Bracket.lean",),
    "forever/Throng.lean": ("forever/Pairs.lean",),
    "forever/Rooted.lean": ("forever/Bracket.lean",),
    "forever/Radix.lean": ("forever/Bracket.lean",),
    "forever/Onward.lean": ("forever/Throng.lean", "forever/Carries.lean", "forever/Rooted.lean", "forever/Radix.lean"),
    "forever/Holding.lean": ("forever/Onward.lean",),
    "forever/Sums.lean": ("forever/Holding.lean",),
    "forever/Settles.lean": ("forever/Sums.lean",),
    "forever/Shares.lean": ("forever/Settles.lean",),
    "forever/Covers.lean": ("forever/Shares.lean", "many/Shared.lean"),
    "forever/Possible.lean": ("forever/Covers.lean",),
    "late/Logarithm.lean": ("late/Reach.lean",),
    "late/Calm.lean": ("late/Logarithm.lean",),
    "late/Between.lean": ("late/Calm.lean",),
    "capped/Excited.lean": ("forever/Throng.lean",),
    "capped/Guests.lean": ("capped/Excited.lean", "forever/Carries.lean", "forever/Rooted.lean", "forever/Radix.lean"),
    "capped/Abides.lean": ("capped/Guests.lean",),
    "capped/Closes.lean": ("capped/Abides.lean",),
    "capped/Lasting.lean": ("capped/Closes.lean",),
    "capped/Wavelength.lean": ("capped/Lasting.lean",),
    "capped/Sorts.lean": ("capped/Wavelength.lean", "forever/Possible.lean"),
    "late/Ties.lean": ("late/Ladder.lean",),
    "unlimited/Budget.lean": ("unlimited/Fields.lean", "capped/Wavelength.lean"),
    "unlimited/Hush.lean": ("unlimited/Budget.lean",),
    "unlimited/Realm.lean": ("unlimited/Hush.lean",),
    "unlimited/Follow.lean": ("unlimited/Realm.lean",),
    "unlimited/Driven.lean": ("unlimited/Follow.lean",),
    "unlimited/Single.lean": ("unlimited/Driven.lean",),
    "unlimited/Heavier.lean": ("unlimited/Single.lean",),
    "unlimited/Circle.lean": ("unlimited/Heavier.lean",),
    "unlimited/Bounded.lean": ("unlimited/Circle.lean",),
    "unlimited/Unlimited.lean": ("unlimited/Bounded.lean",),
    "unlimited/Limitless.lean": ("unlimited/Unlimited.lean",),
    "unlimited/Quanta.lean": ("unlimited/Hush.lean",),
    "unlimited/Canonical.lean": ("unlimited/Hush.lean",),
    "unlimited/Amplitude.lean": ("unlimited/Budget.lean",),
    "unlimited/Oscillator.lean": ("unlimited/Quanta.lean", "unlimited/Canonical.lean"),
    "unlimited/Gravitons.lean": ("unlimited/Limitless.lean", "unlimited/Oscillator.lean", "unlimited/Amplitude.lean"),
    "unlimited/Relic.lean": ("unlimited/Gravitons.lean",),
    "unlimited/Readout.lean": ("unlimited/Relic.lean",),
    "direct/Beside.lean": ("direct/Sinks.lean",),
    "direct/Upheld.lean": ("direct/Beside.lean",),
    "direct/Paired.lean": ("direct/Upheld.lean", "direct/Linear.lean"),
    "direct/Positive.lean": ("direct/Paired.lean",),
    "direct/Einstein.lean": ("direct/York.lean", "direct/Positive.lean"),
    "direct/Alike.lean": ("direct/Einstein.lean",),
    "direct/Threshold.lean": ("direct/Paired.lean",),
    "direct/Dimensions.lean": ("direct/Threshold.lean",),
    "direct/Steep.lean": ("unlimited/Fields.lean",),
    "direct/Falling.lean": ("direct/Sinks.lean",),
    "direct/Abating.lean": ("direct/Steep.lean", "direct/Falling.lean"),
    "direct/Together.lean": ("direct/Abating.lean",),
    "questions/Linked.lean": ("questions/Overlap.lean",),
    "questions/Price.lean": ("questions/Overlap.lean",),
    "questions/Solutions.lean": ("questions/Overlap.lean",),
    "direct/Root.lean": ("direct/Sinks.lean", "unlimited/Budget.lean"),
    "questions/Division.lean": ("questions/Overlap.lean",),
    "questions/Moved.lean": ("questions/Division.lean",),
    "questions/Built.lean": ("questions/Division.lean",),
    "questions/Needed.lean": ("questions/Overlap.lean",),
    "questions/Arises.lean": ("questions/Built.lean", "questions/Moved.lean", "questions/Ruler.lean"),
    "questions/Allowed.lean": ("questions/Arises.lean",),
    "questions/Again.lean": ("questions/Arises.lean",),
    "questions/InStep.lean": ("questions/Arises.lean",),
    "questions/Disturbed.lean": ("questions/Price.lean",),
    "questions/Factor.lean": ("questions/Moved.lean",),
    "questions/Blurred.lean": ("questions/Linked.lean",),
    "questions/Carrier.lean": ("questions/Blurred.lean",),
    "questions/Volume.lean": ("questions/Carrier.lean", "direct/Together.lean"),
    "questions/Direction.lean": ("questions/Ruler.lean",),
    "questions/Woven.lean": ("questions/Factor.lean",),
    "questions/Steady.lean": ("questions/Woven.lean",),
    "questions/Another.lean": ("questions/Built.lean",),
    "questions/Lawful.lean": ("questions/Carried.lean",),
    "questions/Averaged.lean": ("questions/Lawful.lean",),
    "questions/Stepwise.lean": ("questions/Carried.lean",),
    "questions/Always.lean": ("questions/Averaged.lean",),
    "questions/Unsure.lean": ("questions/Carried.lean",),
    "questions/Bound.lean": ("questions/Lawful.lean",),
    "questions/Unchanged.lean": ("questions/Always.lean", "questions/Stepwise.lean"),
    "questions/Floor.lean": ("questions/Bound.lean",),
    "questions/Solely.lean": ("questions/Pace.lean", "questions/Floor.lean"),
    "questions/Weakly.lean": ("questions/Averaged.lean",),
    "questions/Passes.lean": ("questions/Almost.lean",),
    "questions/Routes.lean": ("questions/Always.lean",),
    "questions/Agrees.lean": ("questions/Routes.lean",),
    "questions/Represent.lean": ("questions/Always.lean",),
    "questions/Slices.lean": ("questions/Always.lean", "questions/Solve.lean"),
    "questions/Aloof.lean": ("questions/Represent.lean", "questions/Stepwise.lean"),
    "questions/Typical.lean": ("questions/Always.lean", "questions/Boundless.lean"),
    "questions/Occurs.lean": ("questions/Typical.lean",),
    "questions/Measured.lean": ("questions/Typical.lean",),
    "questions/Slight.lean": ("questions/Routes.lean",),
    "questions/Kasner.lean": ("questions/Typical.lean",),
    "questions/Untold.lean": ("questions/Typical.lean", "questions/Pace.lean"),
    "questions/Departs.lean": ("questions/Kasner.lean", "questions/Untold.lean"),
    "questions/Vast.lean": ("questions/Departs.lean",),
    "questions/Wide.lean": ("questions/Vast.lean",),
    "questions/Plenty.lean": ("questions/Wide.lean",),
    "questions/Common.lean": ("questions/Untold.lean",),
    "questions/Gradual.lean": ("questions/Carried.lean", "questions/Solve.lean"),
    "questions/Swells.lean": ("questions/Departs.lean",),
}
IMPORTED = {rel for needs in IMPORTS.values() for rel in needs}
WORKERS = 4
TESTS = ("gauge/check.py", "rigidity/check.py", "code/check.py", "spectrum/check.py",
         "jt/check.py", "parts/check.py", "cut/check.py", "field/check.py", "apart/check.py",
         "order/check.py", "line/check.py", "sharp/check.py", "rebuild/check.py",
         "relativity/check.py", "spacetime/check.py", "broken/check.py", "matter/check.py",
         "divisions/check.py", "own/check.py", "many/check.py", "waves/check.py")
FLOATS = ("field/numerics.py", "apart/numerics.py", "sharp/numerics.py", "rebuild/numerics.py",
          "own/numerics.py", "many/numerics.py", "waves/numerics.py", "waves/closed.py", "endless/numerics.py",
          "forever/numerics.py", "late/check.py", "late/orders.py", "late/ties.py", "capped/numerics.py", "unlimited/numerics.py",
          "direct/numerics.py", "questions/check.py", "questions/interacting.py", "questions/numerics.py", "questions/routes.py")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PACKAGES = "papers/cycle-obstruction/formal/.lake/packages"
LEAN = which(os.environ.get("LEAN", "lean"))


def execute(argv, workdir, env):
    p = subprocess.run(argv, env=env, cwd=workdir, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(f"{argv[-1]} exited {p.returncode}")
    return p.stdout


def library():
    """Compiled Mathlib: LEAN_PACKAGES, this checkout, or the checkout this worktree belongs to."""
    roots = []
    if os.environ.get("LEAN_PACKAGES"):
        roots.append(Path(os.environ["LEAN_PACKAGES"]))
    roots.append(HERE.parents[1] / PACKAGES)
    git = subprocess.run(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
                         cwd=HERE, text=True, capture_output=True)
    if git.returncode == 0 and git.stdout.strip():
        roots.append(Path(git.stdout.strip()).parent / PACKAGES)
    for root in roots:
        paths = sorted(root.glob("*/.lake/build/lib/lean"))
        if paths:
            return paths
    raise SystemExit("No compiled Mathlib found. Build papers/cycle-obstruction/formal, "
                     "or set LEAN_PACKAGES to its .lake/packages folder.")


def audit(rel, out, expected):
    seen = []
    for name, used in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out):
        keys = {a.strip() for a in used.split(",") if a.strip()}
        if not keys <= AXIOMS:
            raise SystemExit(f"{name} has unexpected axioms {keys - AXIOMS}")
        seen.append(name)
    seen += re.findall(r"'([^']+)' does not depend on any axioms", out)
    if len(seen) != expected or len(set(seen)) != len(seen):
        raise SystemExit(f"{rel}: expected {expected} distinct axiom reports, received {len(seen)}")
    if "sorryAx" in out or "error:" in out or "warning:" in out:
        raise SystemExit(f"{rel}: unexpected error, warning or admission")
    return len(seen)


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10+ without optimization")
    if not LEAN:
        raise SystemExit("Add Lean 4.24.0 to PATH, or set LEAN to its executable.")
    env = dict(os.environ, LEAN=LEAN, LEAN_PATH=os.pathsep.join(map(str, library())),
               PYTHONDONTWRITEBYTECODE="1")
    version = execute([LEAN, "--version"], HERE, env).strip()
    if "version 4.24.0," not in version:
        raise SystemExit("Use pinned Lean 4.24.0")
    print(version)
    print("Lean --trust=0 -DwarningAsError=true", flush=True)
    found = {str(p.relative_to(HERE)) for p in HERE.glob("*/*.lean")}
    if found != set(EXPECTED):
        raise SystemExit(f"Lean files differ from the manifest: {sorted(found ^ set(EXPECTED))}")
    files, earlier = {Path(rel).stem: rel for rel in EXPECTED}, set()
    for rel, expected in EXPECTED.items():
        text = (HERE / rel).read_text()
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", text):
            raise SystemExit(f"Review forbidden declaration or token in {rel}")
        if text.count("#print axioms ") != expected:
            raise SystemExit(f"{rel}: manifest expects {expected} axiom reports")
        needs = {files[m] for m in re.findall(r"^import (\w+)$", text, re.M) if m in files}
        if needs != set(IMPORTS.get(rel, ())) or not needs <= earlier:
            raise SystemExit(f"{rel}: the manifest must list its imports, and those files before it: {sorted(needs)}")
        earlier.add(rel)
    reports = 0
    # A thread for every job, of which WORKERS run at a time. Waiting for an import takes no slot.
    slots = Semaphore(WORKERS)
    jobs = len(EXPECTED) + len(TESTS + FLOATS)
    with tempfile.TemporaryDirectory() as built, ThreadPoolExecutor(jobs) as pool:
        env["LEAN_PATH"] += os.pathsep + built

        def build(rel):
            for need in IMPORTS.get(rel, ()):
                compiled[need].result()
            source = HERE / rel
            keep = ["-o", str(Path(built) / f"{source.stem}.olean")] if rel in IMPORTED else []
            with slots:
                return execute([LEAN, "--trust=0", "-DwarningAsError=true", *keep, source.name],
                               source.parent, env)

        def script(rel):
            with slots:
                return execute([sys.executable, "-B", Path(rel).name], HERE / Path(rel).parent, env)

        # Files with imports go first. The manifest lists every file after the ones it imports.
        compiled = {}
        for rel in sorted(EXPECTED, key=lambda rel: rel not in IMPORTED and rel not in IMPORTS):
            compiled[rel] = pool.submit(build, rel)
        scripts = {rel: pool.submit(script, rel) for rel in TESTS + FLOATS}
        for rel, expected in EXPECTED.items():
            out = compiled[rel].result()
            print(f"\n[{rel}]\n{out.strip()}", flush=True)
            reports += audit(rel, out, expected)
        for rel, job in scripts.items():
            print(f"\n[{rel}]\n{job.result().strip()}", flush=True)
    print(f"\nPASS: {len(EXPECTED)} Lean files, {reports} standard-only axiom reports, "
          f"{len(TESTS)} exact calculation scripts, {len(FLOATS)} floating-point scripts.")


if __name__ == "__main__":
    main()
