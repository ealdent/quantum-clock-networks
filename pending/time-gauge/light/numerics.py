"""Numbers for the page "Where do the clocks come from?". The patterns are counted exactly with whole numbers. Needs only the standard library."""
import math

print("1. Light between two mirrors: how many of the patterns with one energy have fewer than J quanta in one of the lowest waves (Overtones.few, light)")
print("   There are two polarisations, and the frequencies are 1, 2, ..., M times the lowest one. The energy is given in quanta of the lowest wave.")
print("    M   energy      J    share, counted   bound proven   J hf / kT")


def count(top, energy):
    """The number of patterns for every energy up to `energy`: two waves for each of the frequencies 1 to `top`."""
    ways = [1] + [0] * energy
    for f in range(1, top + 1):
        for _ in range(2):
            for e in range(f, energy + 1):
                ways[e] += ways[e - f]
    return ways


for top in (5, 20, 100):
    energy = 20000
    ways = count(top, energy)
    for J in (10, 100, 1000):
        share = 1 - ways[energy - J] / ways[energy]
        C = top * (2 * top - 1)
        bound = J * C / (energy - J + C)
        assert 0 <= share <= bound
        # The temperature of the field: the energy hf over kT is the growth of the entropy for one more quantum.
        cold = math.log(ways[energy]) - math.log(ways[energy - 1])
        print(f"  {top:3d}   {energy}   {J:4d}   {share:.4f}           {min(bound, 1):.4f}         {J * cold:.4f}")
        assert abs(share - (1 - math.exp(-J * cold))) < 0.02 * max(share, 0.01)

print("2. At most energies few patterns are lost (Frequent.most): the losses of all steps together and the entropy at the end")
for top in (20, 100):
    ways = count(top, 20000)
    losses = sum(1 - ways[e] / ways[e + 1] for e in range(20000))
    entropy = math.log(ways[20000])
    assert losses <= entropy
    print(f"   M = {top:3d}: losses {losses:.1f}, entropy {entropy:.1f}, steps 20000")
