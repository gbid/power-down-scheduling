"""Check the one-flexible-job formula for unit wake cost against slot subset enumeration."""

from itertools import product


def wakes(load):
    return sum(max(0, x - y) for x, y in zip(load, (0,) + load))


def minimum_extra_wakes(load, machines, release, deadline, work):
    valleys = []
    peaks = []
    nonpeak = 0
    start = release
    while start < deadline:
        height = load[start]
        end = start + 1
        while end < deadline and load[end] == height:
            end += 1
        if height < machines:
            left = load[start - 1] if start else 0
            right = load[end] if end < len(load) else 0
            length = end - start
            if left <= height and right <= height:
                peaks.append(length)
            else:
                nonpeak += length
                if left > height and right > height:
                    valleys.append(length)
        start = end

    remaining = work
    saved = 0
    for length in sorted(valleys):
        if length > remaining:
            break
        remaining -= length
        saved += 1

    excess = max(0, work - nonpeak)
    paid = 0
    for length in sorted(peaks, reverse=True):
        if excess == 0:
            break
        excess = max(0, excess - length)
        paid += 1
    return None if excess else paid - saved


def run():
    checked = 0
    for machines, horizon in ((1, 5), (2, 5), (3, 4)):
        for load in product(range(machines + 1), repeat=horizon):
            initial_wakes = wakes(load)
            for release in range(horizon):
                for deadline in range(release + 1, horizon + 1):
                    eligible = [t for t in range(release, deadline) if load[t] < machines]
                    optimum = [None] * (deadline - release + 1)
                    for choices in product(range(2), repeat=len(eligible)):
                        final = list(load)
                        for t, choice in zip(eligible, choices):
                            final[t] += choice
                        extra = wakes(tuple(final)) - initial_wakes
                        work = sum(choices)
                        if optimum[work] is None or extra < optimum[work]:
                            optimum[work] = extra
                    for work, expected in enumerate(optimum):
                        actual = minimum_extra_wakes(load, machines, release, deadline, work)
                        assert actual == expected, (load, release, deadline, work, actual, expected)
                        checked += 1
    print(f"One flexible job: {checked:,} formula/slot-enumeration comparisons passed.")


if __name__ == "__main__":
    run()
