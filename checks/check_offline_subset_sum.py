"""Exact slotwise verification of the two-flexible-job Subset Sum reduction."""

from itertools import combinations, combinations_with_replacement


def instance(items, k, target):
    n = len(items)
    assert all(a > 0 for a in items) and 1 <= k <= n and 0 <= target <= k * max(items)
    constant = (k + 1) * (max(items) + 1)
    rigid_load = [2]
    for a in items:
        rigid_load += [0] * ((constant - a))
        rigid_load += [1] * (2 * a)
        rigid_load += [2]
    y = k * constant - target
    x = sum(constant - a for a in items) + 2 * target
    volume = sum(rigid_load) + x + y
    return rigid_load, x, y, volume + 2 + n - k


def within_budget(rigid_load, demand_x, demand_y, budget, machine_limit):
    """Enumerate both global jobs' service and all power counts in each slot.

    The value at each state is the least energy in excess of service volume.
    Rank packing permits representing power by its count; increasing the
    count wakes precisely the positive increment, and decreases cost nothing.
    """
    volume = sum(rigid_load) + demand_x + demand_y
    extra_budget = budget - volume
    states = {(demand_x, demand_y, 0): 0}
    available = [min(2, machine_limit - load) for load in rigid_load]
    suffix_usable = sum(room > 0 for room in available)
    suffix_capacity = sum(available)
    for rigid, room in zip(rigid_load, available):
        suffix_usable -= room > 0
        suffix_capacity -= room
        next_states = {}
        for (x, y, previous), cost in states.items():
            for run_x, run_y in ((0, 0), (1, 0), (0, 1), (1, 1)):
                busy = rigid + run_x + run_y
                left_x, left_y = x - run_x, y - run_y
                if (busy > machine_limit or not 0 <= left_x <= suffix_usable
                        or not 0 <= left_y <= suffix_usable
                        or left_x + left_y > suffix_capacity):
                    continue
                for powered in range(busy, machine_limit + 1):
                    extra = cost + powered - busy + max(0, powered - previous)
                    key = left_x, left_y, powered
                    if extra <= extra_budget and extra < next_states.get(key, extra_budget + 1):
                        next_states[key] = extra
        states = next_states
        if not states:
            return False
    return any(x == y == 0 for x, y, _ in states)


def main():
    cases = yes = 0
    for n, largest in ((1, 4), (2, 4), (3, 4), (4, 3), (5, 2)):
        for items in combinations_with_replacement(range(1, largest + 1), n):
            for k in range(1, n + 1):
                attainable = {sum(chosen) for chosen in combinations(items, k)}
                for target in range(k * max(items) + 1):
                    load, x, y, threshold = instance(items, k, target)
                    # Four processors suffice to model no limit, since no
                    # slot can execute more than four distinct jobs.
                    limits = (2, 4) if n <= 3 else (2,)
                    for limit in limits:
                        found = within_budget(load, x, y, threshold, limit)
                        assert found == (target in attainable), (items, k, target, limit)
                        if found:
                            assert not within_budget(load, x, y, threshold - 1, limit)
                        cases += 1
                        yes += found
    print(f"Verified {cases} instances by slotwise enumeration ({yes} yes, {cases - yes} no).")


if __name__ == "__main__":
    main()
