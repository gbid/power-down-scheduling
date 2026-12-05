# Scheduling with processor wake-up costs

How much energy does it cost to meet every deadline when idle processors can be switched off? Irani, Shukla and Gupta studied this problem on one processor. This repository gives two results for its parallel-processor extension. Online, energy minimization is equivalent to minimizing the number of processors, up to constant factors in the competitive ratio. Offline, computing the exact minimum energy is NP-hard even with two processors. [Original single-processor paper](https://mesl.ucsd.edu/pubs/irani_soda03.pdf) · [Greedy Minimum-Energy Scheduling (PLTR)](https://doi.org/10.1007/s00224-025-10226-x)

A job has a release time, deadline, and integer processing requirement. It can pause or migrate between identical processors, but it can use only one processor in a slot. Processors start off. A powered processor costs one unit per slot and waking it costs an additional $q$. Online, the scheduler learns jobs at release and decides only the current slot. Its energy is compared with an optimal schedule that knows all arrivals.

**Combined manuscript.** *Minimum-Energy Scheduling with Wake-Up Costs* presents the online equivalence, the slotted competitive algorithm, and the offline complexity proofs. [Read the paper (PDF)](manuscript/scheduling.pdf) · [Typst source and bibliography](manuscript/)

## Online equivalence and algorithm

Let $M$ be the minimum processor count a clairvoyant schedule needs to meet all deadlines. A machine scheduler with competitive ratio $\rho(M)$ yields an energy scheduler with ratio at most $9\rho(M)+4$. The construction groups short jobs into time blocks about as long as the wake-up cost. Jobs whose windows contain a whole block can share a wake-up. Jobs with narrower windows use the machine scheduler locally. In the reverse direction, setting the wake-up price large compared with the horizon makes the number of processors woken dominate the energy bill. When the horizon is unknown, splitting a crossing job once gives a constructive machine ratio of $3(1+\varepsilon)C$ from an energy ratio $C$.

Applying the machine-minimization bound of Im, Moseley, Pruhs and Stein gives a deterministic energy ratio of $O(1+\log\log(2+M))$, uniformly over job counts and wake-up prices. Whether a constant suffices for unrestricted arrivals remains open. [Proof (PDF)](papers/online.pdf) · [Machine-minimization paper](https://arxiv.org/abs/1708.09046)

## Offline complexity

With binary-encoded times, deciding whether a schedule meets an energy budget is NP-complete. The reduction uses two processors, unit wake-up cost, and just two jobs with any scheduling flexibility. Both share the same release time and deadline. A tight energy budget forces exactly $k$ time blocks to stay fully busy. The two jobs’ workloads then force the selected item weights to sum exactly to a Subset Sum target. Every constructed instance can meet its deadlines. At the same wake-up cost, the case with just one flexible job admits an exact polynomial-time algorithm. [Proof and worked example (PDF)](papers/offline.pdf)

## Verification

Lean verifies the online reductions and competitive guarantee. For the offline result it verifies the energy accounting and workload inequalities at the heart of the reduction. The PDF gives the complete complexity proof, including NP membership. [Online theorems](PLTR/OnlineEquivalence.lean) · [Energy bound](PLTR/OnlineGeneralEnergy.lean) · [Offline soundness](PLTR/OfflineSubsetSum.lean)

Elan uses the pinned Lean version for these commands.

```sh
lake exe cache get
lake build PLTR
lake env lean Audit.lean
python3 checks/check_offline_subset_sum.py
python3 checks/check_one_flexible.py
```

The [online](papers/online.typ) and [offline](papers/offline.typ) notes include their Typst sources. The proofs and computational checks were developed with generative AI assistance.
