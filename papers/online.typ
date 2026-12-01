#set document(title: "Online deadline scheduling with wake-up costs")
#set page(paper: "a4", margin: (x: 24mm, y: 21mm), numbering: "1")
#set text(size: 10.7pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.60em)
#set heading(numbering: "1.")
#show link: set text(fill: rgb("#225582"))
#align(center)[
  #text(size: 18pt, weight: "bold")[Online deadline scheduling with wake-up costs]\
  #v(3pt)
  #text(size: 12pt)[Equivalence to machine minimization and a competitive algorithm]\
  #v(3pt)
  Research note · 29 November 2026
]

= Results and model

A job reveals its integer release time $r$, exclusive deadline $d$, and integer processing time $p$ at release. Assume $0 < p ≤ d-r$. Identical unit-speed processors start off. A job runs on at most one processor per integer slot. Migration and preemption at slot boundaries are free. One powered processor costs one per slot and $q ≥ 0$ per wake-up. The algorithm has arbitrarily many processors, sees all arrivals before acting in a slot, and commits only that slot. OPT knows the full input and pays the same prices. There is no additive term in the competitive guarantee.

Write $m^*$ for the smallest feasible offline processor count. In machine minimization only the peak number of busy processors matters. Let $rho(m) ≥ 1$ be nondecreasing. A machine scheduler with ratio $rho$ uses at most $rho(m) m$ processors on any instance feasible on $m$.

- *Energy from machine minimization.* Such a slotted online scheduler gives an online energy ratio at most $9rho(m^*)+4$. It suffices that the machine scheduler accepts a known upper bound on the time horizon. The energy scheduler needs no horizon information.
- *Converse.* An energy ratio $C$ gives a machine ratio $(1+epsilon)C$ for each $epsilon>0$ with a known horizon. For an unknown horizon a compactness argument gives a deterministic strategy with ratio exactly $C$.
- *Arbitrary deadlines and processing times.* A deterministic slotted algorithm has energy ratio $O(1+log log(2+min(m^*,q,p_(max))))$, where $p_(max)$ is the largest job size. Section 4 supplies the integer-slot detail required to use the machine-scheduling results of Im, Moseley, Pruhs and Stein.

Whether the two problems admit a constant competitive ratio for unrestricted inputs remains open. The Lean proofs cover both reductions and the general slotted energy guarantee.

= Turning a processor bound into an energy bound

Fix any feasible offline powered schedule. Write $R$ for total powered time, $U$ for the number of maximal powered runs summed over processors, and $P$ for total processing. Its energy is $E=R+q U$, with $P≤R$. Each run is an interval of $L$ consecutive slots costing $L+q$. For $0≤q<1$, running each job immediately and contiguously on its own processor costs at most $(1+q)P$. Henceforth let $q≥1$, $B=floor(q)$, and divide the timeline into aligned blocks $[i B,(i+1)B)$. Thus $1≤q/B<2$. Use separate processors for the following classes.

*Long jobs* have $p>B$. Execute each immediately on its own processor and turn it off at completion. Integrality gives $p>q$, so their cost is at most $2P_"long"$.

*Short jobs without a full block in their window.* Group these by release block $i$. Every job in that group lies entirely in $[i B,(i+2)B)$, since otherwise its window would contain block $i+1$. Give the group a fresh copy of the machine scheduler with local horizon $2B$. Assign its busy jobs in each slot to the lowest-indexed physical processors. Wake each processor when first used and keep it on through the group horizon. For group optimum $m_i$, this costs at most $(q+2B)rho(m^*)m_i$, because $m_i≤m^*$ by restriction. Relabelling at slot boundaries is permitted.

To bound $sum_i m_i$, restrict the offline comparison schedule to each group. Its peak is at most the number of offline powered runs meeting the group's two-block interval. A run touching blocks $a$ through $b$ can meet only groups $a-1$ through $b$. A length-$L$ run touches at most $L/B+2$ blocks, so it is counted at most $L/B+3$ times. Summing, the total cost of these groups is at most
$ rho(m^*) (q+2B)(R/B+3U) ≤ rho(m^*) (4R+9q U). $

*Short jobs containing a full block.* Each job has a nonempty interval of eligible block indices, namely the blocks contained entirely in its window. At the start of block $i$, after seeing that slot's releases, start a batch if a pending job has $i$ as its last eligible block. Include *every* pending job eligible for block $i$. Every job is present by the start of its first eligible block, and thus is served by its last. The wake-up decision uses only information already available.

For batch volume $W$, pack onto $ceil(W/B)$ processors by laying jobs end-to-end in rows of length $B$. A job crossing a row boundary occupies a suffix of one row and a prefix of the next. Their time coordinates are disjoint because $p≤B$. Each nonempty processor row is busy on one contiguous interval. Power it only during that interval. The cost over all batches is at most $(1+q/B)P_"batch"+q N$, where $N$ is the number of batches.

Choose one triggering job per batch. Their eligible *block-index* intervals are pairwise disjoint. Each earlier witness ends at its batch index. A later witness eligible at that index would already have been released and served. At any slot where an offline schedule executes a witness, its block index is either eligible or adjacent to an eligible index. This holds because only the two end blocks of a contiguous job window can be partial. Assign each witness to one powered run executing it. For a run touching blocks $a$ through $b$, assign the witness an eligible index in $[a-1,b+1]$. Disjointness makes these indices distinct. Hence one run receives at most $L/B+4$ witnesses. In particular $q N ≤ (q/B)R+4q U≤2R+4q U$.

Summing the three classes, using $2P_"long"+3P_"batch"≤3R$, gives
$ E_"online" ≤ (4rho(m^*)+5)R+(9rho(m^*)+4)q U ≤ (9rho(m^*)+4)E. $
This reduction also applies on classes closed under taking subsets of jobs, since every call to the machine scheduler takes place on such a subset with a common time shift. For instance, deadlines are called agreeable if later releases never have earlier deadlines. The slotted 72-competitive theorem of Chen, Megow and Schewior (Theorem 5) then gives an energy ratio at most 652 on agreeable instances with arbitrary job sizes. The instance with no jobs costs zero. No assumption on the number of batches, the time span between releases, or the number of jobs that fit on one processor enters the bound.

= Why the converse holds

First consider a machine instance with known horizon bound $H≥1$, measured in slots from time zero. Supply the energy scheduler with $q=H/epsilon$. An offline schedule using $m^*$ machines can keep all those machines on from time zero through completion for at most $m^*(q+H)$. Waking $k$ machines costs at least $k q$. A $C$-competitive energy algorithm therefore runs on at most $(1+epsilon)C m^*$ machines. Even if it wakes many irrelevant machines, one can return just the jobs it runs in the current slot and repack them on the first available machine labels.

The converse with a known horizon is an explicit algorithmic reduction. For completeness, it also yields an existence statement without a known horizon. For each positive integer $h$, take the strategy with horizon $h$ and $q=h^2$. Encode the jobs of each arrival batch canonically. There are countably many finite input prefixes, and the possible actions on each prefix are finite subsets of the jobs seen. Extend the strategies arbitrarily on prefixes outside their domain. Successively take infinite subsequences stabilizing the action on the first, second, and subsequent prefixes, and use the diagonal limiting actions. On any fixed finite input, all slot actions eventually agree with the limiting strategy. For all sufficiently large $h$ the input is in the valid domain. Its peak is at most $C(1+1/h)m^*$, and its deadlines are met. Integrality of the peak gives the bound $C m^*$ in the limit. This last existence argument supplies no effective way to compute the limiting strategy. In the forward direction each local machine subproblem already has a known horizon.

= An integral-slot general upper bound

Im, Moseley, Pruhs and Stein (IMPS) give a doubly logarithmic machine bound. Their EDF and preemptive shortest-original-job-first (SJF) policies can use integer decisions on integer input, with a fixed tie order. Their very-tight-job subroutine CMS splits laxity into equal budgets, which can be fractional. The following adjustment gives an integral-slot implementation. It uses the forced-work criterion that also appears in the PLTR flow analysis.

*Slack reduction lemma.* Let a collection of jobs be feasible on $m$ processors, and suppose each job uses at least half its window. Write $W_j$ for its set of slots and $ell_j=|W_j|-p_j$. Increase its processing requirement by replacing $ell_j$ with any integer $ell'_j$ between $ell_j/2$ and $ell_j$. The resulting instance fits on $12m$ processors.

For a slot set $Q$, the forced work of job $j$ is $max(0,|W_j inter Q|-ell_j)$. Slot feasibility on $m$ is equivalent to the sum of forced work being at most $m|Q|$ for every $Q$. In the source–job–slot–sink network the least cut with source-side slots $Q$ has capacity $m|Q|+sum_j min(p_j,|W_j without Q|)$. This proves the criterion and integral flow gives whole slots.

Enlarge $Q$ to $Q^+$, the union of all slot intervals in the finite horizon containing at least half marked slots from $Q$. Select such intervals greedily in descending length, discarding those intersecting a selected interval. The selected intervals are disjoint, of combined length at most $2|Q|$. Every discarded interval is covered by a threefold enlargement of a selected interval. Thus $|Q^+|≤6|Q|$.

Inside any interval $W$, take the union of just the qualifying intervals contained in $W$. It contains every mark of $W$. If the union omits any slot of $W$, each maximal component has an adjacent slot outside the union in $W$. A component with strictly more than half marked slots could add that slot and still qualify, a contradiction. Hence $|Q^+ inter W| ≥ min(2|Q inter W|, |W|)$. Put $a=|Q inter W_j|$. If $2a≤|W_j|$ and $a>ell'_j$, then $a-ell'_j≤2a-ell_j$ since $ell_j-ell'_j≤ell'_j<a$. If $2a>|W_j|$, all of $W_j$ lies in $Q^+$ and the inflated demand is at most $|W_j|≤2p_j$. In both cases the inflated forced work on $Q$ is at most twice the original forced work on $Q^+$. The cut criterion now gives $12m$.

*Machine scheduler with an upper estimate $m≥1$.* Set $M=12m$. Relative laxity means $ell_j/|W_j|$. Use EDF at relative laxity at least $1/8$ and SJF bands between $1/M$ and $1/8$, following IMPS Lemmas 1–2. Each band uses $O(m)$ processors. The number of bands is $O(1+log log(2+m))$. SJF uses original processing times as priorities. Fixed priorities until an arrival or completion ensure integer events.

For jobs of relative laxity at most $1/M$, take $K=128M$ in the checked proof. CMS will have $K-1$ permitted processors and one forbidden processor.

- If $ell_j=0$, execute immediately. Their simultaneous count is at most $m$.
- If $1≤ell_j<K$, execute each job contiguously from release. To bound the overlap at any slot $t$, note that each such window has length at least $M$. A window of length at least $4K$ containing $t$ intersects $[t-2K,t+2K+1)$ in at least $2K$ slots, of which at least $K$ processing units are forced. At most $5m$ such windows can contain $t$. The shorter windows containing $t$ lie in $[t-4K,t+4K+1)$, and each contributes at least $M/2$ units there. Their number is at most $2m(8K+1)/M=O(m)$. Relabel processors when necessary.
- If $ell_j≥K$, replace its slack by $K floor(ell_j/K)$, which retains at least half the slack. The inflated instance fits on $M$ processors by the lemma, and still has relative laxity at most $1/M$. Run CMS on the inflated jobs. The Lean proof extracts a critical pair from a hypothetical forbidden dispatch. Successive interval covers of its critical slots would force more work into their union than the $M$-processor comparator can supply. The resulting depth bound rules out failure at this concrete value of $K$. Every initial CMS subbudget is an integer, so arrivals, completions and budget exhaustion occur at integer times by induction. Continue simulating the virtual job through completion, omitting its real execution after its original demand has been supplied.

An upper estimate can be maintained online. After each arrival batch compute the minimum offline peak of the original jobs revealed so far using the flow criterion. Assign the new jobs to the phase indexed by the smallest power of two at least this peak. Older phases finish on separate machines. Each phase fits on its estimate by restriction, and the sum of used estimates is less than four times the final optimum. There is no reset of unfinished work.

Only nonempty SJF bands need machines. Any job with positive integer slack has relative laxity at least $1/(p_j+1)$, so the simultaneous band bound is also $O(1+log log(2+p_(max)))$. Their number is bounded by the smaller of the machine and size estimates. In the forward energy reduction each local instance has job sizes at most $B≤q$ and minimum machine count at most $m^*$. Applying the preceding bounds to those instances gives the claimed doubly logarithmic energy ratio. In particular families with a bounded offline processor requirement have a constant guarantee, without supplying that requirement to the scheduler.

For an explicit coefficient, put $k=min(m^*,floor(q),p_(max))$, let $b(k)=floor(log_2(floor(log_2(2+k))))$, and set $rho(k)=4(64+3600+41(b(k)+4))$. The verified energy bound is $(9rho(k)+4) "OPT"$. These constants come from separate processor pools and worst-case packing estimates. The proof does not require an efficient oracle for the processor count. A verified finite search enumerates schedules on the revealed prefix and returns its exact minimum peak.

= Related work

Chen, Kao, Lee, Rutter and Wagner connect machine minimization and dynamic power management for unit jobs in a continuous-time, nonmigratory model. The reduction here allows arbitrary integral processing times and migration. The machine bound uses the scheduling results of Im, Moseley, Pruhs and Stein. Sections 2–4 give the transfer and integer-slot arguments.

- #link("https://doi.org/10.1016/j.tcs.2015.06.014")[J.-J. Chen et al., _Online dynamic power management with hard real-time guarantees_ (2015).]
- #link("https://arxiv.org/abs/1407.7998")[L. Chen, N. Megow and K. Schewior, _New Results on Online Resource Minimization_ (2014).]
- #link("https://arxiv.org/abs/1708.09046")[S. Im, B. Moseley, K. Pruhs and C. Stein, _An O(log log m)-competitive Algorithm for Online Machine Minimization_ (2017).]
- #link("https://doi.org/10.1007/s00224-025-10226-x")[G. Bidlingmaier, _Greedy Minimum-Energy Scheduling_ (2025).]
