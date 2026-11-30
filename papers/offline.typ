#set document(title: "Two processors suffice for NP-completeness of minimum-energy scheduling")
#set page(paper: "a4", margin: (x: 23mm, y: 21mm), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#align(center)[#text(size: 17pt, weight: "bold")[Two processors suffice for NP-completeness\ of minimum-energy scheduling]]

*Theorem.* In slotted offline scheduling with identical processors, deciding whether all jobs can meet their deadlines with energy at most a given budget is NP-complete, with release times, deadlines and processing requirements encoded in binary. NP-hardness holds with two processors, wake-up cost one, and just two jobs with any flexibility. Those two jobs have the same release and deadline. Every other job has processing requirement equal to its window length. The distinct windows are laminar and all constructed instances admit a feasible schedule. This restricted two-flexible-job problem is weakly NP-complete.

A job can use at most one processor in a slot. Preemption and migration at slot boundaries are free. Processors start off. Each powered processor costs one unit per slot, and every transition from off to on costs one additional unit in our construction. Any variable wake price and energy budget in the decision problem are binary-encoded rationals. We use half-open windows; subtracting one from the exclusive deadline gives the paper’s last eligible integer slot. These are the conventions of #link("https://link.springer.com/article/10.1007/s00224-025-10226-x")[Bidlingmaier, _Greedy Minimum-Energy Scheduling_ (2025)], which identifies multiprocessor exact complexity as open.

= A reduction from exact-cardinality subset sum

Given positive integers $a_1,...,a_n$, a cardinality $k$, and a target $T$, decide whether exactly $k$ entries sum to $T$. This problem is NP-hard by a direct transformation of ordinary #link("https://link.springer.com/article/10.1007/s10878-022-00928-0")[Subset Sum]. From $N$ positive numbers $v_j$ and target $U$, use the $N$ entries $v_j+1$ and $N$ more entries equal to one. Set $k=N$ and $T=N+U$. A choice of $N$ entries has the prescribed sum precisely when its chosen original entries sum to $U$. Trivial targets can be decided before the reduction. Thus we can assume $1≤k≤n$, $0≤T≤sum_i a_i$, and $T≤k max_i a_i$ (a target above this last bound is immediately impossible).

Write $b=max_i a_i$, $C=(k+1)(b+1)$, and define
$ A_i=C-a_i, quad B_i=2a_i, quad L_i=A_i+B_i=C+a_i. $
There are $n$ blocks in chronological order. Block $i$ starts with $A_i$ slots containing no rigid work, then has $B_i$ slots occupied by one rigid job throughout. Insert a one-slot separator before the first block, between consecutive blocks, and after the last block. Each separator contains two rigid unit jobs, forcing both processors to work. Two flexible jobs $X,Y$ share the entire horizon as their window. Give them amounts
$ p_X=sum_i A_i+2T, quad p_Y=k C-T. $
Let $P$ be the sum of the processing requirements of all jobs, and use energy budget $E_0=P+2+n-k$. The instance has $3n+4$ jobs and takes polynomially many bits. The long rigid stretch in each block is specified by a single job.

Both flexible jobs have positive size and all deadlines can be met on every constructed instance. Indeed each of $p_X,p_Y$ is at most $sum_i L_i$, the available time for either job alone. Their sum is at most $sum_i(2A_i+B_i)=2n C$ by $T≤sum_i a_i$ and $k≤n$. These three inequalities are sufficient for two jobs sharing all the blocks. In a slot with residual capacity two either or both can run, and in a slot with residual capacity one either can run. The max-flow conditions for the subsets $\{X\},\{Y\},\{X,Y\}$ are exactly the stated inequalities.

*If a subset exists.* Let $S$ be the $k$ selected indices. Run $X$ in the first phase of every block and in the second phase of each selected block. Run $Y$ in the first phase of the selected blocks. Their volumes are $sum_i A_i+2T$ and $k C-T$. There are two busy processors throughout each selected block and one throughout each other block. Power exactly those processors, keeping the first processor on throughout. There are two initial wakes and one more at the right separator of every unselected block. The energy is exactly $E_0$.

#pagebreak()
= Recovering the subset from any schedule within budget

Let $b_i$ be the minimum number of *busy* processors at any slot of block $i$. Choose such a slot and write $h_i$ for the powered count there. At that slot $h_i-b_i$ energy units pay for idle processors. After that slot and up to and including the right separator, there must be at least $2-h_i$ wakes. Each block has its own chosen slot and its own subsequent transition interval. These charges are disjoint, including from the two initial wakes. The busy energy equals $P$. Thus every feasible schedule satisfies
$ E≥P+2+sum_i(2-b_i). $
This inequality permits arbitrary powered idling and any physical processor assignment.

Let $S=\{i:b_i=2\}$, put $s=|S|$, and let $z$ count blocks with $b_i=0$. Then $sum_i(2-b_i)=n-s+z$. Energy at most $E_0$ implies $s≥k+z$. On the first phase of a block in $S$, both processors are busy and the only eligible jobs are $X$ and $Y$. Since a job cannot execute in parallel with itself, $Y$ must execute in every one of these slots. Consequently
$ sum_(i in S) A_i≤p_Y=k C-T. $
If $s≥k+1$, the left hand side is at least $(k+1)(C-b)>k C$, a contradiction. Hence $s=k$ and $z=0$.

Every unselected block now needs at least one unit of flexible processing per first-phase slot. Every selected block needs two per first-phase slot and one per second-phase slot. This forces
$ p_X+p_Y ≥ sum_i A_i+sum_(i in S) L_i. $
Substitute the prescribed volumes and $s=k$. This last inequality says $sum_(i in S)a_i≤T$. The earlier individual bound on $Y$ says $sum_(i in S)a_i≥T$. The selected indices therefore solve the source instance. The same construction also works if extra processors are available. The first phase has only two eligible jobs, so the minimum busy level is at most two in every block. At its right separator at least two processors must be powered. Even if more than two were powered at the chosen slot, its idle energy and subsequent starts still cover $2-b_i$. Both flexible-volume lower bounds continue to hold. The witnessing schedule uses just two processors. Large numeric block lengths are used in the encoding, so this establishes ordinary NP-hardness.

*Example.* Take entries $1,3,4$, with $k=2$ and $T=5$. The construction gives $C=15$, flexible volumes $p_X=47$, $p_Y=25$, total processing $P=96$, and budget 99. The selected entries $1$ and $4$ give the following busy counts. All four separator slots have both processors busy.

#align(center)[#table(columns: 4, align: center, stroke: 0.5pt, inset: 5pt,
  [Item weight], [No rigid work], [One rigid job], [Busy processors throughout],
  [1], [14 slots], [2 slots], [2],
  [3], [12 slots], [6 slots], [1],
  [4], [11 slots], [8 slots], [2],
)]
The two initial wakes and the one wake after the middle block account for the three energy units beyond processing. With $T=6$ the same windows have new job volumes and budget 100. No pair sums to six, so every schedule exceeds that new budget.

#pagebreak()
= A polynomial-size witness for binary time

For membership in NP for the full model, partition the horizon at all release times and deadlines. At most $2N$ segments have to be described for $N$ jobs. In any feasible schedule write $h_t$ for the number of powered processors and put $h=0$ before the horizon. Canonically power processors $1,...,h_t$. This realizes the smallest possible starts for that profile, $sum_t max(0,h_t-h_(t-1))$, and all assignments can migrate between slots. Clip the heights at $N$, which can only reduce powered area and positive variation and leaves sufficient capacity for every assignment.

In each segment keep its first and last slots fixed. Reorder its interior slots, carrying their job assignments along, by nondecreasing powered count if an interior minimum precedes an interior maximum, and by nonincreasing count otherwise. An empty or constant interior needs no reordering. Every involved job is eligible throughout the segment. Along the original path from the retained first height to the retained last height the two extrema are met in the chosen order. The positive variation along this path dominates that of the path through just the extrema in that order. The sorted interior attains the latter bound. Thus the replacement has no greater energy and keeps the transitions crossing segment boundaries unchanged. There are at most $N+3$ constant-height runs per segment.

A certificate lists these run lengths and heights and specifies each job's integer service volume in each run. Check its eligibility, total processing, the computed energy, and that in a run of length $D$ and height $h$ each job receives at most $D$ and all jobs together receive at most $h D$. These run conditions suffice: place each job's volume consecutively into $h$ rows of $D$ slots, wrapping at row endpoints. A split job's suffix and prefix use distinct slot indices because its total is at most $D$. All certificate sizes and arithmetic are polynomial in the bit length of the input. This establishes NP membership without expanding the horizon.

Finally, for two processors and just two flexible jobs, a direct algorithm over the expanded horizon $H$ stores the completed amounts of the two jobs and the previous powered count. At a slot the occupied rigid capacity is known. Try each subset of eligible unfinished flexible jobs that fits, choose a powered count covering the load, and charge that count plus the positive increase over the previous count. There are $O(H(p_X+1)(p_Y+1))$ transitions up to a fixed constant once rigid occupancy has been computed. Together with the reduction this proves weak NP-completeness on the stated subclass. Strong NP-hardness for the general case and the complexity with processing requirements restricted to one and two remain separate questions.

#pagebreak()
= A sharp boundary at one flexible job

With unit wake-up cost, any number of processors, and at most one flexible job, the exact optimum can be computed in polynomial time on binary input. With two flexible jobs the preceding reduction applies. This comparison permits arbitrarily many rigid jobs with arbitrary binary window lengths.

Fix the jobs executed in each slot. Migration allows us to assign them to the lowest-numbered processors in that slot. The energy with exactly the busy processors powered is $P$ plus the sum of positive increments of the busy counts, starting from zero. This is optimal for that assignment. To see this, label the powered processors in any schedule by rank in each slot and put busy work on the lower ranks. This can only reduce wake-ups. On each rank disconnecting its distinct busy runs costs one wake per intervening gap; keeping the rank powered over that gap costs at least one unit of idle power. Initial powered idle and trailing powered idle yield no savings. Thus an optimum with no powered idle always exists at wake-up cost one.

Write $f_t$ for the rigid load, with zero immediately before and after the horizon. The flexible job selects $p$ distinct eligible slots in its window with $f_t<m$. Split these eligible slots into maximal constant-load runs within the window. This takes $O(N log N)$ time at the rigid interval endpoints. In each run of length $D$ write $f$ for its height. Let $alpha=1$ if the preceding slot's rigid height is at most $f$, and zero otherwise. Let $beta=1$ if the following slot's height is strictly greater than $f$, and zero otherwise. Equal-height boundaries of the flexible window are included with the adjacent outside slot unselected.

If the indicator of selection is $y$ in the run, its contribution to the *increase* in starts over the rigid profile is
$ alpha y_1-beta y_D + "number of internal changes from zero to one". $
Across a strict rigid rise the increment changes by $y_"new"-y_"old"$, and across a strict fall it is unchanged. This proves the identity and separates all runs. The minimum contribution for zero, intermediate, and full selected volume is respectively $0$, $min(alpha,1-beta)$ and $alpha-beta$. In the intermediate case choose a prefix or a suffix. If both endpoints are chosen with an internal gap, at least one internal rise is necessary, so that option cannot improve the formula.

A run with $alpha=0,beta=1$ saves one wake exactly when filled. A run with $alpha=1,beta=0$ costs one extra wake whenever it is used. Every other run can supply any amount at zero change. Let $D_0$ be the total capacity of all runs outside the cost-one class. Compute the largest number $s$ of saving runs whose lengths sum to at most $p$ by taking the shortest first. Compute the smallest number $c$ of cost-one runs covering $(p-D_0)_+$ by taking the longest first; report infeasibility if their total is insufficient. The minimum extra starts are $c-s$. Indeed each of the two counts bounds every assignment. If $p≤D_0$, fill the $s$ saving runs and assign the remainder anywhere in unused non-cost-one capacity. If $p>D_0$, fill every non-cost-one run and assign the excess within the $c$ chosen runs. Both bounds are attained together. The optimum energy is the new total processing volume plus the rigid starts plus $c-s$. Sorting uses only polynomially many binary integers. The formula also works for any fixed $0<q≤1$ by multiplying starts by $q$.

*Verification.* The proof of the reduction and membership in NP is given above. An independent exact scheduler in `checks/check_offline_subset_sum.py` tested 1,219 two-processor instances and 574 instances with sufficient processors to remove the cap. Across these 1,793 cases all 420 yes cases attained the exact stated threshold and none of the 1,373 no cases met it. The one-flexible-job formula agreed with exhaustive slot selection in 21,430 comparisons. The Lean modules `PLTR/OfflineBlockEnergy.lean` and `PLTR/OfflineSubsetSum.lean` verify the energy bound for powered and busy count traces, the two flexible-volume inequalities from slot counts, and the subset-sum arithmetic. The full reduction, its input encoding, the NP witness, and the one-flexible-job algorithm have mathematical proofs here.
