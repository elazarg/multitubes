# How many iterations does Howard's algorithm need?

The cycle time of the capstone's timed event graph is the maximum cycle mean of its delay matrix: the two-event network of the [dossier](../README.md) has cycle time $3$, attained by the self-loop of delay $3$. [`CertifiedSchedule`](../DiscreteEventSystems/CertifiedSchedule.lean) turns a maximizing closed walk into a certified schedule, but it does not say how to find one. The method used in practice is Howard's policy iteration, specialized to max-plus algebra by Cochet-Terrasson, Cohen, Gaubert, McGettrick and Quadrat (CCGMQ). It is observed to run in almost linear time. CCGMQ conjectured that the number of iterations is polynomial in the number of edges, and Hansen conjectured that it is at most the number of edges. A preprint of Zhong and Ye claims exponential lower bounds for Hansen's rule. Theorem G below proves one for the CCGMQ rule, which refutes CCGMQ's conjecture.

This note does five things.

1. It reproduces the known lower-bound family of Asadi, Chatterjee and de Raaij exactly.
2. It records a recent preprint's exponential lower bound for Howard's rule, confirms its counting lemma computationally and reproduces its iteration counts. The proofs are not verified here.
3. It proves that on a *gated* family, whose max-plus matrix has $146d$ finite entries, every admissible run of the CCGMQ rule is forced and takes exactly $6\cdot2^d+3$ improvements, for every $d\ge2$ (Theorem G, with a proof by Codex). A checker verifies every intermediate claim of the proof in exact arithmetic for $2\le d\le8$. The proof is not formalized in Lean.
4. It proves structural bounds that relate the iteration count to closed-walk creations and to the number of distinct cycle means.
5. It shows that Howard's algorithm on deterministic discounted problems is exactly the library's strategy iteration. Its bound by the number of strategies therefore cannot become polynomial, if the preprint is right.

Item 3 settles CCGMQ's conjecture in the negative. Items 2 and 5 rest on a preprint whose proofs are not verified here.

## Setting

A graph has $N$ vertices, and every vertex has at least one outgoing *move* $v\to t$ with a rational weight. For a timed event graph with $x_k(v)=\max_e(x_{k-1}(u)+a_e)$, vertex $v$ has a move to each $u$ it depends on, with weight $a_e$. A *policy* $\pi$ picks one move per vertex. Following $\pi$ from $v$ reaches a closed walk, whose mean is $\eta_\pi(v)$. This is the gain of an average-reward Markov decision process, and its maximum over policies is the maximum cycle mean reachable from $v$. The *bias* satisfies $x_\pi(v)=w(v,\pi(v))-\eta_\pi(v)+x_\pi(\pi(v))$, and it is fixed on each closed walk of $\pi$ by a normalization at one of its vertices. The normalization sets $0$ at the least vertex (Howard; Zhong and Ye), keeps the previous bias at the least vertex (*inherit*), or keeps the previous bias at the vertex where a walk from the least unvisited vertex first repeats (CCGMQ, Algorithm 4.1). The *appraisal* of a move $v\to t$ of weight $w$ is $w-\eta(t)+x(t)$, and a policy's own moves have appraisal $x(v)$.

- **Rule L** (Hansen; rule (4.2) of Zhong and Ye). Every vertex maximizes $(\eta(t),\text{appraisal})$ lexicographically over its moves, keeping its move when that attains the maximum.
- **Rule C** (CCGMQ, Algorithm 4.3). Let $J$ be the set of vertices with a move to a target of larger mean. If $J\ne\varnothing$, a *gain step*: only the vertices of $J$ switch, each to some move of largest target mean. Otherwise a *bias step*: every vertex whose best appraisal among moves to targets of equal mean exceeds its bias switches to such a best move.

A step *creates* a closed walk when the new policy contains a closed walk that the old one does not. $m_c$ denotes the number of distinct means of simple cycles of the graph. Every value $\eta(v)$ is one of them.

## Known families, reproduced exactly

**Asadi, Chatterjee and de Raaij (UAI 2025).** On $2n$ vertices with weights of size $O(n^2)$, Howard's rule started at their policy $\pi_1$ visits $(n^2+7n-6)/2$ policies, which their Theorem 3.2 counts as iterations. That is $(n^2+7n-8)/2$ improvements. The checker reproduces this exactly for $n=2,\dots,15$, with the edge sets of their Section 4.1 read with $(t_i,t_j)$ for $j<i$ and a loop at each $t_i$. Those edge sets have $(5n^2+n)/2$ edges, not the $(3n^2+n)/2$ stated in the theorem. The family is quadratic, not exponential.

**Zhong and Ye (preprint).** *Policy Iteration Is Not Polynomial for Deterministic Markov Decision Processes: The Price of Algorithmic Anarchy*, [arXiv:2609.40147](https://arxiv.org/abs/2609.40147) (v1 30 September 2026, v3 25 November 2026), is treated here as a lead. Its proofs have not been verified. Its Theorem 5.1 gives deterministic average-reward instances with $N=44d$ vertices, at most four moves each and a strongly connected graph. With weights of $O(N)$ bits, Howard's rule (4.2) needs at least $6\cdot2^d-6$ iterations before any vertex attains its optimal mean. This refutes Hansen's conjecture of at most $M$ iterations on a graph with $M$ edges. Its Theorem 2.1 gives the same for discounted problems. Computationally, the checker confirms the following for $d=1,\dots,6$, and `--large` adds $d=7,8$.

- Lemma 5.2 holds: the policy after $3k-1$ improvements contains the encoded closed walk $C_k$, for $1\le k\le2^{d+1}-2$.
- No vertex attains its optimal mean before iteration $6\cdot2^d-6$.
- No step offers a tie between non-current maximizers, so the run does not depend on tie-breaking.
- Rule L takes $13,27,51,99,195,387,771,1542$ improvements for $d=1,\dots,8$. That is $6\cdot2^d+3$ for $2\le d\le7$, but not for $d=1$ or $d=8$. At $d=8$ the count exceeds $M=143d=1144$.

The CCGMQ rule behaves differently on the same instances. Choosing, in a gain step, the move of largest target mean with the best appraisal gives $14,27,51,99,195,388$ improvements for $d=1,\dots,6$. Choosing the first such move ends after $12,9,9,9,9,9$. CCGMQ allow any move of largest target mean, so this family does not decide their conjecture. The gated family below removes that freedom.

## A gated family with forced runs

In the Zhong–Ye family, replace the two moves $a_2,a_3$ of each vertex of their first group (the ring $A$ of the proof below), which cross into their second group (the ring $B$), by one move of weight $0$ into a private *gate* vertex that carries both. Every vertex then has at most one move into the other ring. The result has $55d$ vertices, $154d$ moves, at most three moves per vertex, and $146d$ entries in its max-plus matrix. It is strongly connected.

**Checked ($d\le8$).** Along the CCGMQ run from the image of the start policy, every gain step offers each vertex of $J$ exactly one move of largest target mean. Every bias step offers each switching vertex exactly one best move. Every policy of the run has closed walks with pairwise distinct means. By Proposition N below, every admissible CCGMQ run is therefore the same run, whatever choices and normalization it uses. It takes $6\cdot2^d+3$ improvements for $2\le d\le8$, and $14$ for $d=1$. Rule L and the CCGMQ rule on the max-plus matrix give the same counts. The checker verifies $d\le5$, and `--large` verifies $d=6,7,8$. Runs of the implementation for $d=9,10$, which the checker does not repeat, take $3075$ and $6147$ improvements, with every step forced. Theorem G proves the count for every $d\ge2$.

**Theorem G (an exponential forced run).** Let $d\ge2$. On the gated family, started at the start policy described in the proof below (the image of Zhong and Ye's), every admissible run of the CCGMQ rule makes exactly $6\cdot2^d+3$ improvements, whatever choices the rule leaves open and whatever normalization of the bias it uses. The same holds on the max-plus matrix of the family, which has $55d$ rows and $146d$ finite entries, started at the start policy mapped by successor. Multiplying the weights by $d2^{d+1}$ makes them integers of $O(d)$ bits. CCGMQ's Algorithm 4.4 begins "(1) Initialization. Select an arbitrary policy $\pi_1$." So their algorithm needs at least $6\cdot2^{E/146}+3$ improvements on some matrix with $E$ finite entries, for every $E=146d$ with $d\ge2$. Their conjecture that "the worst case value of the number of iterations $N_H$ is polynomial in $E$" is false.

Counting the final evaluation, which finds the policy stable, as an iteration adds one. At $d=1$ the run takes $14$ improvements, and the proof uses $d\ge2$ only in its final phase. The two-ring binary counter is Zhong and Ye's (their Section 5). The proof below is by Codex. It derives the run of the gated family under the CCGMQ rule directly and does not use Zhong and Ye's lemmas, which concern rule L. The gates are what force the run. In the ungated family a vertex of $A$ has two moves into $B$, and a gain step may take either. With a gate, the vertex has one such move, and the choice between the two crossings is made by the gate in bias steps, where the rule determines it. A gate makes that choice before the gain step that uses it, so the proof must show that the choice is still the right one after that step.

### Proof of Theorem G

*The instance.* There are two rings of blocks: $A$ with $d$ blocks and $B$ with $3d$, indexed from $0$ and cyclically within each ring. Each block has a head and two lanes $p=0,1$ of five vertices $j=0,\dots,4$. Vertex $j=0$ is the lane's root. A lane vertex has a *reset* to the head of its block, of weight $-24$, and an *advance* to the next vertex of its lane, of weight $0$. The advance from $j=4$ goes to the head instead and has the lane's *last weight* $r^p$. A head has a move to each root of the next block of its ring, of weight $0$. Put

$$
f_i=2^{i-d},\qquad \varepsilon=\frac{3}{d\,2^{d+1}},\qquad K_h=64(h-4d).
$$

The last weights are as follows, for $0\le i<d$. The blocks $B_i$, $B_{d+i}$ and $B_{2d+i}$ form the *first*, *middle* and *last group* of $B$.

| block | $r^0$ | $r^1$ |
| --- | ---: | ---: |
| $A_i$ | $0$ | $f_i$ |
| $B_i$ | $0$ | $0$ |
| $B_{d+i}$ | $-16$ | $0$ |
| $B_{2d+i}$ | $16+\varepsilon$ | $3f_i+\varepsilon$ |

Every vertex so far also has an *exit* into the other ring. In $B_k$, with $i=k\bmod d$, the lane vertex $(p,j)$ exits to root $p$ of $A_i$ with weight $K_k+j$, and the head exits to the head of $A_{i-1}$ with weight $K_k+24$. In $A_i$ an exit has weight $0$ and enters a private gate. The gate of $(p,j)$ has two moves, in this order: to root $p$ of $B_{d+i}$ with weight $K_i+j$, and to root $1-p$ of $B_i$ with weight $K_i+j+8$. The gate of the head of $A_i$ moves to the heads of $B_{d+i-1}$ and $B_{i-1}$, with weights $K_i+24$ and $K_i+32$. Every move takes one time unit, the moves into gates included. In the *start policy* the heads of $A$ select lane $0$, the vertices of lane $0$ of $A$ advance and those of lane $1$ reset, every vertex of $B$ exits, and every gate selects its first move. This is the function `gated` of the implementation, whose lanes are `s`, `sp` in $A$ and `S`, `Sp` in $B$, with the head at $j=5$.

*The rule.* At a policy with one closed walk every vertex has its mean $\mu$, and a move $v\to z$ of weight $w$ has appraisal $w-\mu+x(z)$, the current move's being $x(v)$. We show that each step of rule C has exactly one admissible outcome. In each gain step, every vertex of $J$ has exactly one move of largest target mean. In each bias step, every vertex has a unique best move or keeps its move at a tie with it. In particular a gate's bias update is determined, even at an equality. Policies with two closed walks occur only before gain steps, which compare means only. So every comparison of biases is between vertices reaching the same closed walk, and by the argument of Proposition N nothing below depends on the normalization. We normalize as convenient.

*The encoded closed walks.* For a word $b=(b_0,\dots,b_{d-1})$ of bits, low bit first, let $l=\sum_i2^ib_i$. The closed walk $C_{2l}$ of $A$ uses lane $b_i$ throughout block $A_i$, and the closed walk $C_{2l+1}$ of $B$ uses lane $b_i$ throughout each of $B_i$, $B_{d+i}$ and $B_{2d+i}$. The three blocks of $B$ for bit $i$ have last weights adding up to $3f_ib_i+\varepsilon$, so the means are

$$
\mu_A(l)=\frac{l\,2^{-d}}{6d},\qquad \mu_B(l)=\frac{(l+1/2)\,2^{-d}}{6d},
$$

and $\mu_A(l)<\mu_B(l)<\mu_A(l+1)$. The ring of the current encoded closed walk is *active*. In each of its blocks the lane that the walk uses is *selected*, and the other is *opposite*. A lane has *suffix length* $s$ when exactly its last $s$ vertices advance and the others reset.

*The three-step invariant.* We prove by induction on $n$, for $0\le n\le2^{d+1}-1$, that after $3n$ improvements the following hold.

1. The policy has exactly one closed walk, $C_n$.
2. In the active ring every opposite lane has suffix length $2$, or $0$ when $n=0$.
3. Every vertex of the other ring exits (gates excepted).
4. If $B$ is active, every gate of $A$ selects a move of largest appraisal.

The start policy satisfies this for $n=0$. Each passage from $n$ to $n+1$ takes three improvements: the first opens a lap of the other ring, the second closes it into $C_{n+1}$, and the third, a gain step, sends the old ring onto it. We first collect the computations it uses.

*Internal comparisons in the active ring.* Let $H_k$ be the bias of the head of block $k$ of the active ring, $X_k$ that of its selected root, and $r_k$ the last weight of its selected lane. While $C_n$ is a closed walk of the policy, the bias recurrence along it gives, with five moves from a root to its head and one from a head to the next root,

$$
X_k=H_k+r_k-5\mu,\qquad H_{k-1}=X_k-\mu,\qquad X_{k+1}-X_k=6\mu-r_k.\qquad(\mathrm{root})
$$

An opposite root that resets has bias $H_k-24-\mu$, so it lies below the selected root by $P_k=24+r_k-4\mu>7$, since $r_k\ge-16$ and $0\le\mu<1/(6d)$. Consider a lane vertex $j$ of block $k$. If $j<4$ and its successor resets, advancing has appraisal $H_k-24-2\mu$ and resetting $H_k-24-\mu$, so advancing is worse by $\mu$; at $\mu=0$ the two tie and the current reset is kept. If its successor advances all the way to the head, advancing beats resetting by $24+r^p-(4-j)\mu>0$. At $j=4$ advancing beats resetting by $24+r^p>0$. So, as long as the exits stay worse, each bias step lengthens every opposite suffix by exactly one and keeps every advancing vertex, and each head keeps its selected root, which beats the opposite root by $P_k>7$ while that root resets.

*Exits from the active ring are worse.* This bound holds at every policy with one closed walk used below, the final phase included. Normalize the least bias on the active closed walk to $0$. Along the closed walk a bias difference is a sum of weights minus a nonnegative multiple of the mean. So the biases on it span at most the sum of its positive weights, which is at most $d(16+\varepsilon)\le17d+1$ for every closed walk used here: the only positive weights of $B$ are the last weights of its last group, each at most $16+\varepsilon$, and the last weights of $A$ add up to less than one. Hence every root and head of the active ring has bias at most $17d+18$. Heads and selected roots lie on the closed walk, and an opposite root either resets, below its head, or advances all the way, at most $16+\varepsilon<17$ above it. Every vertex of the active ring has bias at least $-25$: it lies on the closed walk, or resets, at least $-24-\mu$, or reaches its head by at most five advances of total weight at least $-16$, at least $-16-5\mu>-21$. An exit from the active ring crosses to the other ring, follows the policy there, and crosses back to a root or head of the active ring. Each crossing has weight at most $-64d$, gate legs included: the exits of $B_k$ have weights $K_k+j$ and $K_k+24$ with $k\le3d-1$, and a gate of $A_i$ at most $K_i+32$ with $i\le d-1$. In the other ring the policy either exits at once or follows an open lap to its first exit, so the path meets each block at most once. It therefore collects positive weight at most $d(16+\varepsilon)\le17d$ in $B$, and less than one in $A$. The exit's appraisal is at most $(17d+18)+17d-128d<-25$, below the bias of every vertex of the active ring. So no exit of the active ring is a best move, at any policy of the shapes below.

*Biases in the ring about to be built.* After $3n$ improvements, let $Z_h^p$ be the bias of root $p$ of block $h$ of the other ring, and $Z_h=\max_pZ_h^p$. All these vertices exit. We show that lane vertex $(p,j)$ has bias $Z_h^p+j$ and that the head of block $h$ has bias

$$
Z_h+24-\mu.\qquad(\mathrm{head})
$$

*Building $B$.* Here $A$ is active with word $b$. The exits of $B_k$ go straight to $A_i$, $i=k\bmod d$, so $Z_k^p=K_k-\mu+x(\text{root }p\text{ of }A_i)$, and the lane vertices add their offsets $j$. The selected root of $A_i$, of bit $b_i$, beats the other by $P_i>7$. So the *preferred* root of $B_k$, the one of larger bias, is the one of bit $b_{k\bmod d}$, ahead by more than $7$, and $Z_k=K_k+X^A_i-\mu$. The head of $B_k$ exits to the head of $A_{i-1}$, whose bias is $X^A_i-\mu$ by (root), and this gives (head). By (root) in $A$, $Z_{k+1}-Z_k=64+6\mu-r^A_i\ge63$ for $k<3d-1$, including the passages from one group to the next, where $i+1$ wraps to $0$. At the wrap of $B$ itself, $Z_0-Z_{3d-1}=K_0-K_{3d-1}+X^A_0-X^A_{d-1}=-64(3d-1)+6\mu-r^A_{d-1}$.

*Building $A$.* Here $B$ is active with word $b$, and $u=6d\mu\in(0,1)$. Let $z_i$ be the number of zero bits of $b$ below position $i$. The selected last weights of $B$ are $0$ in the first group and, in the middle group, $-16$ at each zero bit. Summing (root) over the blocks $i,\dots,d+i-1$ of $B$ gives

$$
X_{d+i}-X_i=u+16z_i.\qquad(\mathrm{difference})
$$

By the invariant every gate of $A$ selects its better move. Up to the common offset $K_i+j-2\mu$, a vertex of lane $b_i$ of $A_i$ therefore has bias $\max(X_{d+i},X_i+8-P_i)=X_{d+i}$, because $P_i=24-4\mu>8-u$. A vertex of the opposite lane has bias $\max(X_{d+i}-P_{d+i},X_i+8)$. These maxima do not depend on $j$, so the offsets $j$ hold even when a gate's two moves tie. The first bias minus the second is

$$
\min\bigl(P_{d+i},\ 16z_i+u-8\bigr).\qquad(\mathrm{carry})
$$

Its absolute value exceeds $7$: it is $u-8\in(-8,-7)$ when $z_i=0$, and above $7$ otherwise. So the preferred lane of $A_i$ is $b_i$, unless all bits below $i$ are one, when it is $1-b_i$. The preferred lanes thus spell the word $b+1$, wrapping from all ones to all zeros. The gate of the head of $A_i$ chooses between the heads of $B_{d+i-1}$ and $B_{i-1}$, of biases $X_{d+i}-\mu$ and $X_i-\mu$ by (root), with weights $K_i+24$ and $K_i+32$. With the move into the gate this gives (head), where

$$
Z_i=K_i-2\mu+\max(X_{d+i},\ X_i+8).
$$

For $i<d-1$, both arguments of the maximum grow by at least $6\mu$ from $i$ to $i+1$, because the selected last weights of the first and middle groups are at most $0$. So $Z_{i+1}-Z_i\ge64$, and $Z_0-Z_{d-1}\le-64(d-1)$.

*First improvement: open a lap.* After $3n$ improvements there is one closed walk, so every vertex has mean $\mu$ and the step is a bias step. In the ring being built, a lane vertex $(p,j)$ with $j<4$ has an advance of appraisal $Z_h^p+j+1-\mu$, which beats its current exit, of appraisal $Z_h^p+j$. Its reset has appraisal $Z_h-2\mu$ by (head), and the reset beats the advance by $Z_h-Z_h^p-(j+1)-\mu$. On the preferred lane, where $Z_h^p=Z_h$, the advance wins. On the opposite lane, where $Z_h-Z_h^p>7$, the reset wins. At $j=4$ the advance has appraisal $Z_h+24+r^p-2\mu$, which beats the reset and beats the exit by at least $4-2\mu$, since $r^p\ge-16$. The better internal move of a head goes to the preferred root of the next block, with appraisal $Z_{h+1}-\mu$, and it beats the exit, of appraisal $Z_h+24-\mu$, exactly when $Z_{h+1}-Z_h>24$. This holds at every head but the last, by the growth of $Z$. At the last head the index wraps, and $Z_0-Z_{\mathrm{last}}$ is at most $-64(d-1)$ when building $A$ and equals $-64(3d-1)+6\mu-r^A_{d-1}<0$ when building $B$, so the exit wins strictly. The step therefore builds the whole new lap except its closing move, with suffix length one on every opposite lane. The active ring takes one more bias step as described above, and its closed walk survives, still reached by every vertex. When building $A$, the gates of $A$ keep their moves, now and at the second improvement: each selects its better move, and its targets, which are heads, selected roots and resetting opposite roots of $B$, keep their biases. When building $B$, the gates of $A$ may move, but while $A$ is active no vertex of $A$ exits, so nothing enters a gate and these moves change no other bias. Only the gate moves made at the second improvement matter, and they are treated below.

*Second improvement: test the closing move.* Keep the normalization on the old closed walk. The heads, selected roots and resetting opposite roots of the old ring keep their biases. So the exits of the ring being built keep their appraisals, when building $A$ through gates that still select their better moves. Every vertex of the ring being built that switched at the first improvement now has a strictly larger bias. Its new move had a strictly larger appraisal, and following the new policy to the old closed walk adds up nonnegative gains in appraisal. So it strictly prefers its current move to its exit. Along the open lap (root) holds except across the missing closing move, so the internal comparisons of the active ring apply there. They give suffix length two on every opposite lane, and they leave the preferred lanes and every head but the last unchanged. At the last head the better internal move closes the encoded closed walk being built, of mean $\mu_{\mathrm{new}}$. Every other move of the lap is a policy move, so summing the bias recurrences along the lap cancels the biases. The advantage of closing over the current exit is

$$
m\,(\mu_{\mathrm{new}}-\mu),\qquad m=6d\text{ when building }A,\quad m=18d\text{ when building }B.\qquad(\mathrm{close})
$$

Except at the wrap from all ones in $B$, which is the final phase, $\mu_{\mathrm{new}}>\mu$. So the step closes the lap, and the policy has exactly two closed walks, $C_n$ and $C_{n+1}$, with distinct means. The old ring has taken a second bias step, and its opposite roots still reset.

*The gate comparison before and after closing.* This is needed when the new closed walk lies in $B$. Let $\nu$ be the mean of the old closed walk of $A$, and $\nu'$ that of the new one of $B$, which uses the same word $b$. The second improvement chooses the moves of the gates of $A$ from the biases of the open lap, but the gates must be optimal for the closed walk. On the open lap, the selected roots and the resetting opposite roots of $B$ satisfy (root) with mean $\nu$, except across the missing closing move. The blocks from $i$ to $d+i$ avoid that move, so (difference) holds with $u=6d\nu$. After closing, the same holds with $\nu'$. Both $6d\nu$ and $6d\nu'$ lie in $[0,1)$, and $6d\nu'>0$. Below, $w$ stands for $6d\nu$ on the open lap and for $6d\nu'$ on the closed walk, and $\nu$ stands for $\nu'$ on the closed walk. Leaving out the common part $K_i+j$ or $K_i+24$ of the weights, the appraisal of a gate's first move minus that of its second is as follows.

| gate of $A_i$ | first minus second |
| --- | --- |
| lane $p=b_i$ | $16z_i+w+24-4\nu-8$ |
| lane $p\ne b_i$ | $16z_i+w-\bigl(24-16(1-b_i)-4\nu\bigr)-8$ |
| head, $i>0$ | $16z_i+w-8$ |

The first row is positive. The second row is $16(z_i-1-b_i)$ plus $w+4\nu\in[0,2)$. The third is $w-8<0$ when $z_i=0$, and at least $8$ otherwise. So each keeps one strict sign through the closing, except the second row when its multiple of $16$ is $0$ and $\nu=0$. For the head gate of $A_0$ the second move goes to the head of $B_{3d-1}$, the end of the open lap. By (close), that head's bias on the open lap is $X_0-\nu-18d(\nu'-\nu)$, and on the closed walk it is $X_0-\nu'$. So the gate's first minus second is $w-8+18d(\nu'-\nu)$ on the open lap and $6d\nu'-8$ on the closed walk. Both are negative, since $18d(\nu'-\nu)=3\cdot2^{-d-1}<1$.

The only sign that can change is that of the second row when its multiple of $16$ vanishes and $\nu=0$: the open value is then $0$, and the closed value $6d\nu'>0$. Now $\nu=0$ only at the first passage, $n=0$, where $A$ has the word $0$. Every gate starts at its first move. At the start both targets of a lane gate of $A_i$ exit to $A_i$, so the first move leads by $K_{d+i}-K_i-8=64d-8$ plus a difference of biases of the two roots of $A_i$, which is $\pm P_i=\pm24$ at mean $0$. So the first improvement keeps every lane gate at its first move. At the equality the second improvement keeps the current move, the first, and that is the move preferred after closing. So after the second improvement every gate of $A$ selects its better move for the closed walk. This is also why the gated run does not follow from the ungated one by letting each gain step pick an arbitrary move of largest target mean. A gate commits in a bias step, against the values of the open lap, and its choice has to be checked against those of the closed walk.

*Third improvement: change rings.* The policy now has the closed walks $C_n$, of mean $\mu$, and $C_{n+1}$, of larger mean, and every vertex of the new ring reaches $C_{n+1}$. Every vertex of the old ring other than a gate has exactly one move to a target of larger mean, namely its exit, through its gate when in $A$. A gate has both targets in $B$ and already has their mean, and no vertex of the new ring has a target of larger mean. So the step is a gain step, $J$ is exactly the set of non-gate vertices of the old ring, and each of them has exactly one move of largest target mean. Every other vertex keeps its move. This keeps the new encoded closed walk, its opposite suffixes of length two, and the gates of $A$. When the new ring is $B$, its internal policy is unchanged, so its bias differences are those computed after closing and the gates still select their better moves. When the new ring is $A$, the exits of $B$ go straight to $A$. The invariant holds after $3(n+1)$ improvements. Induction reaches $C_{2^{d+1}-1}$ after $3(2^{d+1}-1)$ improvements, and this prefix alone is exponential in $d$.

*The six final improvements.* Let $t_0=3(2^{d+1}-1)$, and number the policies from there by $s=t-t_0$. At $s=0$ the active closed walk uses lane $1$ in every block of $B$, and its mean $\mu_*$ satisfies $6d\mu_*=1-2^{-d-1}$. All bits are one, so every preferred lane of $A$ is lane $0$, and the next encoded closed walk would have mean $0$. The first improvement opens the lap of $A$ as above. At $s=2$ the closing test (close) has advantage $-6d\mu_*<0$, so the lap stays open. A lower bound on the counting prefix does not give the exact count, so we follow the run to its end. The policies have the following shapes. An open lap of $A$ exits at its last head, and its other heads select lane $0$ until $s=6$.

| $s$ | suffix of lane $0$ in $B$ | suffix of lane $1$ in $A$ | heads |
| --- | --- | --- | --- |
| $0$ | $2$ | all of $A$ exits | $B$: all lane $1$ |
| $1$ | $3$ | $1$ | $A$: open lap; $B$: all lane $1$ |
| $2$ | $4$ | $2$ | the same |
| $3$ | $5$ | $3$ | the same |
| $4$ | $5$ | $4$ | $B$ selects lane $0$ exactly on entering its last group |
| $5$ | $5$ | $5$ | the same |
| $6$ | $5$ | $5$ | the heads of $A$ but the last select lane $1$ |

Lane $1$ of $B$ advances throughout, and from $s=3$ on so does lane $0$. Their last weights tie in the first group, favour lane $1$ in the middle group and favour lane $0$ in the last group. So the head moves of $B$ at $s=4$ give the new mean $\rho=(16+\varepsilon)/18<1$. From then on the lanes and heads of $B$ are stable: even the worst complete lane beats resetting, since $24-16-4\rho>0$, and a head compares the last weights of two complete lanes. Before $s=3$ a resetting root of lane $0$ is worse than the selected root, so the heads of $B$ keep lane $1$. The bound on exits excludes the exits of $B$ throughout.

For the gates and the lap of $A$, normalize the selected root of $B_0$ to $0$ at each policy, write $\mu$ for the current mean, and put $u=6d\mu$. In the first two groups of $B$ the selected lane is always lane $1$, of last weight $0$. So by (root) the selected root of $B_k$ has bias $6k\mu$ for $0\le k\le2d$, and the head before it has bias $6k\mu-\mu$. For $k=0$ that head is the head of $B_{3d-1}$, whose policy move closes the walk of $B$ at the root of $B_0$. Let $D_0$ and $D_1$ be the deficits of the roots of lane $0$ below the selected roots in the first and middle groups. For $s\le2$ these roots reset and $D_0=D_1=24-4\mu$. For $s\ge3$ their lanes are complete, and $D_0=0$, $D_1=16$. After removing the common terms, the two moves of each gate of $A_i$ have the following scores (tailgate).

| gate of $A_i$ | first | second |
| --- | ---: | ---: |
| lane $0$ | $u-D_1$ | $8$ |
| lane $1$ | $u$ | $8-D_0$ |
| head | $u$ | $8$ |

For instance, the exit of a lane vertex $(p,j)$ of $A_i$ has appraisal $F_i+j+e_p-2\mu$, where $F_i=K_i+6i\mu$ and $e_p$ is the score of the move its gate selects. The exit of the head of $A_i$ has appraisal $F_i+24+e_h-3\mu$.

At $s=0$ the gates of lanes $0$ select their second move, those of lanes $1$ their first and those of heads their second, by the invariant. These choices persist through $s=3$, since $u<1$ and $D_0=D_1=24-4\mu$ in the updates producing $s\le3$. The update to $s=4$ sees $D_0=0$, $D_1=16$ and still $u<1$, so every gate selects its second move. The update to $s=5$ sees the final values, with $u=6d\rho=d(16+\varepsilon)/3>8$ because $d\ge2$. This is the first use of $d\ge2$. From $s=5$ on, the gates of lanes $1$ and of heads select their first moves, and $e_h=u$. Which move wins for lanes $0$ depends on $d$ and does not matter. Every gate update is strict and uniform in $i$. Moreover $e_p\le e_h$ throughout. Up to $s=3$, $e_0=e_h=8$ and $e_1=u<8$. At $s=4$ every gate holds its second move, so $e_0=e_1=e_h=8$. From $s=5$ on, $e_h=u$ is the largest entry of the table.

For $1\le s\le5$ the open lap of $A$ uses lane $0$, of weight $0$, throughout. Its last head exits, with bias $F_{d-1}+24+e_h-3\mu$. Going back along the lap, six moves of weight $0$ per block, gives

$$
H_i=F_i+64(d-1-i)+24+e_h-3\mu.\qquad(\mathrm{tailhead})
$$

So a head other than the last beats its exit by $64(d-1-i)>0$. Its better internal move stays on lane $0$ while the root of lane $1$ resets, and switches to lane $1$ once that lane is complete and earns $f_{i+1}>0$. At the last head, closing with the root of lane $0$ has advantage $-6d\mu<0$, as in (close). Closing with the root of lane $1$ is worse while that root resets, and once its lane is complete it gains only $f_0$, for an advantage of $f_0-6d\rho<0$. Both closing moves lose to the exit.

A lane vertex of $A_i$ whose successor advances all the way to the head has an advance of appraisal at least $H_i-(5-j)\mu$. By (tailhead) this beats the exit, of appraisal $F_i+j+e_p-2\mu$, since $e_p\le e_h$, $j\le4$ and $\mu<1$, and it beats the reset as in the active ring. This covers lane $0$, and every vertex of lane $1$ from $s=4$ on. Otherwise only the growing suffix of lane $1$ needs attention. For $1\le s\le3$, $e_1=u<1$ and $e_h=8$, and the reset, of appraisal $H_i-24-\mu$, beats the exit because $8-u>7>j+2\mu$. It beats an advance into a resetting successor by $\mu>0$. So the suffix grows by exactly one at each step. This proves the table, each policy following from the evaluation of the one before.

At $s=6$ the new head moves of $A$ only raise biases upstream along the open lap, by the last weights $f_i$ of the lanes now selected. The last head, its exit and all of $B$ keep their values. So every internal move still beats its exit, every lane is complete, the heads of $B$ and the gates are as before, and the best closing advantage at the last head is $\sum_if_i-6d\rho<0$. No vertex has a strict improvement, and the policy at $s=6$ is stable. Each of the six steps changes the policy. The last one changes the $d-1\ge1$ heads of $A$ other than the last, which is the second use of $d\ge2$. The run therefore makes

$$
3(2^{d+1}-1)+6=6\cdot2^d+3
$$

improvements. Every step above had exactly one admissible outcome. The only ties met were between reset and advance at $\mu=0$, the gate equalities at $\nu=0$, and, in the final phase, between the two complete lanes of a block in the first group of $B$. In each of them the current move is kept. So every admissible run is this run.

*The matrix and the input size.* The only parallel moves are the reset and the advance at $j=4$, which both go to the head, and the advance has the larger weight. The max-plus matrix drops each such reset. There are two in each of the $4d$ blocks, which leaves $154d-8d=146d$ finite entries. Mapping the start policy by successor changes only the vertices $j=4$ of lane $1$ of $A$, which now carry the advance's weight $f_i$ instead of the reset's $-24$. The opposite lanes of $A$ therefore start with suffix length one, and run one step ahead, with suffix lengths $1,2,3$ instead of $0,1,2$. Their roots still reset at the evaluations before the first and second improvements, so every comparison for building $B$ is unchanged, the gate equality at the first closing included. After the first gain step every vertex of $A$ exits, and the difference is gone. Elsewhere in the run every lane vertex $j=4$ that does not exit advances, which is its move in the matrix. So the proof and the count apply to the matrix. The rings reach each other in both directions and each gate is reached from its owner, so the graph is strongly connected. Algorithm 4.4 starts from an arbitrary policy, so the start policy is admissible. Multiplying all weights by $d2^{d+1}$ makes them integers of $O(d)$ bits without changing any comparison. Neither the branching degree nor a choice left open by Algorithm 4.3 accounts for the exponential count. $\square$

**Verification.** The checker [`howard_gated_proof_check.py`](howard_gated_proof_check.py) replays the run in exact rationals and checks every intermediate claim of the proof at every step, for $2\le d\le6$ by default and for $d=7,8$ with `--large`. It checks the invariant after $3n$ improvements, and the exact policy after each of the three improvements of every passage, with no other switch. It checks the identities (root), (head), (difference), (carry) and (close), the gaps $P_k>7$, the growth of $Z$ and the two wrap-around heads, and each ingredient of the bound on exits. It checks the gate table on the open lap and on the closed walk, whose only equality is at $n=0$, $i=1$, lane $1$, where keeping the first move is right. It checks the table of the final phase, (tailgate), (tailhead), the closing advantages and stationarity, and the matrix version. It also checks the claims of Corollaries G1 and G2 below, that the three normalizations of the Setting give the same policy sequence, and that a deliberately wrong claim, the closing advantage with $m=6d$ when building $B$, is reported. All checks pass for $2\le d\le8$. The proof of Theorem G is not formalized in Lean.

### Consequences

**Corollary G1 (no early approximation).** Let $d\ge2$ and $H=6\cdot2^d-3$. Along every admissible run of Theorem G, every vertex has mean below $1/(6d)$ after each of the first $H$ improvements, while the optimal mean of every vertex is $\rho=(16+\varepsilon)/18>8/9$. So even halving the initial optimality gap takes more than $H$ improvements.

*Proof.* By the formulas for $\mu_A$ and $\mu_B$, the encoded closed walk $C_n$ has mean $n/(12d\,2^d)$. By the invariant, after $H=3(2^{d+1}-1)$ improvements the policy has the single closed walk $C_{2^{d+1}-1}$, reached by every vertex, so every mean is then $(2^{d+1}-1)/(12d\,2^d)<1/(6d)$. Means never decrease along a run of rule C, by Lemma A(3), formalized as `Maths.HowardIteration.IsStep.mean_le`. So the same bound holds after every earlier improvement. The final policy has one closed walk, of mean $\rho$, reached by every vertex, and it is stable, so no move has an appraisal above the bias of its vertex: $w(v,t)\le\rho+x(v)-x(t)$ for every move $v\to t$. Summing this around any closed walk shows that its mean is at most $\rho$, so $\rho$ is the optimal mean of every vertex. The start policy has mean $0$ everywhere, so the initial gap is $\rho$ at every vertex. After $H$ improvements it is still above $\rho-1/12>\rho/2$. $\square$

The checker confirms that means never decrease, that they stay below $1/(6d)$ up to improvement $H$, and that the final means equal $\rho$ and agree with Karp's algorithm. For $2\le d\le8$ all means first reach $\rho/2$ at improvement $H+4$, when the heads of $B$ switch in the final phase.

**Corollary G2 (positive integer weights and input length).** Theorem G holds with weights that are positive integers of $O(d)$ bits. The input then has length $L=O(d^2)$, so the number of improvements is $2^{\Omega(\sqrt L)}$ and not polynomial in the binary input length.

*Proof.* Replacing every weight $w$ by $aw+b$ with $a>0$ leaves every run of rule C unchanged. Every move takes one time unit, so the mean $\eta$ of a closed walk becomes $a\eta+b$. The bias recurrence $x(v)=w-\eta+x(t)$ shows that the biases become $ax$, under each normalization of the Setting. So the order of means is kept, and every comparison between appraisals and biases is multiplied by $a$. The weights of the gated family have denominators dividing $Q=d\,2^{d+1}$, and the least of them is $K_0=-256d$. So $w'=Q(w+256d)+1$ is a positive integer, at most $Q(256d+17)+1$, which has $O(d)$ bits. The graph has $154d$ moves and the matrix $146d$ entries, each written with $O(d)$ bits, so $L=O(d^2)$, and $6\cdot2^d+3=2^{\Omega(\sqrt L)}$. $\square$

The checker reruns $d=5$ with the weights $w'$, which are integers from $1$ to $414724$, and gets the same policy sequence.

**Remarks.** Every step of the run of Theorem G has exactly one admissible outcome, so any tie-breaking, randomized or depending on the history of the run, gives the same count. Every use of the CCGMQ algorithm with unit durations inherits the count, such as computing generalized cycle ratios whose durations are all one, or max-plus eigenvectors. Those problems are solved in polynomial time, by Karp's algorithm for the maximum cycle mean and by a Kleene star for an eigenvector, so the count is a property of the algorithm, not of the problem. Some things do not follow. A transfer to Howard's algorithm on discounted problems, to other strategy-improvement rules or to simplex pivot rules would have to reproduce the run. Rule C makes no bias switch while a gain step is available, and the run depends on that. Whether the count survives small perturbations of the weights is open. The run meets exact ties, notably the gate equality at the first passage, which the rule resolves by keeping the current move, and a perturbation could resolve them the other way.

## Structural results

**Lemma A (CCGMQ steps).** Under rule C:

1. A gain step creates no closed walk and strictly raises the mean of every vertex that switches.
2. A bias step keeps every mean, except on vertices that reach a closed walk it creates, where the mean strictly rises.
3. Means never decrease.

*Proof.* In a gain step the vertices of $J$ move to targets of strictly larger old mean, and the others keep moves whose targets have equal old mean. Along the new policy, old means are therefore nondecreasing, with a strict rise at each vertex of $J$. Around a new closed walk they would return to their start, so a new closed walk contains no vertex of $J$, and all its moves are old. So no closed walk is created. The new policy leads every vertex $v$ to an old closed walk, whose mean is its old mean, and that is at least the old mean of $v$'s new target. This gives (1) and (3) for gain steps. In a bias step every move of the new policy goes to a target of equal old mean $\eta$. A walk of the new policy reaches either an old closed walk, keeping the mean, or a new closed walk $C$. On $C$ the appraisals are at least the biases, strictly at the switched vertices, of which there is at least one. Summing around $C$, the biases cancel and give $\sum_Cw-|C|\eta>0$. So the mean of $C$ exceeds $\eta$. $\square$

For rule L, Zhong and Ye's Lemma 4.1 gives the same monotonicity: means never decrease, and where a mean is unchanged the bias does not decrease, strictly at switched vertices. Their proof of Theorem 6.2 shows that every $N$ consecutive steps create a closed walk. CCGMQ's inherited normalization gives the bias monotonicity for rule C. The checker tests both on random graphs.

**Theorem B.** Under rule C, a maximal run of steps that create no closed walk consists of gain steps followed by bias steps, each part of length at most $N-1$. So at most $2N-2$ consecutive steps create no closed walk.

*Proof.* A bias step that creates nothing keeps every mean by Lemma A, so $J$ stays empty and the next step is again a bias step. This gives the order. Now take $K$ consecutive steps of one kind that create nothing, with policies $\pi_0,\dots,\pi_K$. Every closed walk of $\pi_K$ lies in every $\pi_t$ with the same moves. So the means on it are constant, and so are the biases on it under each normalization. Let $P_t(v)$ be $\eta_t(v)$ for gain steps, and $x_t(v)$ for bias steps, where means are constant. Then $P_t\le P_K$ by monotonicity.

We show by induction on $\tau$: if $v$ reaches a closed walk of $\pi_K$ within $\tau$ moves of $\pi_K$, then $P_t(v)=P_K(v)$ for all $t\ge\tau$. For $\tau=0$ this was just shown. Otherwise let $u$ be the target of $\pi_K(v)$, so $P_t(u)=P_K(u)$ for $t\ge\tau-1$. In a gain step with $\eta_t(v)<\eta_K(v)=\eta_t(u)$, the vertex $v$ lies in $J_t$ and moves to a target of mean at least $\eta_K(v)$. By Lemma A, $\eta_{t+1}(v)\ge\eta_K(v)$. In a bias step, the move $\pi_K(v)$ has appraisal $w-\eta+x_t(u)=x_K(v)$. If $x_t(v)<x_K(v)$, then $v$ switches to an appraisal of at least $x_K(v)$, and bias monotonicity gives $x_{t+1}(v)\ge x_K(v)$. Either way $P_{t+1}(v)=P_K(v)$.

Every vertex reaches a closed walk of $\pi_K$ within $N-1$ moves, so $P_{N-1}=P_K$. If $K\ge N$, the step from $\pi_{N-1}$ to $\pi_N$ strictly raises $P$ at a switched vertex, which contradicts $P_N\le P_K$. $\square$

For rule L the bound is $N-1$ (Zhong and Ye). The checker also confirms on every run that gain steps never create closed walks.

**Theorem C (strongly connected graphs).** Under either rule on a strongly connected graph, the top mean $\mu_t=\max_v\eta_t(v)$ strictly increases within every $2N-1$ consecutive steps. Hence the number of iterations is less than $(2N-1)\,m_c$.

*Proof.* Suppose $\mu$ stays constant over $2N-1$ steps from $\pi_t$, and let $T_s=\{v:\eta_s(v)=\mu\}$. This set is nonempty and grows with $s$, since means do not decrease. Each step adds every vertex with a move into $T_s$. Under rule L the chosen move maximizes the target's mean first, so $\eta_{s+1}(v)\ge\max_a\eta_s(\text{target})$. Under rule C, while $T_s\ne V$ strong connectivity gives a vertex outside $T_s$ with a move into it. So $J_s\ne\varnothing$, the step is a gain step, and Lemma A applies to such a vertex. Since every vertex reaches $T_t$ within $N-1$ moves, all means equal $\mu$ after at most $N-1$ steps. Then at most $N-1$ further steps create nothing, by Theorem B for rule C (bias steps) and by Zhong and Ye for rule L. The next step creates a closed walk $C$. All means were $\mu$, so summing appraisals around $C$ gives a mean above $\mu$, and $\mu$ rises within $2N-1$ steps. The top mean takes at most $m_c$ values. So there are at most $(2N-1)(m_c-1)+2N-2$ steps. $\square$

**Theorem D (all graphs).** Under either rule, among any $N$ consecutive steps one raises the mean of some vertex. Hence the number of iterations is less than $N\,(N(m_c-1)+1)$.

*Proof.* For rule L, every $N$ consecutive steps create a closed walk, and a creating step raises the sum of the means on the new closed walk (Zhong and Ye, (6.12)). For rule C, a gain step raises every switched vertex's mean, and so does a bias step that creates a closed walk, by Lemma A. At most $N-1$ consecutive bias steps create nothing, by Theorem B. Each vertex's mean rises at most $m_c-1$ times, so at most $N(m_c-1)$ steps raise a mean. $\square$

The constant is $N$ for both rules. For rule C a bound of $2N-1$ steps follows from Theorem B alone, and Lemma A improves it to $N$, because gain steps always raise a mean. The checker confirms on every run that no $N$ consecutive steps leave all means unchanged.

**Corollary E (few weights).** If the weights take $d$ distinct values, a simple cycle's mean is $\sum_ic_iv_i/k$ with counts $c_i\ge0$ summing to $k\le N$. Hence $m_c\le\binom{N+d}{d}=O(N^d)$ for fixed $d$. Howard's algorithm then takes $O(N^{d+1})$ iterations on strongly connected graphs, by Theorem C, and $O(N^{d+2})$ in general, by Theorem D, under either rule.

**Corollary F.** A family on which either rule needs $e^{cN}$ iterations uses $\Omega(N/\log N)$ distinct weights. Indeed Theorem D and Corollary E give $e^{cN}<N^2\binom{N+d}{d}\le N^2(2N)^d$ for $d\le N$. Theorem G gives such a family for rule C, with $26d+4$ distinct weights on $55d$ vertices. The Zhong–Ye family uses $26d+4$ distinct weights on $44d$ vertices. Both use $\Theta(N)$.

**Proposition N (normalization).** If every policy of a run has closed walks with pairwise distinct means, the run does not depend on the normalization of the bias.

*Proof.* Two normalizations differ by a constant on each *basin*, the set of vertices that reach a given closed walk of the policy. Every comparison either rule makes involves appraisals of targets of equal mean, possibly together with the current bias of a vertex of that same mean. When the closed walks have distinct means, vertices of equal mean lie in one basin, so each comparison is shifted by the same constant on both sides. The rules then choose the same policy, the means do not depend on the normalization, and induction gives the claim. $\square$

The hypothesis matters. On the checker's random graphs, the normalization changed the run in 26 of the 251 runs where some policy had two closed walks of equal mean.

**Proposition E (evaluation above the current iterate).** Consider a step that keeps every mean and creates no closed walk. Let $B(y)_v=w(v,\pi_{t+1}(v))-\eta(v)+y_{\pi_{t+1}(v)}$ on $[-\infty,\infty]^V$, whose edge maps are translations along the reversed moves. With the inherited normalization, Howard's new bias is `Maths.StrategyIteration.lfpAbove` of $B$ at the old bias $x_t$, the value above the current iterate used by the library's strategy iteration.

*Proof.* Since means are kept, every chosen move goes to a target of the vertex's own mean, and its appraisal is at least $x_t(v)$. So $x_t\le B(x_t)$. On each closed walk of $\pi_{t+1}$, which is old, the new bias equals $x_t$. A fixed point $y\ge x_t$ of $B$ differs from $x_t$ by a nonnegative constant on each closed walk, because the weights minus the mean sum to $0$ around it. Along the trees, the recurrence is monotone, so $y$ dominates the new bias, and the new bias dominates $x_t$. The new bias is therefore the least fixed point of $B$ above the post-fixed point $x_t$, which is `Maths.StrategyIteration.isLeast_lfpAbove`. $\square$

**Bridge B2 (discounted problems).** In a deterministic discounted problem, a move $v\to t$ has reward $r>0$, the rewards being shifted if necessary, and the discount is $\gamma\in(0,1)$. A policy's value solves $V(v)=r+\gamma V(t)$. Howard's rule switches a vertex to the first move maximizing $r+\gamma V(t)$ when its own move does not attain the maximum. Reverse every move into an edge $t\to v$ with the edge map $y\mapsto\gamma y+r$ on $[0,\infty]$, and take lower data $0$. Then Howard's run from any start policy is `Maths.Transport.maxStrategyIterate` with Howard's rule as the improvement rule.

*Proof.* Every option's value is at least $r>0$, above the lower data $0$, so a strategy of the maximizer that is tight at some family chooses a move at every vertex, every vertex having one. The strategies of the run, the start policy and then strategies tight at the current iterate, are therefore policies. The start $(\pi_0,V_{\pi_0})$ is a post-fixed point of the Bellman operator below its least fixed point, since $B_{\pi_0}\le B$. Howard's rule is tight at the current iterate. On each closed walk of a policy the holonomy is $y\mapsto\gamma^ky+c$ with $c>0$, whose fixed points are one finite point and $\infty$. The current iterate is post-fixed for the new strategy operator, so it lies below the finite point, and the value above it is the finite fixed point, which is $V_{\pi_{t+1}}$. $\square$

These transports satisfy every hypothesis of [`IsConcaveOnFinite.maxStrategyIterate_eq_leastLaxMajorant`](../../../Maths/Multitubes/MaxStrategyIteration.lean). The maps are affine, hence concave on finite values. Every closed walk's real holonomy is positive at $0$. The least lax majorant is finite since $\gamma<1$. The theorem bounds the run by the number of strategies, $\prod_v(1+\#\text{moves}(v))$, which is $3^N$ on the Zhong–Ye discounted instances with two moves per vertex. If Zhong and Ye's Theorem 2.1 holds, Howard's run there takes $\exp(\Omega(N))$ steps. The bound by the number of strategies then cannot be replaced by any polynomial in $N$ under these hypotheses. The checker's `--discounted` option builds the discounted instance for $d=3$, with $363$ vertices. It confirms their Lemma 3.1, under which policy $\pi[b]$ appears after $5\sum_i2^ib_i$ iterations, with $42\ge5(2^d-2)$ iterations in all. It also reruns the whole run through the least-fixed-point evaluation of [`max_coupled_networks.py`](../../RiccatiFiltering/algorithms/max_coupled_networks.py) and gets every policy and the final values exactly. Lemma 3.1 has also been confirmed for $d=4,5,6$ by runs of up to fifteen minutes that the checker does not repeat. The small iteration counts reported in the [Möbius network notes](../../RiccatiFiltering/algorithms/max-coupled-networks.md) are therefore observations, not worst-case guarantees. Their solver starts from the all-floor policy, and no lower bound is claimed for that start.

**Why the holonomy theory gives no polynomial bound.** Holonomy generation and Kleene domination bound the number of steps between closed-walk creations, as in Theorems B and D. The exponential behaviour of the Zhong–Ye family and of the run of Theorem G lies in the length of the chain of created closed walks, each with a strictly larger mean than the last. No statement about one closed walk at a time bounds that chain.

## Run the checks

```sh
python3 howard_iterations.py                         # the two-event network, then the families
python3 howard_iterations.py --family gated --size 5 --rule ccgmq --sub first --norm ccgmqwalk
python3 howard_iterations_check.py                   # about 35 s
python3 howard_iterations_check.py --quick           # about 13 s
python3 howard_iterations_check.py --large           # adds d = 7, 8 and gated d = 6..8, about 3 min
python3 howard_iterations_check.py --discounted      # adds the discounted family and bridge B2
python3 howard_gated_proof_check.py                  # the proof of Theorem G, d = 2..6, under a minute
python3 howard_gated_proof_check.py --large          # adds d = 7, 8, a few minutes more
python3 howard_gated_proof_check.py --verbose 3      # one size, with every margin and the final phase
```

A graph can also be given as JSON, `{"moves": [[[target, weight], ...], ...], "policy": [...]}`, through `--input`. Weights are integers or rational strings. [Implementation](howard_iterations.py), [checker](howard_iterations_check.py). The checker uses exact rationals throughout. Besides the families, it runs both rules under three normalizations on 600 random graphs with up to 8 vertices and on every $3\times3$ matrix with entries in $\{0,1\}$ from every start policy, and checks the following.

- Theorems B, C and D.
- That gain steps never create closed walks.
- The monotonicity of means and biases.
- Termination at the optimal means, compared with Karp's algorithm.
- Proposition N.

One run with `--discounted` printed:

```text
Asadi-Chatterjee-de Raaij, n = 2..15 (1.6 s): improvements [5, 11, 18, 26, 35, 45, 56, 68, 81, 95, 110, 126, 143, 161] = (n^2 + 7n - 8)/2, so (n^2 + 7n - 6)/2 policies including the first.
Zhong-Ye, d = 1..6 (12.2 s): Lemma 5.2 holds; rule lex takes [13, 27, 51, 99, 195, 387] improvements, with no tie and no vertex optimal before 6*2^d - 6; CCGMQ takes [14, 27, 51, 99, 195, 388] with the best-bias choice and [12, 9, 9, 9, 9, 9] with the first index.
Gated family, d = 1..5 (13.5 s): every admissible CCGMQ run is forced and takes [14, 27, 51, 99, 195] improvements; rule lex and the max-plus matrix agree.
Random graphs (7.2 s): Theorems B, C and D and monotonicity hold on 1200 runs and on all 27648 runs over 3 x 3 matrices with entries 0, 1; Proposition N holds, and normalizations changed the run in 26 of the 251 runs with equal closed-walk means in some policy.
Discounted Zhong-Ye, d = 3, 363 vertices (26.1 s): Lemma 3.1 holds, 42 iterations >= 5(2^d - 2); the least-fixed-point evaluation of max_coupled_networks.py reproduces every policy and the final values.
```

The [proof checker](howard_gated_proof_check.py) is separate. Where the checker above confirms that the gated run is forced and counts it, the proof checker confirms the proof of Theorem G and Corollaries G1 and G2, claim by claim, as listed under Verification. It keeps the policy, means, biases and closed walks of every step of the CCGMQ run, compares them with every identity, inequality and policy shape that the proof asserts, and prints the smallest margins met. It prints every discrepancy with its step, size and values, and then exits with status 1. Its last check plants a wrong claim and requires it to be reported. One run with `--large` printed the same lines for $d=2,\dots,6$ as the default run below, and passed for $d=7,8$ as well. The default run printed:

```text
d = 2 (0.5 s): 27 improvements, 6447 checks, 0 discrepancies; the matrix run takes 27; means stay below 1/(6d) up to H = 21 and all reach rho/2 first at 25.
  margins: P_k >= 7.792, Z growth >= 63.75 (B) and 64.19 (A), |carry| >= 7.375, exit appraisal <= -574.75, internal weight <= 32.38, closed-lap gate gap >= 0.1667; open-lap gate equalities: n = 0, i = 1, lane 1, j = 0,1,2,3,4, kept at the first action.
d = 3 (1.9 s): 51 improvements, 16217 checks, 0 discrepancies; the matrix run takes 51; means stay below 1/(6d) up to H = 45 and all reach rho/2 first at 49.
  margins: P_k >= 7.819, Z growth >= 63.67 (B) and 64.06 (A), |carry| >= 7.188, exit appraisal <= -814.73, internal weight <= 48.19, closed-lap gate gap >= 0.07639; open-lap gate equalities: n = 0, i = 1, lane 1, j = 0,1,2,3,4, kept at the first action.
d = 4 (3.2 s): 99 improvements, 39207 checks, 0 discrepancies; the matrix run takes 99; means stay below 1/(6d) up to H = 93 and all reach rho/2 first at 97.
  margins: P_k >= 7.849, Z growth >= 63.62 (B) and 64.02 (A), |carry| >= 7.094, exit appraisal <= -1054.7, internal weight <= 64.09, closed-lap gate gap >= 0.03646; open-lap gate equalities: n = 0, i = 1, lane 1, j = 0,1,2,3,4, kept at the first action.
d = 5 (7.2 s): 195 improvements, 92981 checks, 0 discrepancies; the matrix run takes 195; means stay below 1/(6d) up to H = 189 and all reach rho/2 first at 193.
  margins: P_k >= 7.873, Z growth >= 63.6 (B) and 64.01 (A), |carry| >= 7.047, exit appraisal <= -1294.7, internal weight <= 80.05, closed-lap gate gap >= 0.01771; open-lap gate equalities: n = 0, i = 1, lane 1, j = 0,1,2,3,4, kept at the first action.
d = 6 (11.7 s): 387 improvements, 217011 checks, 0 discrepancies; the matrix run takes 387; means stay below 1/(6d) up to H = 381 and all reach rho/2 first at 385.
  margins: P_k >= 7.891, Z growth >= 63.58 (B) and 64 (A), |carry| >= 7.023, exit appraisal <= -1534.7, internal weight <= 96.02, closed-lap gate gap >= 0.008681; open-lap gate equalities: n = 0, i = 1, lane 1, j = 0,1,2,3,4, kept at the first action.
Weights Q(w + 256d) + 1 with Q = d*2^(d+1), d = 5 (2.9 s): positive integers from 1 to 414724 (19 bits); the policy sequence is identical.
Normalizations ccgmqwalk, first0, inherit (24.7 s): the same policy sequence for d = [2, 3, 4, 5, 6].
Planted wrong claim (closing advantage with m = 6d when building B), d = 2: reported 4 times, first: d=2 n=0 t=1: closing advantage 3/8 != m(mu' - mu)
All 371868 checks passed in 52.4 s.
```

## Related work

- **Algorithms.** Howard introduced policy iteration (1960). CCGMQ specialized it to max-plus spectral problems and conjectured that "the worst case value of the number of iterations $N_H$ is polynomial in $E$". Theorem G refutes this conjecture. Hansen's thesis (2012, Conjecture 6.1.1) conjectures at most $M$ iterations on deterministic problems with $M$ moves. Hansen and Zwick (2010) attain $M-N+1$ iterations with exponentially large weights. Friedmann (2009) proved exponential lower bounds for strategy improvement on parity games.
- **Lower bounds.** Asadi, Chatterjee and de Raaij (UAI 2025, [arXiv:2506.12254](https://arxiv.org/abs/2506.12254)) give the quadratic family above. Zhong and Ye (preprint, arXiv:2609.40147) claim the exponential bounds above, and also that Dantzig's single-switch rule is strongly polynomial on deterministic average-reward problems (their Theorem 6.1). They also prove a bound of $O(N^32^b)$ for rule L with nonnegative integer weights below $2^b$ (Theorem 6.2). Their proof of Theorem 6.2 contains the bound of $N-1$ steps without creation for rule L. Theorem G uses their two-ring counter, but it differs from their result in three ways. It concerns rule C, while their family is built for rule L, the lexicographic rule. Its instances add a private gate at each crossing of the first ring, because on their family a gain step of rule C may choose between two crossings and the run depends on that choice. And its proof, by Codex, is written out in full above and checked step by step, while theirs is in a preprint not verified here.
- **The problems, not the rule.** OpenAI's 2026 preprints (a lead in [PRIOR_ART.md](../../../PRIOR_ART.md), proofs not verified here) claim strongly polynomial algorithms for linear programming and for turn-based mean-payoff and discounted games, and disprove the polynomial Hirsch conjecture, so that no pivot rule walking along polytope edges is polynomial in general. The lower bounds here concern Howard's rules, not the problems. Howard's rule also switches many moves at once, so it is not an edge walk, and the polytope result does not bear on it directly.
- **This note.** Theorems B, C and D, Corollaries E and F, Propositions N and E, bridge B2, the gated family, Theorem G and Corollaries G1 and G2 are unreferenced in the sources checked.

## Formalization

Strategy iteration with evaluation above the current iterate, and its termination within the number of strategies for concave networks, are formalized in [`MaxStrategyIteration`](../../../Maths/Multitubes/MaxStrategyIteration.lean) (`Maths.Transport.maxStrategyIterate`, `Maths.Transport.IsConcaveOnFinite.maxStrategyIterate_eq_leastLaxMajorant`) and [`StrategyIteration`](../../../Maths/Recursion/StrategyIteration.lean) (`Maths.StrategyIteration.lfpAbove`). The structural results for rule C are formalized for every admissible run. Policies are positional strategies, mean–bias pairs, appraisals and steps are defined as relations that admit every choice the rule allows, and a run inherits the bias on every closed walk a step keeps ([`Maths.HowardIteration.IsMeanBias`, `Maths.HowardIteration.appraisal`, `Maths.HowardIteration.IsMeanStep`, `Maths.HowardIteration.IsBiasStep`, `Maths.HowardIteration.CreatesClosedWalk`, `Maths.HowardIteration.InheritsBias`, `Maths.HowardIteration.IsRun`](../../../Maths/Multitubes/MaxAffine/HowardIteration.lean)). A normalization that keeps the bias at one vertex of each kept closed walk gives that inheritance, and the three normalizations of the Setting do ([`Maths.HowardIteration.inheritsBias_of_exists`](../../../Maths/Multitubes/MaxAffine/HowardIteration.lean)). Lemma A is formalized ([`Maths.HowardIteration.IsMeanStep.not_createsClosedWalk`, `Maths.HowardIteration.IsMeanStep.mean_lt_of_ne`, `Maths.HowardIteration.IsBiasStep.mean_eq_of_not_reachesCreatedClosedWalk`, `Maths.HowardIteration.IsBiasStep.mean_lt_of_reachesCreatedClosedWalk`, `Maths.HowardIteration.IsStep.mean_le`](../../../Maths/Multitubes/MaxAffine/HowardIteration.lean)). So are Proposition E, and through it the monotonicity of the bias for rule C ([`Maths.HowardIteration.biasOperator`, `Maths.HowardIteration.IsBiasStep.coe_bias_eq_lfpAbove`, `Maths.HowardIteration.IsBiasStep.bias_le`, `Maths.HowardIteration.IsBiasStep.appraisal_le_bias`](../../../Maths/Multitubes/MaxAffine/HowardIteration.lean)), and Proposition N ([`Maths.HowardIteration.isStep_iff_of_hasDistinctCycleMeans`, `Maths.HowardIteration.IsRun.of_hasDistinctCycleMeans`](../../../Maths/Multitubes/MaxAffine/HowardIteration.lean)). Theorems B, C and D and Corollaries E and F are formalized for rule C ([`Maths.HowardIteration.IsRun.length_le_of_not_createsClosedWalk`, `Maths.HowardIteration.IsRun.exists_forall_mean_lt`, `Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul_ncard`, `Maths.HowardIteration.IsRun.exists_mean_lt`, `Maths.HowardIteration.IsRun.lt_card_mul_ncard`, `Maths.HowardIteration.ncard_cycleMeans_le`, `Maths.HowardIteration.IsRun.lt_card_mul_choose`, `Maths.HowardIteration.IsRun.lt_two_mul_card_sub_one_mul_choose`, `Maths.HowardIteration.IsRun.lt_card_sq_mul_pow`](../../../Maths/Multitubes/MaxAffine/HowardBounds.lean)). These bounds count the means of the closed walks reached by plays of policies ([`Maths.HowardIteration.cycleMeans`](../../../Maths/Multitubes/MaxAffine/HowardBounds.lean)). Each is the mean of a simple cycle, so the bounds imply those stated with $m_c$, and that the two counts are equal is not formalized. Bridge B2 is formalized for every improvement rule tight at the current iterate. Howard's switch to the first maximizing move is one such rule and is not defined separately. A tight strategy chooses a move at every vertex, every iterate whose strategy is a policy is that policy's discounted value, and the run reaches the least lax majorant within the number of strategies ([`Maths.Transport.IsTightMaxStrategy.ne_none_of_reverseAffine`, `Maths.Transport.maxStrategyIterate_reverseAffine_succ_eq_playValue`, `Maths.Transport.maxStrategyIterate_reverseAffine_eq_leastLaxMajorant`](../../../Maths/Multitubes/DiscountedStrategyIteration.lean)). Rule L is not formalized, since its halves of Theorems B, C and D rest on Zhong and Ye's lemmas. Neither are the families, nor Theorem G and Corollaries G1 and G2. Their proofs are written out above, and the checker verifies each intermediate claim in exact arithmetic for $2\le d\le8$, but they are not yet in Lean. Corollary G1 uses the formalized monotonicity of the means, `Maths.HowardIteration.IsStep.mean_le`.
