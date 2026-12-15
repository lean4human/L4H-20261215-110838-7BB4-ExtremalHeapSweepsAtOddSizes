# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Extremal Heap-type permutation sweeps at odd sizes

## Original statement

    Russo’s final clause reads “whether other lower levels make the largest attainable arrangement reachable for odd n is open.” Here the lower-level schedules may be chosen for each size.
    
    Prove that for every odd $n\ge3$ there is a fixed schedule at each level for which $\mathrm{HEAP}(n)$, started at $[1,2,\ldots,n]$, emits each of the $n!$ permutations exactly once, consecutive outputs differ by one position swap, and the array below is both the last output and the final array. Prove that this is the lexicographically greatest endpoint among all enumerations that start at the identity, emit each permutation exactly once and make one position swap between consecutive outputs.
    
    $a_n^*=[n,n-1,\ldots,2,1]$ if $n\equiv3\pmod4$, and $a_n^*=[n,n-1,\ldots,3,1,2]$ if $n\equiv1\pmod4$.
    
    For each such $n$, require the same witness family to satisfy all of the following conditions.
    
    1. Put $r=n-1$. At $r=2$ use the unique swap. At $r\ge4$ use Russo’s Definition 22 for the even lower sweep. Use Definition 3 at levels $2,\ldots,r-2$. At level $r-1$, after the initial item $r-1$, require parking order $(1,\ldots,r-2)$ when $r\equiv0\pmod4$ and $(1,\ldots,m,2m,2m-1,\ldots,m+1)$ when $r\equiv2\pmod4$, where $m=(r-2)/2$. The actual lower net $U$ at the odd top fixes $n$ and satisfies $U|_{[r]}=T_r$.
    2. For $r\ge4$, let $V$ be the actual net at level $r-1$, extended to fix $r$. The parking list at the even top has item $(V^{-r}T_r)^i(r)$ at index $i$ for each $0\le i<r$, in both even residue classes.
    3. Show that $Z=U^{-n}T_n$ is $(1\ n\ n-1\ \cdots\ 2)$ when $n\equiv3\pmod4$ and $(1\ 2\ n\ n-1\ \cdots\ 3)$ when $n\equiv1\pmod4$. Reading from $n$ gives the parking lists including the initial block as $(n,n-1,\ldots,2,1)$ and $(n,n-1,\ldots,3,1,2)$. Thus $e_i=a_n^*(i+1)$ for $0\le i<n$.
    4. For every $1\le i<n$, the physical partner at the odd top is $s_n(i)=U^i(e_i)$. The swap exchanges positions $s_n(i)$ and $n$. For every pair of consecutive outputs, the recorded swap at that step is a pair of positions $(p,q)$ with $p<q$ and transforms the earlier array into the later one.

## Source or original work

    Luís M. S. Russo, Heap-type permutation generation with a prescribed final arrangement, arXiv:2611.22780v1 (2026). §10, Limitations and open questions, item 2, final clause (printed p. 20). See also Remark 25.3 (printed p. 18).

## Definitions and assumptions

    Use positions and initial item labels $[k]=\{1,\ldots,k\}$. A state maps each initial item to its current position and the array is its inverse. The composition $FG$ applies $G$ first. Write $T_k=(a_k^*)^{-1}$. At even sizes, $a_k^*$ is reversal when $k\equiv2\pmod4$ and reversal with its last two entries exchanged when $k\equiv0\pmod4$.
    
    Each level $k\ge2$ has a fixed list of $k-1$ physical partners in $[k-1]$. A call runs $\mathrm{HEAP}(k-1)$, then for each partner in order swaps it with position $k$ and runs $\mathrm{HEAP}(k-1)$ again. $\mathrm{HEAP}(1)$ emits the current full array. The same list is reused in every call at its level.
    
    At level $k$, let $C$ be the net state of one full call at the level below, extended to fix $k$. The parked item $e_i$ is the initial item at position $k$ at the start of block $i$, with blocks numbered from zero and $e_0=k$. A valid schedule gives distinct parked items.
    
    In Definition 3 the size-two row is $(1)$ and each row at an odd level $k$ consists of $k-1$ copies of $1$. At even levels $k\ge4$ the row is $(k-1,2,3,\ldots,k-2,1)$. Parking lists for the witness are measured from the identity at the indicated level. At size one the base call emits the sole array.
