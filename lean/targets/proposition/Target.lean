import Mathlib

/-!
Russo's odd-size extremal Heap sweeps

Proposition for arXiv:2611.22780v1, Section 10, item 2, final clause.
Positions are zero-based. States send initial items to current positions.
-/

/-- A row indexed by its top position gives the physical swap partners in order. -/
abbrev RussoOddSchedule (n : ℕ) := ℕ → List (Fin n)

def RussoOddLegal {n : ℕ} (s : RussoOddSchedule n) : Prop :=
  ∀ top : Fin n, 0 < top.val →
    (s top.val).length = top.val ∧ ∀ p ∈ s top.val, p.val < top.val

/-- The swaps in one recursive call on positions zero through the given top. -/
def russoOddSwapWord {n : ℕ} (s : RussoOddSchedule n) : ℕ → List (Fin n × Fin n)
  | 0 => []
  | k + 1 =>
      if h : k + 1 < n then
        let lower := russoOddSwapWord s k
        lower ++ (s (k + 1)).flatMap (fun p => (p, ⟨k + 1, h⟩) :: lower)
      else []

def russoOddPerformSwap {n : ℕ} (state : Equiv.Perm (Fin n)) (pq : Fin n × Fin n) :
    Equiv.Perm (Fin n) :=
  state.trans (Equiv.swap pq.1 pq.2)

def russoOddScanStates {n : ℕ} :
    Equiv.Perm (Fin n) → List (Fin n × Fin n) → List (Equiv.Perm (Fin n))
  | state, [] => [state]
  | state, pq :: rest => state :: russoOddScanStates (russoOddPerformSwap state pq) rest

def russoOddArrays {n : ℕ} (s : RussoOddSchedule n) (top : ℕ) : List (Equiv.Perm (Fin n)) :=
  (russoOddScanStates (Equiv.refl (Fin n)) (russoOddSwapWord s top)).map (fun state => state.symm)

def russoOddNet {n : ℕ} (s : RussoOddSchedule n) (top : ℕ) : Equiv.Perm (Fin n) :=
  (russoOddSwapWord s top).foldl russoOddPerformSwap (Equiv.refl (Fin n))

def russoOddBlockStarts {n : ℕ} (lower : Equiv.Perm (Fin n)) (top : Fin n) :
    Equiv.Perm (Fin n) → List (Fin n) → List (Equiv.Perm (Fin n))
  | state, [] => [state]
  | state, p :: rest =>
      state :: russoOddBlockStarts lower top (russoOddPerformSwap (state.trans lower) (p, top)) rest

/-- Parked items include the initial item at the top position. -/
def russoOddParking {n : ℕ} (s : RussoOddSchedule n) (top : Fin n) : List ℕ :=
  (russoOddBlockStarts (russoOddNet s (top.val - 1)) top (Equiv.refl (Fin n)) (s top.val)).map
    (fun state => (state.symm top).val)

def russoOddExtremalArrayValue (size x : ℕ) : ℕ :=
  if size % 4 = 0 ∨ size % 4 = 1 then
    if x = size - 2 then 0 else if x = size - 1 then 1 else size - 1 - x
  else
    size - 1 - x

def russoOddQuotientValue (n x : ℕ) : ℕ :=
  if n % 4 = 3 then
    if x = 0 then n - 1 else x - 1
  else
    if x = 0 then 1 else if x = 1 then n - 1 else if x = 2 then 0 else x - 1

/-- Definition 3 in zero-based numbering. -/
def russoOddCyclicPartners (top : ℕ) : List ℕ :=
  (List.range top).map fun i =>
    if top ≤ 1 ∨ (top + 1) % 2 = 1 then 0
    else if i = 0 then top - 1 else if i + 1 = top then 0 else i

/-- Definition 22's penultimate parking row for an even size at least four. -/
def russoOddEvenPenultimateParking (size : ℕ) : List ℕ :=
  (size - 2) ::
    (if size % 4 = 0 then List.range (size - 2)
     else
       let half := (size - 2) / 2
       List.range half ++ (List.range half).map (fun i => size - 3 - i))

def RussoOddSingleSwapSweep {n : ℕ} (out : List (Equiv.Perm (Fin n))) : Prop :=
  out.head? = some (Equiv.refl (Fin n)) ∧
  out.length = n.factorial ∧ out.Nodup ∧ (∀ a : Equiv.Perm (Fin n), a ∈ out) ∧
  ∀ i : ℕ, i + 1 < out.length →
    ∃ a b : Equiv.Perm (Fin n), ∃ p q : Fin n,
      p ≠ q ∧ out[i]? = some a ∧ out[i + 1]? = some b ∧
      b = (Equiv.swap p q).trans a

def RussoOddLexLE {n : ℕ} (a b : Equiv.Perm (Fin n)) : Prop :=
  a = b ∨
    ∃ i : Fin n, (∀ j : Fin n, j.val < i.val → a j = b j) ∧ (a i).val < (b i).val

/-- Source reachability with an explicit parking order and physical top partners. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n), n % 2 = 1 →
    let top : Fin n := ⟨n - 1, by omega⟩
    ∃ s : RussoOddSchedule n, ∃ final : Equiv.Perm (Fin n),
      let out := russoOddArrays s top.val
      let lower := russoOddNet s (n - 2)
      let quotient := final.symm.trans (lower.symm ^ n)
      RussoOddLegal s ∧
      (∀ k : ℕ, 1 ≤ k → k + 4 ≤ n → (s k).map Fin.val = russoOddCyclicPartners k) ∧
      (∀ h : 5 ≤ n, russoOddParking s ⟨n - 3, by omega⟩ = russoOddEvenPenultimateParking (n - 1)) ∧
      (∀ x : Fin n, (lower.symm x).val =
        if x.val = top.val then x.val else russoOddExtremalArrayValue (n - 1) x.val) ∧
      (∀ h : 5 ≤ n,
        let evenTop : Fin n := ⟨n - 2, by omega⟩
        let evenQuotient := lower.trans ((russoOddNet s (n - 3)).symm ^ (n - 1))
        russoOddParking s evenTop =
          (List.range (n - 1)).map (fun i => ((evenQuotient ^ i) evenTop).val)) ∧
      (∀ x : Fin n, (quotient x).val = russoOddQuotientValue n x.val) ∧
      russoOddParking s top = (List.range n).map (russoOddExtremalArrayValue n) ∧
      (∀ i : Fin n, 0 < i.val →
        (s top.val)[i.val - 1]? = some ((lower ^ i.val) (final i))) ∧
      RussoOddSingleSwapSweep out ∧
      (∀ i : ℕ, i + 1 < out.length →
        ∃ a b : Equiv.Perm (Fin n), ∃ p q : Fin n,
          out[i]? = some a ∧ out[i + 1]? = some b ∧
          (russoOddSwapWord s top.val)[i]? = some (p, q) ∧ p.val < q.val ∧
          b = (Equiv.swap p q).trans a) ∧
      out.getLast? = some final ∧
      (russoOddNet s top.val).symm = final ∧
      (∀ x : Fin n, (final x).val = russoOddExtremalArrayValue n x.val) ∧
      ∀ other : List (Equiv.Perm (Fin n)), ∀ last : Equiv.Perm (Fin n),
        RussoOddSingleSwapSweep other → other.getLast? = some last → RussoOddLexLE last final
