/-!
# The Adrian Structure, Paper 01 — Champions, capacity and the lifeboat
## A Lean 4 formalisation of the definitions of 9 December 2025

Source: Roberto Adrian, *The Adrian Structure — A Heuristic Framework for
Discrete Transition Points*, 9 December 2025, DOI 10.5281/zenodo.17870814.

Everything below is Lean 4 core only (`Nat`, `List`): no Mathlib, no `sorry`,
no `native_decide`. Section numbers refer to the paper.

What is formalised, and what is not.
* Formalised: the four Champion rules the paper uses (Def. 2.1 / 2.2, §5.3,
  §5.4–5.5, §5.6 / §5.8), the worked example of §2.2, the capacity rule of
  §10.1, the lifeboat of §11 with Definition 11.1, the shell table of §5.9,
  the matrix of §3.4, the mapping spaces of §3.2–3.3, and the arithmetic of
  Remark 5.1.
* Not formalised, and not claimed: anything involving real numbers, limits,
  the zeta function, the Mellin transform, quantum models, or the empirical
  PubChem data. Those parts of the paper are heuristic by the author's own
  statement and stay outside this file.
-/

namespace Adrian

/-! ## 1. Champions — Definitions 2.1, 2.2, §5.3, §5.4/5.5, §5.6/§5.8

A sequence is a function `Nat → Nat` read from index 1, exactly as the paper
writes `a₁, a₂, a₃, …`. Index 0 is never consulted by any definition. -/

/-- A sequence of natural numbers, indexed from 1. -/
abbrev Seq := Nat → Nat

/-- **Definition 2.1 (Champion).** An index `n ≥ 1` is a Champion if
`aₙ > aₖ` for all `1 ≤ k < n`. -/
def IsChampion (a : Seq) (n : Nat) : Prop :=
  1 ≤ n ∧ ∀ k, k < n → 1 ≤ k → a k < a n

/-- `prefixMax a n = max {a₁, …, aₙ}`, with `prefixMax a 0 = 0`. -/
def prefixMax (a : Seq) : Nat → Nat
  | 0 => 0
  | n + 1 => max (prefixMax a n) (a (n + 1))

/-- **Definition 2.2 (Arithmetic Champion).** `aₙ > max {a₁, …, aₙ₋₁}`. -/
def IsArithChampion (a : Seq) (n : Nat) : Prop :=
  1 ≤ n ∧ prefixMax a (n - 1) < a n

/-- **§5.3 (Champion of the radius curve).** A record maximum **and** the
succeeding value is lower. The paper's example: helium is a record but is
followed by a further rise, so it is not a Champion under this rule. -/
def IsBreakChampion (a : Seq) (n : Nat) : Prop :=
  IsChampion a n ∧ a (n + 1) < a n

/-- **§5.4 / §5.5 (Minima-Champion, local).** `E(Z) < E(Z−1)` and
`E(Z) < E(Z+1)`, for `Z ≥ 2`. -/
def IsLocalMinChampion (a : Seq) (n : Nat) : Prop :=
  2 ≤ n ∧ a n < a (n - 1) ∧ a n < a (n + 1)

/-- **§5.6 / §5.8 (Anti-Champion, record minimum).**
`A(Z) < min {A(1), …, A(Z−1)}`. -/
def IsAntiChampion (a : Seq) (n : Nat) : Prop :=
  1 ≤ n ∧ ∀ k, k < n → 1 ≤ k → a n < a k

/-- The five rules are decidable, so finite instances can be checked by
`decide`. -/
instance (a : Seq) (n : Nat) : Decidable (IsChampion a n) :=
  inferInstanceAs (Decidable (1 ≤ n ∧ ∀ k, k < n → 1 ≤ k → a k < a n))
instance (a : Seq) (n : Nat) : Decidable (IsArithChampion a n) :=
  inferInstanceAs (Decidable (1 ≤ n ∧ prefixMax a (n - 1) < a n))
instance (a : Seq) (n : Nat) : Decidable (IsBreakChampion a n) :=
  inferInstanceAs (Decidable (IsChampion a n ∧ a (n + 1) < a n))
instance (a : Seq) (n : Nat) : Decidable (IsLocalMinChampion a n) :=
  inferInstanceAs (Decidable (2 ≤ n ∧ a n < a (n - 1) ∧ a n < a (n + 1)))
instance (a : Seq) (n : Nat) : Decidable (IsAntiChampion a n) :=
  inferInstanceAs (Decidable (1 ≤ n ∧ ∀ k, k < n → 1 ≤ k → a n < a k))

/-! ### 1.1 General facts about Definition 2.1 -/

/-- Index 1 is always a Champion: the condition is empty. -/
theorem champion_one (a : Seq) : IsChampion a 1 := by
  refine ⟨Nat.le_refl 1, ?_⟩
  intro k hk h1
  omega

/-- Champion values increase along the Champion indices: records only go up. -/
theorem champion_values_increase {a : Seq} {m n : Nat}
    (hm : IsChampion a m) (hn : IsChampion a n) (hmn : m < n) : a m < a n :=
  hn.2 m hmn hm.1

theorem le_prefixMax {a : Seq} {k n : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) :
    a k ≤ prefixMax a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [prefixMax]
    rcases Nat.lt_or_eq_of_le hkn with h | h
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
    · subst h; exact Nat.le_max_right _ _

theorem prefixMax_lt {a : Seq} {n m : Nat}
    (h : ∀ k, 1 ≤ k → k ≤ n → a k < m) (hm : 0 < m) : prefixMax a n < m := by
  induction n with
  | zero => simpa [prefixMax] using hm
  | succ n ih =>
    simp only [prefixMax]
    have h1 : prefixMax a n < m := ih (fun k hk hkn => h k hk (by omega))
    have h2 : a (n + 1) < m := h (n + 1) (by omega) (Nat.le_refl _)
    exact Nat.max_lt.mpr ⟨h1, h2⟩

/-- **Definition 2.1 and Definition 2.2 agree for every `n ≥ 2`.**
(At `n = 1` Definition 2.2 compares with the maximum of an empty set, which
the paper does not define; Definition 2.1 is vacuous there, see
`champion_one`.) -/
theorem champion_iff_arith {a : Seq} {n : Nat} (hn : 2 ≤ n) :
    IsChampion a n ↔ IsArithChampion a n := by
  constructor
  · intro ⟨h1, h⟩
    refine ⟨h1, ?_⟩
    have hpos : 0 < a n := Nat.lt_of_le_of_lt (Nat.zero_le _) (h 1 (by omega) (Nat.le_refl 1))
    exact prefixMax_lt (fun k hk hkn => h k (by omega) hk) hpos
  · intro ⟨h1, h⟩
    refine ⟨h1, ?_⟩
    intro k hk hk1
    exact Nat.lt_of_le_of_lt (le_prefixMax hk1 (by omega)) h

/-! ### 1.2 Growth by successive records

§2.1: growth proceeds in spurts, each producing a record. The formal core of
that picture: a sequence that is unbounded has a Champion beyond every
index — records never stop. -/

/-- Below any `n`, a decidable property either has a witness or has none. -/
theorem witness_below {P : Nat → Prop} [DecidablePred P] (n : Nat) :
    (∃ m, m < n ∧ P m) ∨ (∀ m, m < n → ¬ P m) := by
  induction n with
  | zero => exact Or.inr (fun m hm => absurd hm (Nat.not_lt_zero m))
  | succ n ih =>
    rcases ih with ⟨m, hm, hPm⟩ | hnone
    · exact Or.inl ⟨m, Nat.lt_succ_of_lt hm, hPm⟩
    · by_cases hPn : P n
      · exact Or.inl ⟨n, Nat.lt_succ_self n, hPn⟩
      · refine Or.inr (fun m hm hPm => ?_)
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | h
        · exact hnone m h hPm
        · subst h; exact hPn hPm

/-- A least witness of a decidable property of `Nat`. -/
theorem exists_least {P : Nat → Prop} [DecidablePred P] (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases witness_below (P := P) n with ⟨m, hm, hPm⟩ | hmin
    · exact ih m hm hPm
    · exact ⟨n, hn, hmin⟩

/-- **Unbounded growth produces infinitely many Champions.** If the sequence
exceeds every bound, then beyond every index `N` there is a Champion. -/
theorem unbounded_champion_beyond {a : Seq}
    (hu : ∀ B, ∃ n, 1 ≤ n ∧ B < a n) (N : Nat) :
    ∃ n, N < n ∧ IsChampion a n := by
  obtain ⟨n, ⟨hn1, hnB⟩, hmin⟩ :=
    exists_least (P := fun n => 1 ≤ n ∧ prefixMax a N < a n) (hu (prefixMax a N))
  have hNn : N < n := by
    refine Nat.lt_of_not_le (fun hle => ?_)
    have : a n ≤ prefixMax a N := le_prefixMax hn1 hle
    omega
  refine ⟨n, hNn, hn1, ?_⟩
  intro k hk hk1
  by_cases hkN : k ≤ N
  · exact Nat.lt_of_le_of_lt (le_prefixMax hk1 hkN) hnB
  · have hnot := hmin k hk
    simp only [not_and, Nat.not_lt] at hnot
    exact Nat.lt_of_le_of_lt (hnot hk1) hnB

/-! ### 1.3 The additive universe has records but no breaks

§3.1: the additive universe `1, 2, 3, 4, …` "is smooth, continuous, and has
no inherent structural breaks". Under Definition 2.1 every index of a
strictly increasing sequence is a Champion; under the §5.3 rule (record
**and** subsequent drop) none is. This is the formal content of the helium
example on p. 16: the §5.3 rule is what separates a record from a break. -/

theorem lt_of_strictly_increasing {a : Seq}
    (hs : ∀ n, 1 ≤ n → a n < a (n + 1)) {k n : Nat} (hk : 1 ≤ k) (hkn : k < n) :
    a k < a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkn) with h | h
    · exact Nat.lt_trans (ih h) (hs n (by omega))
    · subst h; exact hs k hk

/-- In a strictly increasing sequence every index `n ≥ 1` is a Champion
(Definition 2.1). -/
theorem strictly_increasing_all_champions {a : Seq}
    (hs : ∀ n, 1 ≤ n → a n < a (n + 1)) (n : Nat) (hn : 1 ≤ n) :
    IsChampion a n :=
  ⟨hn, fun _k hk hk1 => lt_of_strictly_increasing hs hk1 hk⟩

/-- In a strictly increasing sequence no index is a Champion under the
§5.3 rule: there is never a drop after the record. -/
theorem strictly_increasing_no_break {a : Seq}
    (hs : ∀ n, 1 ≤ n → a n < a (n + 1)) (n : Nat) :
    ¬ IsBreakChampion a n := by
  intro ⟨⟨hn1, _⟩, hdrop⟩
  have := hs n hn1
  omega

/-- The additive universe `aₙ = n` of §3.1: all records, no breaks. -/
theorem additive_universe :
    (∀ n, 1 ≤ n → IsChampion (fun n => n) n) ∧
    (∀ n, ¬ IsBreakChampion (fun n => n) n) :=
  ⟨strictly_increasing_all_champions (fun n _ => Nat.lt_succ_self n),
   strictly_increasing_no_break (fun n _ => Nat.lt_succ_self n)⟩

/-! ### 1.4 The worked example of §2.2, checked by computation

`a₁ … a₇ = 79, 150, 205, 180, 303, 298, 136`; the paper states the Champions
are `n = 1, 2, 3, 5`. Entries outside 1…7 are 0 and are never used by the
statements below: rules that look at `aₙ₊₁` are evaluated for `n ≤ 6` only,
because the paper's sequence ends at `a₇`. -/

/-- The sequence of §2.2 (index 0 unused). -/
def ex22 : Seq := fun n => [0, 79, 150, 205, 180, 303, 298, 136].getD n 0

/-- **§2.2 reproduced:** the Champions of Definition 2.1 are exactly
`n = 1, 2, 3, 5`. -/
theorem ex22_champions :
    ∀ n, n ≤ 7 → 1 ≤ n →
      (IsChampion ex22 n ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5) := by
  decide

/-- The same under Definition 2.2 (for `n ≥ 2`, where the two agree). -/
theorem ex22_arith_champions :
    ∀ n, n ≤ 7 → 2 ≤ n →
      (IsArithChampion ex22 n ↔ n = 2 ∨ n = 3 ∨ n = 5) := by
  decide

/-- Under the §5.3 rule (record and subsequent drop) only `n = 3, 5` remain:
the records at 1 and 2 are followed by a further rise. -/
theorem ex22_break_champions :
    ∀ n, n ≤ 6 → 1 ≤ n → (IsBreakChampion ex22 n ↔ n = 3 ∨ n = 5) := by
  decide

/-- Under the §5.4/5.5 rule (local minimum) only `n = 4`. -/
theorem ex22_local_min :
    ∀ n, n ≤ 6 → 2 ≤ n → (IsLocalMinChampion ex22 n ↔ n = 4) := by
  decide

/-- Under the §5.6/§5.8 rule (record minimum) only `n = 1`. -/
theorem ex22_anti_champions :
    ∀ n, n ≤ 7 → 1 ≤ n → (IsAntiChampion ex22 n ↔ n = 1) := by
  decide

/-- **The four rules are four different notions.** On the paper's own
example they select four different index sets. (The paper applies them in
different sections; this records that they are not interchangeable.) -/
theorem four_rules_differ :
    IsChampion ex22 2 ∧ ¬ IsBreakChampion ex22 2 ∧
    IsLocalMinChampion ex22 4 ∧ ¬ IsChampion ex22 4 ∧
    IsAntiChampion ex22 1 ∧ ¬ IsAntiChampion ex22 4 := by
  decide

/-! ## 2. Capacity and the lifeboat — §10.1, §10.2, §10.5, §11 -/

/-- **§10.1.** `a + b = c` is realizable in a space of capacity `C`
iff `c ≤ C`. -/
def Realizable (C a b : Nat) : Prop := a + b ≤ C

instance (C a b : Nat) : Decidable (Realizable C a b) :=
  inferInstanceAs (Decidable (a + b ≤ C))

/-- Number of spaces of capacity `C ≥ 1` needed to hold `s` units:
`⌈s / C⌉`, computed as `(s + C − 1) / C`. -/
def spaces (s C : Nat) : Nat := (s + C - 1) / C

/-- **The lifeboat of §11.** One pair fits (`1 + 1 ≤ 2`); two pairs do not
(`2 + 2 ↛ 4` in one boat); with a second boat multiplication takes over:
two boats of capacity two carry four, `2 × 2 = 4`. -/
theorem lifeboat :
    Realizable 2 1 1 ∧ ¬ Realizable 2 2 2 ∧ spaces 4 2 = 2 ∧ 2 * 2 = 4 := by
  decide

/-- **§11, "addition is space-bound":** with `s ≥ 1` and `C ≥ 1`, the load
`s` stays in a single space iff `s ≤ C`. -/
theorem one_space_iff {s C : Nat} (hs : 1 ≤ s) (hC : 1 ≤ C) :
    spaces s C = 1 ↔ s ≤ C := by
  unfold spaces
  constructor
  · intro h
    have h2 : (s + C - 1) / C < 2 := by omega
    have := (Nat.div_lt_iff_lt_mul hC).mp h2
    omega
  · intro h
    have hlo : 1 ≤ (s + C - 1) / C := (Nat.le_div_iff_mul_le hC).mpr (by omega)
    have hhi : (s + C - 1) / C < 2 := (Nat.div_lt_iff_lt_mul hC).mpr (by omega)
    omega

/-- `k` full spaces of capacity `C` hold exactly `k·C`. -/
theorem spaces_full {k C : Nat} (hC : 1 ≤ C) : spaces (k * C) C = k := by
  unfold spaces
  have h1 : k * C + C - 1 = C * k + (C - 1) := by
    rw [Nat.mul_comm]; omega
  rw [h1, Nat.mul_add_div hC]
  have h2 : (C - 1) / C = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- **Definition 11.1 (Capacity Champion).** One unit beyond `k` full spaces
forces the `(k+1)`-st space: the additive index `k·C + 1` is where a new
dimension is activated. -/
theorem capacity_champion {k C : Nat} (hC : 1 ≤ C) :
    spaces (k * C + 1) C = k + 1 := by
  unfold spaces
  have h1 : k * C + 1 + C - 1 = C * (k + 1) + 0 := by
    rw [Nat.mul_add, Nat.mul_comm]; omega
  rw [h1, Nat.mul_add_div hC]
  have h2 : 0 / C = 0 := Nat.zero_div C
  omega

/-- **§10.5, the step function.** Between two activation points the number of
spaces is constant: for `1 ≤ j ≤ C` the load `k·C + j` needs `k + 1` spaces. -/
theorem plateau {k C j : Nat} (hC : 1 ≤ C) (hj1 : 1 ≤ j) (hjC : j ≤ C) :
    spaces (k * C + j) C = k + 1 := by
  unfold spaces
  have h1 : k * C + j + C - 1 = C * (k + 1) + (j - 1) := by
    rw [Nat.mul_add, Nat.mul_comm]; omega
  rw [h1, Nat.mul_add_div hC]
  have h2 : (j - 1) / C = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- **§10.2.** When the occupancy `B` equals the capacity `C` and a further
increment `Δ ≥ 1` arrives, the sum is no longer realizable in that space. -/
theorem full_space_rejects_increment {B C Δ : Nat} (hB : B = C) (hΔ : 1 ≤ Δ) :
    ¬ Realizable C B Δ := by
  unfold Realizable; omega

/-! ## 3. Electron shells as capacitive space — §5.9, §11 -/

/-- **§5.9.** Maximum number of electrons in shell `n`: `2n²`. -/
def shellCap (n : Nat) : Nat := 2 * n * n

/-- The table of §5.9 (shells K … Q). -/
theorem shell_table :
    [shellCap 1, shellCap 2, shellCap 3, shellCap 4, shellCap 5, shellCap 6, shellCap 7]
      = [2, 8, 18, 32, 50, 72, 98] := by
  decide

/-- The atomic numbers the paper lists as Champions of the radius curve
(§5.3, §7.5). -/
def radiusChampions : List Nat := [1, 3, 11, 19, 37, 55, 87]

/-- Noble gases: the closed-shell elements marked in §5.2. -/
def nobleGases : List Nat := [2, 10, 18, 36, 54, 86]

/-- Consecutive differences of a list. -/
def gaps : List Nat → List Nat
  | a :: b :: rest => (b - a) :: gaps (b :: rest)
  | _ => []

/-- **§11 table, "noble gas reached → start of new period":** each listed
Champion from lithium on is a noble gas plus one. -/
theorem champions_follow_noble_gases :
    nobleGases.map (· + 1) = radiusChampions.drop 1 := by
  decide

/-- **The distances between the listed Champions are shell capacities of
§5.9:** `2, 8, 8, 18, 18, 32 = 2·1², 2·2², 2·2², 2·3², 2·3², 2·4²`. -/
theorem champion_gaps_are_shell_capacities :
    gaps radiusChampions =
      [shellCap 1, shellCap 2, shellCap 2, shellCap 3, shellCap 3, shellCap 4] := by
  decide

/-! ## 4. Mapping spaces and the matrix — §3.2, §3.3, §3.4 -/

/-- **§3.2.** The mapping space of `p` is `{p, 2p, 3p, …}`; its `k`-th
element is `k·p`. -/
def mappingSpace (p k : Nat) : Nat := k * p

/-- **§3.2, "this space is infinite":** for every bound there is an element
of the mapping space above it. -/
theorem mappingSpace_unbounded {p : Nat} (hp : 1 ≤ p) (N : Nat) :
    ∃ k, 1 ≤ k ∧ N < mappingSpace p k := by
  refine ⟨N + 1, by omega, ?_⟩
  unfold mappingSpace
  calc N < N + 1 := Nat.lt_succ_self N
    _ = (N + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (N + 1) * p := Nat.mul_le_mul_left _ hp

/-- **§3.3.** A concrete measure of "penetration": the number of multiples of
`p` among `1, …, N`, which is `N / p`. -/
def penetration (p N : Nat) : Nat := N / p

/-- **§3.3, `Π(p_{n+1}) ≤ Π(p_n)`:** a larger generator never penetrates
more. (Strictness depends on `N`; see the instance below.) -/
theorem penetration_antitone {p q N : Nat} (hp : 1 ≤ p) (hpq : p ≤ q) :
    penetration q N ≤ penetration p N :=
  Nat.div_le_div_left hpq hp

/-- **§3.3 instance at `N = 100`:** `Π(2) > Π(3) > Π(5) > Π(7)`, namely
`50 > 33 > 20 > 14`. -/
theorem penetration_100 :
    penetration 2 100 = 50 ∧ penetration 3 100 = 33 ∧
    penetration 5 100 = 20 ∧ penetration 7 100 = 14 := by
  decide

/-- **§3.4, the matrix:** rows are the additive index `1…4`, columns the
primes `2, 3, 5, 7`, entries their products. -/
theorem matrix_34 :
    [1, 2, 3, 4].map (fun i => [2, 3, 5, 7].map (fun p => mappingSpace p i)) =
      [[2, 3, 5, 7], [4, 6, 10, 14], [6, 9, 15, 21], [8, 12, 20, 28]] := by
  decide

/-! ## 5. Remark 5.1 — the arithmetic part

The remark observes that `3, 11, 19, 37` are prime while `55 = 5 × 11` and
`87 = 3 × 29` are not. Only this arithmetic is formalised; the chemical
wording about stability is outside the scope of Lean.

`IsPrime` is the same definition as in the companion record
*The Adrian Structure is Downward Closed* (DOI 10.5281/zenodo.23649408),
so the two files speak the same language. -/

/-- Primality, defined from scratch (no Mathlib): `2 ≤ p` and every divisor
is `1` or `p`. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- A decidable reformulation: it suffices to look at divisors `d ≤ p`,
tested by `p % d = 0`. -/
theorem isPrime_iff_bounded (p : Nat) :
    IsPrime p ↔ 2 ≤ p ∧ ∀ d, d ≤ p → p % d = 0 → d = 1 ∨ d = p := by
  constructor
  · intro ⟨h2, h⟩
    exact ⟨h2, fun d _ hd => h d (Nat.dvd_of_mod_eq_zero hd)⟩
  · intro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    exact h d (Nat.le_of_dvd (by omega) hd) (Nat.mod_eq_zero_of_dvd hd)

theorem prime_3 : IsPrime 3 := (isPrime_iff_bounded 3).mpr (by decide)
theorem prime_11 : IsPrime 11 := (isPrime_iff_bounded 11).mpr (by decide)
theorem prime_19 : IsPrime 19 := (isPrime_iff_bounded 19).mpr (by decide)
theorem prime_37 : IsPrime 37 := (isPrime_iff_bounded 37).mpr (by decide)

theorem not_prime_55 : ¬ IsPrime 55 := by
  intro ⟨_, h⟩
  have := h 5 ⟨11, rfl⟩
  omega

theorem not_prime_87 : ¬ IsPrime 87 := by
  intro ⟨_, h⟩
  have := h 3 ⟨29, rfl⟩
  omega

/-- **Remark 5.1, arithmetic part, in one statement.** -/
theorem remark_5_1 :
    IsPrime 3 ∧ IsPrime 11 ∧ IsPrime 19 ∧ IsPrime 37 ∧
    55 = 5 * 11 ∧ 87 = 3 * 29 ∧ ¬ IsPrime 55 ∧ ¬ IsPrime 87 :=
  ⟨prime_3, prime_11, prime_19, prime_37, rfl, rfl, not_prime_55, not_prime_87⟩

end Adrian

/-! ## Axiom audit -/

#print axioms Adrian.champion_one
#print axioms Adrian.champion_values_increase
#print axioms Adrian.champion_iff_arith
#print axioms Adrian.witness_below
#print axioms Adrian.exists_least
#print axioms Adrian.unbounded_champion_beyond
#print axioms Adrian.strictly_increasing_all_champions
#print axioms Adrian.strictly_increasing_no_break
#print axioms Adrian.additive_universe
#print axioms Adrian.ex22_champions
#print axioms Adrian.ex22_arith_champions
#print axioms Adrian.ex22_break_champions
#print axioms Adrian.ex22_local_min
#print axioms Adrian.ex22_anti_champions
#print axioms Adrian.four_rules_differ
#print axioms Adrian.lifeboat
#print axioms Adrian.one_space_iff
#print axioms Adrian.spaces_full
#print axioms Adrian.capacity_champion
#print axioms Adrian.plateau
#print axioms Adrian.full_space_rejects_increment
#print axioms Adrian.shell_table
#print axioms Adrian.champions_follow_noble_gases
#print axioms Adrian.champion_gaps_are_shell_capacities
#print axioms Adrian.mappingSpace_unbounded
#print axioms Adrian.penetration_antitone
#print axioms Adrian.penetration_100
#print axioms Adrian.matrix_34
#print axioms Adrian.isPrime_iff_bounded
#print axioms Adrian.remark_5_1
