import AdrianChampions

/-!
# The Adrian Structure, Paper 02 — Axioms
## A Lean 4 formalisation, linked to Paper 01

Source: Roberto Adrian, *Adrian Structure: Axioms*, 24 December 2025,
DOI 10.5281/zenodo.18046081 (six pages, CC BY 4.0).

This file imports `AdrianChampions` — the formalisation of Paper 01
(*A Heuristic Framework for Discrete Transition Points*, 9 December 2025,
DOI 10.5281/zenodo.17870814) — verbatim, and proves in Section 5 how the
two vocabularies fit together.

Lean 4 core only: no Mathlib, no `sorry`, no `native_decide`.

How the six axioms, three definitions and five remarks appear here.
* Axioms 1 and 2 are the fields of the structure `System` (Section 1).
* Remark 1 (the mapping `φ : X → Y`) is also a field. The published text
  writes `κ : X → ℕ` and then `κ∘φ`; that composite does not type-check,
  because `φ(x)` lies in `Y`. Lean forces the choice: here `κ : Y → ℕ`, and
  the direct case of Axiom 2 is `Y = X`, `φ = id` (`System.direct`).
* Axiom 3 (shells as equivalence classes) is a **theorem** (Section 2).
* Axiom 4 (separation) is the fact that `System` has no further field.
* Axiom 5 and Definitions 1–2 are definitions (Section 3). The comparison
  `f(n) > f(n−1)` needs `n ≥ 2`; the text leaves `n = 1` undefined.
* Remark 3 (structural inevitability) is a theorem (Section 3): it follows
  from the definitions alone, as a consistency check.
* Axiom 6 (encoding up to reparametrisation) is **not proved** as stated.
  Section 4 proves the part that does follow: for a monotone capacity, a
  strictly monotone reparametrisation carries the champion set along.
* Definition 3 (accessibility) and Remarks 2, 4, 5 are prose and are not
  formalised.

Two findings are recorded as theorems, not hidden: Axioms 1–5 admit a
model with no champion at all (`constant_no_champion`), and Axiom 5 and
Paper 01's Definition 2.1 differ unless the capacity is monotone
(`axiom5_vs_def21_counterexample`, `champion_01_iff_axiom5`).
-/

namespace Adrian

/-! ## 1. Axioms 1, 2 and Remark 1 — the structure -/

/-- A system in the sense of Paper 02. Indices start at 1; index 0 is never
consulted by any definition below.
* `lt`, `Sigma`, `sigma_mono` — **Axiom 1**: `Σ : ℕ → X` strictly monotone.
  (The text calls `X` only a nonempty set; strict monotonicity needs an
  order on `X`, which is the field `lt`.)
* `phi` — **Remark 1**: the representation `φ : X → Y`.
* `kappa` — **Axiom 2**: integer-valued capacity, on the representation
  space `Y` so that `κ ∘ φ` is defined.
* **Axiom 4** (separation): there is no other field. -/
structure System (X Y : Type) where
  lt : X → X → Prop
  Sigma : Nat → X
  sigma_mono : ∀ m n, 1 ≤ m → m < n → lt (Sigma m) (Sigma n)
  phi : X → Y
  kappa : Y → Nat

/-- The direct case of Axiom 2 (`Y = X`, `φ = id`): a capacity given on the
states themselves. -/
def System.direct {X : Type} (lt : X → X → Prop) (Sigma : Nat → X)
    (h : ∀ m n, 1 ≤ m → m < n → lt (Sigma m) (Sigma n)) (kappa : X → Nat) :
    System X X :=
  { lt := lt, Sigma := Sigma, sigma_mono := h, phi := id, kappa := kappa }

/-- **Axiom 5, the composite:** `f := κ ∘ φ ∘ Σ`. -/
def System.f {X Y : Type} (S : System X Y) (n : Nat) : Nat :=
  S.kappa (S.phi (S.Sigma n))

/-! ## 2. Axiom 3 — capacity shells are equivalence classes -/

/-- Two states lie in the same capacity shell iff they have the same
effective capacity. -/
def System.SameShell {X Y : Type} (S : System X Y) (x y : X) : Prop :=
  S.kappa (S.phi x) = S.kappa (S.phi y)

/-- **Axiom 3:** `SameShell` is an equivalence relation. In the text this is
asserted; here it is proved from the definition. -/
theorem System.sameShell_equivalence {X Y : Type} (S : System X Y) :
    Equivalence S.SameShell :=
  { refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h1 h2 => h1.trans h2 }

/-! ## 3. Axiom 5, Definitions 1–2, Remark 3 -/

/-- **Axiom 5 (champion index):** `f(n) > f(n−1)`, for `n ≥ 2`. -/
def System.IsChampionIndex {X Y : Type} (S : System X Y) (n : Nat) : Prop :=
  2 ≤ n ∧ S.f (n - 1) < S.f n

/-- **Definition 1 (filler):** `n ≥ 2` is not a champion index. -/
def System.IsFiller {X Y : Type} (S : System X Y) (n : Nat) : Prop :=
  2 ≤ n ∧ ¬ S.IsChampionIndex n

/-- **Definition 2 (saturator):** a filler whose successor has larger
capacity. -/
def System.IsSaturator {X Y : Type} (S : System X Y) (n : Nat) : Prop :=
  S.IsFiller n ∧ S.f n < S.f (n + 1)

/-- The set of champion indices, as a predicate (the `C` of Axiom 6). -/
def System.C {X Y : Type} (S : System X Y) : Nat → Prop := S.IsChampionIndex

instance {X Y : Type} (S : System X Y) (n : Nat) : Decidable (S.IsChampionIndex n) :=
  inferInstanceAs (Decidable (2 ≤ n ∧ S.f (n - 1) < S.f n))
instance {X Y : Type} (S : System X Y) (n : Nat) : Decidable (S.IsFiller n) :=
  inferInstanceAs (Decidable (2 ≤ n ∧ ¬ S.IsChampionIndex n))
instance {X Y : Type} (S : System X Y) (n : Nat) : Decidable (S.IsSaturator n) :=
  inferInstanceAs (Decidable (S.IsFiller n ∧ S.f n < S.f (n + 1)))

/-- A filler is exactly an index `n ≥ 2` at which the capacity does not rise. -/
theorem System.filler_iff {X Y : Type} (S : System X Y) (n : Nat) :
    S.IsFiller n ↔ 2 ≤ n ∧ S.f n ≤ S.f (n - 1) := by
  unfold System.IsFiller System.IsChampionIndex
  constructor
  · intro ⟨h2, h⟩
    refine ⟨h2, ?_⟩
    exact Nat.le_of_not_lt (fun hlt => h ⟨h2, hlt⟩)
  · intro ⟨h2, h⟩
    exact ⟨h2, fun ⟨_, hlt⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt h)⟩

/-- **Remark 3 (structural inevitability):** if `Σ(n)` is a saturator then
`n + 1` is a champion index. It is a consequence of the definitions alone,
which is why the text calls it structural and not causal. -/
theorem System.saturator_next_champion {X Y : Type} (S : System X Y) {n : Nat}
    (h : S.IsSaturator n) : S.IsChampionIndex (n + 1) := by
  obtain ⟨⟨h2, _⟩, hlt⟩ := h
  refine ⟨by omega, ?_⟩
  simpa using hlt

/-- Conversely, a champion index `n + 1 ≥ 3` whose predecessor is a filler
makes that predecessor a saturator. -/
theorem System.saturator_of_filler_champion {X Y : Type} (S : System X Y) {n : Nat}
    (hf : S.IsFiller n) (hc : S.IsChampionIndex (n + 1)) : S.IsSaturator n := by
  refine ⟨hf, ?_⟩
  have := hc.2
  simpa using this

/-! ### 3.1 Finding: Axioms 1–5 do not force a champion

The published axioms allow a constant capacity. Then `C = ∅`. The revision
draft of 21 August 2026 adds an axiom `C ≠ ∅` for exactly this reason. -/

/-- The constant system on `ℕ`: `Σ = id`, `κ ≡ 1`. -/
def constantSystem : System Nat Nat :=
  System.direct (· < ·) id (fun _ _ _ h => h) (fun _ => 1)

/-- **Axioms 1–5 are satisfied by `constantSystem`, and it has no champion
index at all.** -/
theorem constant_no_champion : ∀ n, ¬ constantSystem.IsChampionIndex n := by
  intro n ⟨_, h⟩
  exact Nat.lt_irrefl 1 h

/-! ## 4. Axiom 6 — what is provable: monotone capacity and reparametrisation -/

/-- A step-wise monotone function is monotone. -/
theorem mono_le {g : Nat → Nat} (hg : ∀ n, g n ≤ g (n + 1)) {i j : Nat}
    (hij : i ≤ j) : g i ≤ g j := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    exact Nat.le_trans (ih (by omega)) (hg (i + d))

/-- For a monotone `g`, `g a < g b` holds iff some single step in `(a, b]`
rises. This is the mechanism behind Axiom 6: an increase over an interval
is witnessed by a champion index inside it. -/
theorem mono_lt_iff_step {g : Nat → Nat} (hg : ∀ n, g n ≤ g (n + 1)) {a b : Nat}
    (hab : a ≤ b) :
    g a < g b ↔ ∃ m, a < m ∧ m ≤ b ∧ g (m - 1) < g m := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero =>
    constructor
    · intro h; exact absurd h (Nat.lt_irrefl _)
    · intro ⟨m, h1, h2, _⟩; omega
  | succ d ih =>
    rw [show a + (d + 1) = a + d + 1 from rfl]
    constructor
    · intro h
      by_cases hd : g (a + d) < g (a + d + 1)
      · exact ⟨a + d + 1, by omega, Nat.le_refl _, by simpa using hd⟩
      · have h' : g a < g (a + d) := by
          have := Nat.le_of_not_lt hd
          omega
        obtain ⟨m, h1, h2, h3⟩ := (ih (by omega)).mp h'
        exact ⟨m, h1, by omega, h3⟩
    · intro ⟨m, h1, h2, h3⟩
      have hA : g a ≤ g (m - 1) := mono_le hg (by omega)
      have hB : g m ≤ g (a + d + 1) := mono_le hg h2
      omega

/-- A strictly increasing reparametrisation with `r 1 ≥ 1` satisfies `r k ≥ k`
for `k ≥ 1`. -/
theorem reparam_ge {r : Nat → Nat} (hr : ∀ n, r n < r (n + 1)) (h1 : 1 ≤ r 1)
    {k : Nat} (hk : 1 ≤ k) : k ≤ r k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simpa using h1
    · have := ih h; have := hr k; omega

theorem reparam_lt {r : Nat → Nat} (hr : ∀ n, r n < r (n + 1)) {m n : Nat}
    (hmn : m < n) : r m < r n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
  induction d with
  | zero => exact hr m
  | succ d ih =>
    exact Nat.lt_trans (ih (by omega)) (hr (m + d + 1))

/-- **Reparametrisation of the accumulation** (the operation Axiom 6 speaks
about): `Σ' := Σ ∘ r` for a strictly increasing `r` with `r 1 ≥ 1`. Axiom 1
is inherited. -/
def System.reparam {X Y : Type} (S : System X Y) (r : Nat → Nat)
    (hr : ∀ n, r n < r (n + 1)) (h1 : 1 ≤ r 1) : System X Y :=
  { S with
    Sigma := fun n => S.Sigma (r n)
    sigma_mono := fun m n hm hmn =>
      S.sigma_mono (r m) (r n) (Nat.le_trans hm (reparam_ge hr h1 hm)) (reparam_lt hr hmn) }

theorem System.reparam_f {X Y : Type} (S : System X Y) (r : Nat → Nat)
    (hr : ∀ n, r n < r (n + 1)) (h1 : 1 ≤ r 1) (n : Nat) :
    (S.reparam r hr h1).f n = S.f (r n) := rfl

/-- **The provable core of Axiom 6.** For a *monotone* capacity, `n` is a
champion index of the reparametrised system iff the interval
`(r(n−1), r(n)]` contains a champion index of the original system. The
champion set is carried along the reparametrisation; nothing is created
and nothing is lost. (For a non-monotone capacity this fails, and the
text's Axiom 6 is not claimed here.) -/
theorem System.reparam_champion_iff {X Y : Type} (S : System X Y)
    (hmono : ∀ n, S.f n ≤ S.f (n + 1)) (r : Nat → Nat)
    (hr : ∀ n, r n < r (n + 1)) (h1 : 1 ≤ r 1) (n : Nat) :
    (S.reparam r hr h1).IsChampionIndex n ↔
      2 ≤ n ∧ ∃ m, r (n - 1) < m ∧ m ≤ r n ∧ S.IsChampionIndex m := by
  unfold System.IsChampionIndex
  rw [System.reparam_f, System.reparam_f]
  constructor
  · intro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    have hle : r (n - 1) ≤ r n := Nat.le_of_lt (reparam_lt hr (by omega))
    obtain ⟨m, hm1, hm2, hm3⟩ := (mono_lt_iff_step hmono hle).mp h
    have hge : n - 1 ≤ r (n - 1) := reparam_ge hr h1 (by omega)
    exact ⟨m, hm1, hm2, by omega, hm3⟩
  · intro ⟨hn, m, hm1, hm2, _, hm3⟩
    refine ⟨hn, ?_⟩
    have hle : r (n - 1) ≤ r n := Nat.le_of_lt (reparam_lt hr (by omega))
    exact (mono_lt_iff_step hmono hle).mpr ⟨m, hm1, hm2, hm3⟩

/-! ## 5. The link to Paper 01

Paper 01 defines a Champion by comparison with **all** earlier values
(Definition 2.1, `Adrian.IsChampion`); Paper 02's Axiom 5 compares with the
**predecessor only**. The two agree for a monotone capacity and differ
otherwise. -/

/-- A system on `ℕ` whose accumulation is the identity and whose capacity is a
given sequence `g` (direct case of Axiom 2). -/
def ofSeq (g : Nat → Nat) : System Nat Nat :=
  System.direct (· < ·) id (fun _ _ _ h => h) g

theorem ofSeq_f (g : Nat → Nat) (n : Nat) : (ofSeq g).f n = g n := rfl

/-- **Paper 01, Definition 2.1 ⇔ Paper 02, Axiom 5 — for a monotone
capacity and `n ≥ 2`.** -/
theorem champion_01_iff_axiom5 {g : Nat → Nat} (hmono : ∀ n, g n ≤ g (n + 1))
    {n : Nat} (hn : 2 ≤ n) :
    Adrian.IsChampion g n ↔ (ofSeq g).IsChampionIndex n := by
  unfold Adrian.IsChampion System.IsChampionIndex
  rw [ofSeq_f, ofSeq_f]
  constructor
  · intro ⟨_, h⟩
    exact ⟨hn, h (n - 1) (by omega) (by omega)⟩
  · intro ⟨_, h⟩
    refine ⟨by omega, fun k hk hk1 => ?_⟩
    exact Nat.lt_of_le_of_lt (mono_le hmono (by omega)) h

/-- **Without monotonicity they differ.** On `1, 5, 3, 4` the index 4 is a
champion index under Axiom 5 (`4 > 3`) but not a Champion under
Definition 2.1 (`4 < 5`); the index 1 is a Champion under Definition 2.1 and
is outside the range of Axiom 5. -/
def counter : Seq := fun n => [0, 1, 5, 3, 4].getD n 0

theorem axiom5_vs_def21_counterexample :
    (ofSeq counter).IsChampionIndex 4 ∧ ¬ Adrian.IsChampion counter 4 ∧
    Adrian.IsChampion counter 1 ∧ ¬ (ofSeq counter).IsChampionIndex 1 := by
  decide

/-! ### 5.1 The lifeboat of Paper 01 in the vocabulary of Paper 02

Paper 01, §11: boats of capacity `C`; `Adrian.spaces s C` boats are needed
for `s` people. Read as a capacity `κ` on the additive index `s`, this is a
system of Paper 02. Its champion indices are the first person in a new
boat (`k·C + 1`), its fillers are everyone else in that boat, its
saturators are the people who fill a boat exactly (`k·C`). This is
Paper 01's Definition 11.1 (Capacity Champion) and Paper 02's Definition 2
(saturator) stated about the same object. -/

/-- The lifeboat system with boats of capacity `C`. -/
def lifeboatSystem (C : Nat) : System Nat Nat := ofSeq (fun s => Adrian.spaces s C)

theorem lifeboat_f (C s : Nat) : (lifeboatSystem C).f s = Adrian.spaces s C := rfl

/-- The first person beyond `k` full boats is a champion index. -/
theorem lifeboat_champion {C k : Nat} (hC : 1 ≤ C) (hk : 1 ≤ k) :
    (lifeboatSystem C).IsChampionIndex (k * C + 1) := by
  have hkC : 1 ≤ k * C := Nat.mul_le_mul hk hC
  refine ⟨by omega, ?_⟩
  rw [lifeboat_f, lifeboat_f, show k * C + 1 - 1 = k * C by omega,
    Adrian.spaces_full hC, Adrian.capacity_champion hC]
  omega

/-- Everyone else in a boat (`2 ≤ j ≤ C`) is a filler. -/
theorem lifeboat_filler {C k j : Nat} (hC : 1 ≤ C) (hj2 : 2 ≤ j) (hjC : j ≤ C) :
    (lifeboatSystem C).IsFiller (k * C + j) := by
  rw [System.filler_iff, lifeboat_f, lifeboat_f,
    show k * C + j - 1 = k * C + (j - 1) by omega,
    Adrian.plateau (k := k) (j := j) hC (by omega) hjC,
    Adrian.plateau (k := k) (j := j - 1) hC (by omega) (by omega)]
  exact ⟨by omega, by omega⟩

/-- The person who fills boat `k` exactly (`k ≥ 1`, `C ≥ 2`) is a saturator. -/
theorem lifeboat_saturator {C k : Nat} (hC : 2 ≤ C) (hk : 1 ≤ k) :
    (lifeboatSystem C).IsSaturator (k * C) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hC1 : 1 ≤ C := by omega
  have hexp : (k' + 1) * C = k' * C + C := by rw [Nat.add_mul, Nat.one_mul]
  rw [hexp]
  refine ⟨?_, ?_⟩
  · rw [System.filler_iff, lifeboat_f, lifeboat_f,
      show k' * C + C - 1 = k' * C + (C - 1) by omega,
      Adrian.plateau (k := k') (j := C) hC1 (by omega) (Nat.le_refl C),
      Adrian.plateau (k := k') (j := C - 1) hC1 (by omega) (by omega)]
    exact ⟨by omega, by omega⟩
  · rw [lifeboat_f, lifeboat_f,
      show k' * C + C = (k' + 1) * C by rw [Nat.add_mul, Nat.one_mul],
      show (k' + 1) * C + 1 = (k' + 1) * C + 1 from rfl,
      Adrian.spaces_full hC1, Adrian.capacity_champion hC1]
    omega

/-- **Remark 3 at the lifeboat:** the saturator `k·C` is followed by the
champion `k·C + 1` — obtained from the general theorem, not recomputed. -/
theorem lifeboat_remark_3 {C k : Nat} (hC : 2 ≤ C) (hk : 1 ≤ k) :
    (lifeboatSystem C).IsChampionIndex (k * C + 1) :=
  (lifeboatSystem C).saturator_next_champion (lifeboat_saturator hC hk)

/-! ### 5.2 The period structure of Paper 01, classified

Paper 01 reports the radius Champions `3, 11, 19, 37, 55, 87` and marks the
noble gases `2, 10, 18, 36, 54, 86`. Take as capacity the **period number**
of the element `Z` (periods of length `2, 8, 8, 18, 18, 32`). This is a
classification of a given input, not a discovery: the period lengths are
entered, and the boundaries fall out. What the theorems check is that
Paper 02's vocabulary, applied to that input, returns exactly Paper 01's
two lists — champion indices are `Adrian.radiusChampions` from lithium on,
saturators are `Adrian.nobleGases`. -/

/-- Period number of atomic number `Z`, from the period lengths
`2, 8, 8, 18, 18, 32` (then 32 again). -/
def period (z : Nat) : Nat :=
  if z ≤ 2 then 1 else if z ≤ 10 then 2 else if z ≤ 18 then 3
  else if z ≤ 36 then 4 else if z ≤ 54 then 5 else if z ≤ 86 then 6 else 7

def periodSystem : System Nat Nat := ofSeq period

theorem period_champions :
    ∀ z, z ≤ 100 →
      (periodSystem.IsChampionIndex z ↔ z ∈ Adrian.radiusChampions.drop 1) := by
  decide

theorem period_saturators :
    ∀ z, z ≤ 100 → (periodSystem.IsSaturator z ↔ z ∈ Adrian.nobleGases) := by
  decide

/-- The period capacity is monotone, so here Definition 2.1 of Paper 01 and
Axiom 5 of Paper 02 select the same indices (`champion_01_iff_axiom5`). -/
theorem period_mono : ∀ z, period z ≤ period (z + 1) := by
  intro z
  unfold period
  repeat' split
  all_goals omega

end Adrian

/-! ## Axiom audit -/

#print axioms Adrian.System.sameShell_equivalence
#print axioms Adrian.System.filler_iff
#print axioms Adrian.System.saturator_next_champion
#print axioms Adrian.System.saturator_of_filler_champion
#print axioms Adrian.constant_no_champion
#print axioms Adrian.mono_le
#print axioms Adrian.mono_lt_iff_step
#print axioms Adrian.reparam_ge
#print axioms Adrian.reparam_lt
#print axioms Adrian.System.reparam_f
#print axioms Adrian.System.reparam_champion_iff
#print axioms Adrian.champion_01_iff_axiom5
#print axioms Adrian.axiom5_vs_def21_counterexample
#print axioms Adrian.lifeboat_champion
#print axioms Adrian.lifeboat_filler
#print axioms Adrian.lifeboat_saturator
#print axioms Adrian.lifeboat_remark_3
#print axioms Adrian.period_champions
#print axioms Adrian.period_saturators
#print axioms Adrian.period_mono
