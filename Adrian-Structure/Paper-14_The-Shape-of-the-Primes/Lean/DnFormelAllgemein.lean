/-
  DnFormelAllgemein.lean — 23.10.2026, Anna (Fable 5.1), auf Robertos Auftrag.
  Lean 4.34.1, nur Kern: import Std, kein Mathlib. Kein sorry, kein native_decide, kein grind.
  Verwendet: decide, omega, simp, rcases/obtain, strukturelle Rekursion (Induktion), rfl,
  Core-Lemmata zu List (range_succ, flatMap_cons/append, mem_flatMap, filter_map, nodup_append, …).

  Ausgangslage (Strang.lean, KellyDn.lean): die Formel V(n) = 2n(n−1) trifft die Geometrie
  bisher nur fuer n = 5, 6 (decide auf d5, d6) bzw. n = 4, 5 (decide auf roots n).
  Luecke: ein ALLGEMEINER Satz fuer alle n. Diese Datei schliesst sie fuer V(n).

  Inhalt:
    1. `roots n`  — woertlich wie in KellyDn.lean (flatMap ueber i, j mit if i < j).
       `roots' n` — beweisfreundliche Erzeugung: Liste aller Paare `pairsLt n` (i < j < n),
                    je Paar vier Vorzeichenvektoren `fourOf n i j` aus `vec n i j si sj`.
    2. ALLGEMEIN (alle n):  (roots' n).length = 2*n*(n-1) = Vf n       [roots'_length]
       Weg: 2·|pairsLt n| = n(n−1) per Induktion; |flatMap fourOf| = 4·|pairs|.
       Gleichwertigkeit mit KellyDn.roots fuer n = 1..8 per decide: gleiche Laenge und
       gleiche Elemente in beiden Richtungen (zusammen mit Nodup beider Listen = Permutation).
    3. ALLGEMEIN (alle n): jedes v ∈ roots' n hat Laenge n, dot v v = 2, genau zwei
       Nichtnull-Eintraege                                              [roots'_elems]
       Dasselbe fuer das urspruengliche `roots n` (ueber `mem_roots`)   [roots_elems]
    4. ALLGEMEIN (alle n): (roots' n).Nodup — ueber Injektivitaet von vec in (i, j, si, sj)
       [roots'_nodup].  Fuer `roots n`: Nodup per decide fuer n = 1..8  [roots_nodup_bis_8].
    5. ALLGEMEIN (alle n), DIREKT fuer KellyDns `roots n`: (roots n).length = 2*n*(n-1)
       [roots_length] — doppelte Induktion ueber List.range (innen 4·(m−(i+1)),
       aussen L + 2m² + 2m = 4mn fuer m ≤ n, dann m = n).
  Offen (nicht in dieser Datei): Nodup (roots n) allgemein (nur bis 8 entschieden);
  die Kanten- und Dreiecksformeln E(n), T(n) allgemein — dafuer braeuchte es eine
  allgemeine Kantenbeschreibung (dot = 1 ⇔ Traeger teilen genau einen Index mit gleichem Vorzeichen).
  Alle Saetze: Axiome hoechstens [propext, Quot.sound], kein Classical.choice, kein sorryAx
  (siehe #print axioms am Ende und DnFormelAllgemein.pruefprotokoll.log).
-/
import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DnFormelAllgemein

abbrev Vec := List Int
def dot (a b : Vec) : Int := (List.zipWith (·*·) a b).foldl (·+·) 0

-- ---------------------------------------------------------------
-- 1a. roots — woertlich aus KellyDn.lean
-- ---------------------------------------------------------------
def roots (n : Nat) : List Vec :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    if i < j then [1,-1].flatMap fun si => [1,-1].map fun sj =>
      (List.range n).map fun k => if k == i then si else if k == j then sj else 0
    else []

-- ---------------------------------------------------------------
-- 1b. roots' — beweisfreundliche Erzeugung
-- ---------------------------------------------------------------
/-- Der Vektor mit si an Stelle i, sj an Stelle j, sonst 0 (Laenge n). -/
def vec (n i j : Nat) (si sj : Int) : Vec :=
  (List.range n).map fun k => if k = i then si else if k = j then sj else 0
/-- Die vier Vorzeichenwahlen zu einem Positionspaar. -/
def fourOf (n i j : Nat) : List Vec :=
  [vec n i j 1 1, vec n i j 1 (-1), vec n i j (-1) 1, vec n i j (-1) (-1)]
/-- Alle Paare (i, j) mit i < j < n, aufgebaut nach j. -/
def pairsLt : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => pairsLt n ++ (List.range n).map fun i => (i, n)
def roots' (n : Nat) : List Vec := (pairsLt n).flatMap fun p => fourOf n p.1 p.2

/-- Robertos Eckenformel (wie Strang.Vf). -/
def Vf (n : Nat) : Nat := 2*n*(n-1)

-- ---------------------------------------------------------------
-- 2. Laenge: allgemein fuer alle n
-- ---------------------------------------------------------------
theorem pairsLt_length : ∀ n, 2 * (pairsLt n).length = n * (n - 1)
  | 0 => rfl
  | n+1 => by
    have ih := pairsLt_length n
    simp only [pairsLt, List.length_append, List.length_map, List.length_range]
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at ih ⊢
      omega

theorem fourOf_length (n i j : Nat) : (fourOf n i j).length = 4 := rfl

theorem flatMap_fourOf_length (n : Nat) :
    ∀ ps : List (Nat × Nat), (ps.flatMap fun p => fourOf n p.1 p.2).length = 4 * ps.length
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.length_append, flatMap_fourOf_length n ps, fourOf_length,
      List.length_cons]
    omega

/-- HAUPTSATZ 1 (allgemein): die Eckenzahl der D_n-Wurzelmenge ist 2n(n−1). -/
theorem roots'_length (n : Nat) : (roots' n).length = 2*n*(n-1) := by
  have h1 := pairsLt_length n
  have h2 := flatMap_fourOf_length n (pairsLt n)
  unfold roots'
  rw [Nat.mul_assoc]
  omega

theorem roots'_length_eq_Vf (n : Nat) : (roots' n).length = Vf n := roots'_length n

-- Gleichwertigkeit mit KellyDn.roots auf n = 1..8 (gleiche Laenge, gleiche Elemente, Permutation).
theorem roots_roots'_gleich_bis_8 :
    ((List.range' 1 8).all fun n =>
      (roots n).length == (roots' n).length &&
      (roots n).all (fun v => (roots' n).contains v) &&
      (roots' n).all (fun v => (roots n).contains v)) = true := by decide
-- Zur Sicherheit: die Zahlen aus KellyDn/Strang fallen heraus.
theorem roots'_4_5_6 : (roots' 4).length = 24 ∧ (roots' 5).length = 40 ∧ (roots' 6).length = 60 := by decide

-- ---------------------------------------------------------------
-- 3. Elementeigenschaften: allgemein fuer alle n
-- ---------------------------------------------------------------
theorem mem_pairsLt : ∀ {n : Nat} {p : Nat × Nat}, p ∈ pairsLt n → p.1 < p.2 ∧ p.2 < n
  | 0, _, h => nomatch h
  | n+1, p, h => by
    rw [pairsLt, List.mem_append] at h
    rcases h with h | h
    · have := mem_pairsLt h
      exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
    · rw [List.mem_map] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨List.mem_range.1 hi, Nat.lt_succ_self n⟩

/-- Elementbeschreibung von roots'. -/
theorem mem_roots' {n : Nat} {v : Vec} (h : v ∈ roots' n) :
    ∃ i j si sj, i < j ∧ j < n ∧ (si = 1 ∨ si = -1) ∧ (sj = 1 ∨ sj = -1) ∧ v = vec n i j si sj := by
  unfold roots' at h
  rw [List.mem_flatMap] at h
  obtain ⟨p, hp, hv⟩ := h
  have hlt := mem_pairsLt hp
  simp only [fourOf, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨p.1, p.2, 1, 1, hlt.1, hlt.2, by decide, by decide, rfl⟩
  · exact ⟨p.1, p.2, 1, -1, hlt.1, hlt.2, by decide, by decide, rfl⟩
  · exact ⟨p.1, p.2, -1, 1, hlt.1, hlt.2, by decide, by decide, rfl⟩
  · exact ⟨p.1, p.2, -1, -1, hlt.1, hlt.2, by decide, by decide, rfl⟩

/-- Elementbeschreibung des urspruenglichen roots (KellyDn): dieselben Vektoren. -/
theorem mem_roots {n : Nat} {v : Vec} (h : v ∈ roots n) :
    ∃ i j si sj, i < j ∧ j < n ∧ (si = 1 ∨ si = -1) ∧ (sj = 1 ∨ sj = -1) ∧ v = vec n i j si sj := by
  unfold roots at h
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨i, hi, j, hj, hv⟩ := h
  split at hv
  · rename_i hij
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hv
    obtain ⟨si, hsi, sj, hsj, rfl⟩ := hv
    refine ⟨i, j, si, sj, hij, hj, hsi, hsj, ?_⟩
    unfold vec
    simp only [beq_iff_eq]
  · simp at hv

theorem vec_length (n i j : Nat) (si sj : Int) : (vec n i j si sj).length = n := by
  simp [vec]

-- Hilfssatz: foldl (+) mit Startwert a = a + foldl (+) mit Startwert 0.
theorem foldl_add_shift : ∀ (l : List Int) (a : Int), l.foldl (·+·) a = a + l.foldl (·+·) 0
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons]
    rw [foldl_add_shift l (a + x), foldl_add_shift l (0 + x)]
    omega

-- Indikator-Rechnungen ueber List.range m.
theorem ite_lt_succ (i m : Nat) :
    (if i < m+1 then (1:Int) else 0) = (if i < m then 1 else 0) + (if m = i then 1 else 0) := by
  by_cases h : i < m
  · rw [ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_left h, ite_eq_right (by omega)]; rfl
  · by_cases h2 : m = i
    · rw [ite_eq_left (by omega), ite_eq_right h, ite_eq_left h2]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right h2]; rfl

theorem ite_nested (i j m : Nat) (hij : i ≠ j) :
    (if m = i then (1:Int) else if m = j then 1 else 0)
      = (if m = i then 1 else 0) + (if m = j then 1 else 0) := by
  by_cases h1 : m = i
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1, Int.zero_add]

theorem sum_indicator (i j : Nat) (hij : i ≠ j) : ∀ m : Nat,
    ((List.range m).map fun k => if k = i then (1:Int) else if k = j then 1 else 0).foldl (·+·) 0
      = (if i < m then 1 else 0) + (if j < m then 1 else 0)
  | 0 => by simp
  | m+1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, sum_indicator i j hij m]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [ite_lt_succ i m, ite_lt_succ j m, ite_nested i j m hij]
    omega

theorem zipWith_mul_self (l : List Int) : List.zipWith (·*·) l l = l.map fun a => a * a :=
  List.zipWith_self

theorem dot_vec_self {n i j : Nat} {si sj : Int} (hij : i < j) (hjn : j < n)
    (hsi : si*si = 1) (hsj : sj*sj = 1) : dot (vec n i j si sj) (vec n i j si sj) = 2 := by
  unfold dot vec
  rw [zipWith_mul_self, List.map_map]
  have hf : ((fun a : Int => a * a) ∘ fun k => if k = i then si else if k = j then sj else 0)
      = fun k => if k = i then (1:Int) else if k = j then 1 else 0 := by
    funext k
    simp only [Function.comp]
    by_cases h1 : k = i
    · rw [ite_eq_left h1, ite_eq_left h1]; exact hsi
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : k = j
      · rw [ite_eq_left h2, ite_eq_left h2]; exact hsj
      · rw [ite_eq_right h2, ite_eq_right h2]; rfl
  rw [hf, sum_indicator i j (Nat.ne_of_lt hij) n, ite_eq_left (Nat.lt_trans hij hjn), ite_eq_left hjn]
  rfl

theorem ite_lt_succ_nat (i m : Nat) :
    (if i < m+1 then (1:Nat) else 0) = (if i < m then 1 else 0) + (if m = i then 1 else 0) := by
  by_cases h : i < m
  · rw [ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_left h, ite_eq_right (by omega)]
  · by_cases h2 : m = i
    · rw [ite_eq_left (by omega), ite_eq_right h, ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right h2]

theorem filter_single_len (i j m : Nat) (hij : i ≠ j) :
    ([m].filter fun k => decide (k = i ∨ k = j)).length
      = (if m = i then 1 else 0) + (if m = j then 1 else 0) := by
  by_cases h1 : m = i
  · subst h1; simp [hij]
  · by_cases h2 : m = j
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem count_indicator (i j : Nat) (hij : i ≠ j) : ∀ m : Nat,
    ((List.range m).filter fun k => decide (k = i ∨ k = j)).length
      = (if i < m then 1 else 0) + (if j < m then 1 else 0)
  | 0 => by simp
  | m+1 => by
    rw [List.range_succ, List.filter_append, List.length_append, count_indicator i j hij m,
      filter_single_len i j m hij, ite_lt_succ_nat i m, ite_lt_succ_nat j m]
    omega

theorem count_vec {n i j : Nat} {si sj : Int} (hij : i < j) (hjn : j < n)
    (hsi : si ≠ 0) (hsj : sj ≠ 0) : ((vec n i j si sj).filter (· != 0)).length = 2 := by
  unfold vec
  rw [List.filter_map, List.length_map]
  have hf : ((fun x : Int => x != 0) ∘ fun k => if k = i then si else if k = j then sj else 0)
      = fun k => decide (k = i ∨ k = j) := by
    funext k
    simp only [Function.comp]
    by_cases h1 : k = i
    · rw [ite_eq_left h1]; simp [h1, hsi]
    · rw [ite_eq_right h1]
      by_cases h2 : k = j
      · rw [ite_eq_left h2]; simp [h2, hsj]
      · rw [ite_eq_right h2]; simp [h1, h2]
  rw [hf, count_indicator i j (Nat.ne_of_lt hij) n, ite_eq_left (Nat.lt_trans hij hjn), ite_eq_left hjn]

theorem sign_sq {s : Int} (h : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases h with rfl | rfl <;> decide
theorem sign_ne_zero {s : Int} (h : s = 1 ∨ s = -1) : s ≠ 0 := by
  rcases h with rfl | rfl <;> decide

/-- HAUPTSATZ 2 (allgemein): jede Ecke hat Laenge n, Quadratsumme 2, genau zwei Nichtnull-Eintraege. -/
theorem roots'_elems (n : Nat) :
    ∀ v ∈ roots' n, v.length = n ∧ dot v v = 2 ∧ (v.filter (· != 0)).length = 2 := by
  intro v hv
  obtain ⟨i, j, si, sj, hij, hjn, hsi, hsj, rfl⟩ := mem_roots' hv
  exact ⟨vec_length n i j si sj, dot_vec_self hij hjn (sign_sq hsi) (sign_sq hsj),
    count_vec hij hjn (sign_ne_zero hsi) (sign_ne_zero hsj)⟩

/-- Dasselbe fuer das urspruengliche roots aus KellyDn.lean. -/
theorem roots_elems (n : Nat) :
    ∀ v ∈ roots n, v.length = n ∧ dot v v = 2 ∧ (v.filter (· != 0)).length = 2 := by
  intro v hv
  obtain ⟨i, j, si, sj, hij, hjn, hsi, hsj, rfl⟩ := mem_roots hv
  exact ⟨vec_length n i j si sj, dot_vec_self hij hjn (sign_sq hsi) (sign_sq hsj),
    count_vec hij hjn (sign_ne_zero hsi) (sign_ne_zero hsj)⟩

-- ---------------------------------------------------------------
-- 4. Nodup: allgemein fuer roots', per decide fuer roots (n ≤ 8)
-- ---------------------------------------------------------------
theorem vec_get? (n i j k : Nat) (si sj : Int) (hk : k < n) :
    (vec n i j si sj)[k]? = some (if k = i then si else if k = j then sj else 0) := by
  simp [vec, List.getElem?_map, List.getElem?_range hk]

theorem hit {k i' j' : Nat} {x si' sj' : Int} (hx : x ≠ 0)
    (h : x = if k = i' then si' else if k = j' then sj' else 0) : k = i' ∨ k = j' := by
  by_cases h1 : k = i'
  · exact Or.inl h1
  · by_cases h2 : k = j'
    · exact Or.inr h2
    · rw [ite_eq_right h1, ite_eq_right h2] at h; exact absurd h hx

theorem vec_inj {n i j i' j' : Nat} {si sj si' sj' : Int}
    (hij : i < j) (hjn : j < n) (hij' : i' < j') (hjn' : j' < n)
    (hsi : si ≠ 0) (hsj : sj ≠ 0) (hsi' : si' ≠ 0) (hsj' : sj' ≠ 0)
    (h : vec n i j si sj = vec n i' j' si' sj') : i = i' ∧ j = j' ∧ si = si' ∧ sj = sj' := by
  have e1 : (vec n i j si sj)[i]? = (vec n i' j' si' sj')[i]? := by rw [h]
  have e2 : (vec n i j si sj)[j]? = (vec n i' j' si' sj')[j]? := by rw [h]
  have e3 : (vec n i j si sj)[i']? = (vec n i' j' si' sj')[i']? := by rw [h]
  have e4 : (vec n i j si sj)[j']? = (vec n i' j' si' sj')[j']? := by rw [h]
  rw [vec_get? n i j i si sj (by omega), vec_get? n i' j' i si' sj' (by omega)] at e1
  rw [vec_get? n i j j si sj (by omega), vec_get? n i' j' j si' sj' (by omega)] at e2
  rw [vec_get? n i j i' si sj (by omega), vec_get? n i' j' i' si' sj' (by omega)] at e3
  rw [vec_get? n i j j' si sj (by omega), vec_get? n i' j' j' si' sj' (by omega)] at e4
  rw [ite_eq_left rfl] at e1
  rw [ite_eq_right (Nat.ne_of_gt hij), ite_eq_left rfl] at e2
  rw [ite_eq_left rfl] at e3
  rw [ite_eq_right (Nat.ne_of_gt hij'), ite_eq_left rfl] at e4
  have e1' := Option.some.inj e1
  have e2' := Option.some.inj e2
  have e3' := (Option.some.inj e3).symm
  have e4' := (Option.some.inj e4).symm
  have c1 := hit hsi e1'
  have c2 := hit hsj e2'
  have c3 := hit hsi' e3'
  have c4 := hit hsj' e4'
  have hi : i = i' := by omega
  have hj : j = j' := by omega
  subst hi; subst hj
  rw [ite_eq_left rfl] at e1'
  rw [ite_eq_right (Nat.ne_of_gt hij), ite_eq_left rfl] at e2'
  exact ⟨rfl, rfl, e1', e2'⟩

theorem fourOf_nodup {n i j : Nat} (hij : i < j) (hjn : j < n) : (fourOf n i j).Nodup := by
  simp only [fourOf, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    (intro h; have := vec_inj hij hjn hij hjn (by decide) (by decide) (by decide) (by decide) h; omega)

theorem fourOf_pair {n i j i' j' : Nat} {v : Vec} (hij : i < j) (hjn : j < n) (hij' : i' < j') (hjn' : j' < n)
    (h1 : v ∈ fourOf n i j) (h2 : v ∈ fourOf n i' j') : i = i' ∧ j = j' := by
  simp only [fourOf, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    (have := vec_inj hij hjn hij' hjn' (by decide) (by decide) (by decide) (by decide) h; exact ⟨this.1, this.2.1⟩)

theorem nodup_flatMap_fourOf (n : Nat) :
    ∀ ps : List (Nat × Nat), ps.Nodup → (∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n) →
      (ps.flatMap fun p => fourOf n p.1 p.2).Nodup
  | [], _, _ => List.nodup_nil
  | p :: ps, hnd, hall => by
    rw [List.flatMap_cons, List.nodup_append]
    rw [List.nodup_cons] at hnd
    have hp := hall p (List.mem_cons_self ..)
    refine ⟨fourOf_nodup hp.1 hp.2,
      nodup_flatMap_fourOf n ps hnd.2 (fun q hq => hall q (List.mem_cons_of_mem p hq)), ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_flatMap] at hb
    obtain ⟨q, hq, haq⟩ := hb
    have hq' := hall q (List.mem_cons_of_mem p hq)
    have hpq := fourOf_pair hp.1 hp.2 hq'.1 hq'.2 ha haq
    have : p = q := Prod.ext hpq.1 hpq.2
    exact hnd.1 (this ▸ hq)

theorem nodup_map_pair (n : Nat) : ∀ m : Nat, ((List.range m).map fun i => (i, n)).Nodup
  | 0 => List.nodup_nil
  | m+1 => by
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨nodup_map_pair n m, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_map, List.mem_range] at ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨i, hi, rfl⟩ := ha
    subst hb
    intro h
    have := congrArg Prod.fst h
    simp at this
    omega

theorem pairsLt_nodup : ∀ n, (pairsLt n).Nodup
  | 0 => List.nodup_nil
  | n+1 => by
    simp only [pairsLt]
    rw [List.nodup_append]
    refine ⟨pairsLt_nodup n, nodup_map_pair n n, ?_⟩
    intro a ha b hb h
    have ha' := mem_pairsLt ha
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    subst h
    simp at ha'

/-- HAUPTSATZ 3 (allgemein): keine Ecke kommt doppelt vor. -/
theorem roots'_nodup (n : Nat) : (roots' n).Nodup :=
  nodup_flatMap_fourOf n (pairsLt n) (pairsLt_nodup n) (fun _ hp => mem_pairsLt hp)

-- Fuer das urspruengliche roots: Nodup auf n = 1..8 per decide.
theorem roots_nodup_bis_8 : ∀ n ∈ List.range' 1 8, (roots n).Nodup := by decide

-- ---------------------------------------------------------------
-- 5. Die Laengenformel auch DIREKT fuer KellyDns roots (ohne Umweg ueber roots'):
--    inneres flatMap ueber j: 4·(m − (i+1)); aeusseres ueber i: Σ 4(n−1−i) = 2n(n−1).
-- ---------------------------------------------------------------
def four (n i j : Nat) : List Vec :=
  [1,-1].flatMap fun si => [1,-1].map fun sj =>
    (List.range n).map fun k => if k == i then si else if k == j then sj else 0
theorem roots_eq (n : Nat) : roots n =
    (List.range n).flatMap fun i => (List.range n).flatMap fun j => if i < j then four n i j else [] := rfl
theorem four_length (n i j : Nat) : (four n i j).length = 4 := rfl

theorem inner_length (n i : Nat) : ∀ m : Nat,
    ((List.range m).flatMap fun j => if i < j then four n i j else []).length = 4 * (m - (i+1))
  | 0 => by simp
  | m+1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, inner_length n i m]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : i < m
    · rw [ite_eq_left h, four_length]; omega
    · rw [ite_eq_right h, List.length_nil]; omega

theorem outer_length (n : Nat) : ∀ m : Nat, m ≤ n →
    ((List.range m).flatMap fun i => (List.range n).flatMap fun j => if i < j then four n i j else []).length
      + 2*(m*m) + 2*m = 4*(m*n)
  | 0, _ => by simp
  | m+1, hm => by
    have ih := outer_length n m (Nat.le_of_succ_le hm)
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [inner_length n m n]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

/-- HAUPTSATZ 1' (allgemein, direkt fuer KellyDns roots): (roots n).length = 2n(n−1). -/
theorem roots_length (n : Nat) : (roots n).length = 2*n*(n-1) := by
  have h := outer_length n n (Nat.le_refl n)
  rw [roots_eq, Nat.mul_sub_one, Nat.mul_assoc]
  omega

theorem roots_length_eq_Vf (n : Nat) : (roots n).length = Vf n := roots_length n

-- ---------------------------------------------------------------
-- Zusammenfassung als ein Satz
-- ---------------------------------------------------------------
theorem Dn_Ecken_allgemein (n : Nat) :
    (roots' n).length = Vf n ∧ (roots' n).Nodup ∧
    ∀ v ∈ roots' n, v.length = n ∧ dot v v = 2 ∧ (v.filter (· != 0)).length = 2 :=
  ⟨roots'_length_eq_Vf n, roots'_nodup n, roots'_elems n⟩

/-- Fuer KellyDns roots: Formel und Elementeigenschaften allgemein (Nodup dort nur bis 8). -/
theorem Dn_Ecken_allgemein_roots (n : Nat) :
    (roots n).length = Vf n ∧
    ∀ v ∈ roots n, v.length = n ∧ dot v v = 2 ∧ (v.filter (· != 0)).length = 2 :=
  ⟨roots_length_eq_Vf n, roots_elems n⟩

#print axioms mem_pairsLt
#print axioms foldl_add_shift
#print axioms ite_lt_succ
#print axioms ite_nested
#print axioms sum_indicator
#print axioms dot_vec_self
#print axioms ite_lt_succ_nat
#print axioms filter_single_len
#print axioms count_indicator
#print axioms count_vec
#print axioms vec_length
#print axioms vec_get?
#print axioms hit
#print axioms sign_sq
#print axioms fourOf_nodup
#print axioms fourOf_pair
#print axioms nodup_flatMap_fourOf
#print axioms nodup_map_pair
#print axioms pairsLt_nodup
#print axioms pairsLt_length
#print axioms roots'_length
#print axioms roots'_length_eq_Vf
#print axioms inner_length
#print axioms outer_length
#print axioms roots_length
#print axioms roots_length_eq_Vf
#print axioms roots_roots'_gleich_bis_8
#print axioms roots'_4_5_6
#print axioms mem_roots'
#print axioms mem_roots
#print axioms roots'_elems
#print axioms roots_elems
#print axioms vec_inj
#print axioms roots'_nodup
#print axioms roots_nodup_bis_8
#print axioms Dn_Ecken_allgemein
#print axioms Dn_Ecken_allgemein_roots

end DnFormelAllgemein
