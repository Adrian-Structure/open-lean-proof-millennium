/-
  DnKantenAllgemein.lean — 23.10.2026, Anna (Fable 5.1), auf Robertos Auftrag.
  Lean 4.34.1, nur Kern: import Std, kein Mathlib. Kein sorry, kein native_decide, kein grind,
  kein Classical.choice. Verwendet: decide, omega, simp only, induction/strukturelle Rekursion,
  rcases/obtain, rfl, ac_rfl, Core-List-Lemmata (range_succ, filter_append, filter_map, filter_congr,
  zipWith_map, zipWith_self, zipWith_comm_of_comm, getElem!_cons_zero/succ, getElem!_pos, getElem_mem …).

  Ausgangslage: DnFormelAllgemein.lean hat V(n) = 2n(n−1) allgemein; die Kantenformel
  E(n) = 4n(n−1)(n−2) (Strang.Ef) traf die Geometrie bisher nur fuer n = 4, 5, 6 per decide.
  Diese Datei schliesst die Luecke fuer E(n) ALLGEMEIN. Definitionen (roots', vec, fourOf, pairsLt,
  dot) sind woertlich aus DnFormelAllgemein.lean kopiert (nicht importiert — alles in einer Datei).

  Inhalt:
    1. ADJAZENZ (allgemein, alle n, i<j<n, i'<j'<n, Vorzeichen ±1)         [adj_iff]
       dot (vec n i j si sj) (vec n i' j' si' sj') = 1  ⇔  Traeger teilen genau einen Index
       und die Vorzeichen dort sind gleich:
         (i=i' ∧ j≠j' ∧ si=si') ∨ (i=j' ∧ si=sj') ∨ (j=i' ∧ sj=si') ∨ (j=j' ∧ i≠i' ∧ sj=sj').
       Dazu: disjunkte Traeger → dot = 0 [dot_disjunkt]; gleicher Traeger → dot = si·si'+sj·sj'
       ∈ {2, 0, −2} [dot_gleicher_traeger]; genau ein gemeinsamer Index → dot = Vorzeichenprodukt
       dort, also ±1 [dot_ein_gemeinsamer]. Grundlage: geschlossene Formel [dot_vec_vec] fuer das
       Skalarprodukt ueber die List.range-Summe [sum_pair] (wie roots'_elems in DnFormelAllgemein).
    2. GRAD (allgemein, alle n): jede Wurzel v ∈ roots' n hat genau 4(n−2) Nachbarn   [grad_allgemein]
       Weg: pro Positionspaar (i',j') sind genau 2 der 4 Vorzeichenwurzeln adjazent, wenn der Traeger
       genau einen Index mit {i,j} teilt, sonst 0 [cnt_val]; Summe ueber die Paarliste = 2·#(solche
       Paare) [deg_flatMap]; #(Paare in pairsLt m, die genau einen Index teilen) + [j<m]·2
       = [i<m](m−1) + [j<m](m−1) per Induktion ueber m [pair_count], also 2(n−2) fuer m = n.
       Gegenprobe per decide fuer n = 2..7 [grad_bis_7].
    3. KANTEN (allgemein, alle n): (kanten n).length = 4n(n−1)(n−2) = Ef n         [kanten_allgemein]
       kanten n = Positionspaare p<q in roots' n mit dot = 1 (wie Strang.pairsOf, dot statt distSq).
       Weg: Gradsumme = 2n(n−1)·4(n−2) [gradsumme_allgemein]; abstrakte doppelte Abzaehlung fuer
       symmetrische, irreflexive Relationen auf Indizes: Σ_p #{q : r p q} = 2·#{(p,q), p<q : r p q}
       [S_eq_two_T]; Uebersetzung Listenform ↔ Indexform [map_eq_range_map, filter_length_eq_range];
       Gradsumme = 2·E [gradsumme_eq_zwei_kanten]; Faktor 2 kuerzen (ac_rfl + omega).
       Gegenproben per decide: Werte 0,0,24,96,240,480 (n = 1..6) [kanten_werte], = Ef bis n = 7
       [kanten_bis_7], gleiche Anzahl wie die unabhaengige Paarliste pairsOf (a<b) bis n = 6
       [kanten_eq_pairsOf_bis_6].
    4. ZUSATZ DREIECKE — NUR PER DECIDE (n = 3..6), KEIN ALLSATZ: jede Kante liegt in genau 2n−5
       Dreiecken [kante_in_2n_minus_5_dreiecken_bis_6]; Dreieckszahl 8, 96, 400, 1120 = Tf n
       [dreiecke_werte, dreiecke_eq_Tf_bis_6]. Offen: der Allsatz (gemeinsame Nachbarn einer Kante
       allgemein charakterisieren: 2(n−3) Wurzeln ueber dem gemeinsamen Index + 1 ueber den beiden
       anderen Indizes).
  Hinweis zur Technik: omega auf Zielen der Form A ↔ B oder auf Hypothesen ¬(A ∧ B) zieht
  Classical.choice (Frontend benutzt Classical.propDecidable beim Negieren). Deshalb werden
  zusammengesetzte Bedingungen (teiltGenauEinen) per Hand mit decide_eq_true / of_decide_eq_true
  aufgeloest und ↔-Umformungen durch das Lemma ite_lt_succ_of_ne ersetzt. Ein nacktes `simp`
  zieht in cnt_val ebenfalls Classical.choice; dort steht eine explizite klassikfreie simp-only-Liste.
  Alle Saetze: Axiome hoechstens [propext, Quot.sound] (siehe #print axioms am Ende und
  DnKantenAllgemein.pruefprotokoll.log).
-/
import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DnKantenAllgemein

abbrev Vec := List Int
def dot (a b : Vec) : Int := (List.zipWith (·*·) a b).foldl (·+·) 0
def vec (n i j : Nat) (si sj : Int) : Vec :=
  (List.range n).map fun k => if k = i then si else if k = j then sj else 0
def fourOf (n i j : Nat) : List Vec :=
  [vec n i j 1 1, vec n i j 1 (-1), vec n i j (-1) 1, vec n i j (-1) (-1)]
def pairsLt : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => pairsLt n ++ (List.range n).map fun i => (i, n)
def roots' (n : Nat) : List Vec := (pairsLt n).flatMap fun p => fourOf n p.1 p.2
def Vf (n : Nat) : Nat := 2*n*(n-1)
def Ef (n : Nat) : Nat := 4*n*(n-1)*(n-2)

-- Summe eines Zwei-Traeger-Vektors gegen eine beliebige Gewichtsfunktion g.
theorem sum_pair (i j : Nat) (hij : i ≠ j) (si sj : Int) (g : Nat → Int) : ∀ m : Nat,
    ((List.range m).map fun k => (if k = i then si else if k = j then sj else 0) * g k).foldl (·+·) 0
      = (if i < m then si * g i else 0) + (if j < m then sj * g j else 0)
  | 0 => by simp
  | m+1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, sum_pair i j hij si sj g m]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    by_cases h1 : m = i
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl m), ite_eq_left (Nat.lt_succ_self m)]
      by_cases hj : j < m
      · rw [ite_eq_left hj, ite_eq_left (Nat.lt_succ_of_lt hj)]; omega
      · rw [ite_eq_right hj, ite_eq_right (show ¬ j < m+1 by omega)]; omega
    · rw [ite_eq_right h1]
      by_cases h2 : m = j
      · subst h2
        rw [ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl m), ite_eq_left (Nat.lt_succ_self m)]
        by_cases hi : i < m
        · rw [ite_eq_left hi, ite_eq_left (Nat.lt_succ_of_lt hi)]; omega
        · rw [ite_eq_right hi, ite_eq_right (show ¬ i < m+1 by omega)]; omega
      · rw [ite_eq_right h2, Int.zero_mul, Int.add_zero]
        by_cases hi : i < m
        · rw [ite_eq_left hi, ite_eq_left (Nat.lt_succ_of_lt hi)]
          by_cases hj : j < m
          · rw [ite_eq_left hj, ite_eq_left (Nat.lt_succ_of_lt hj)]
          · rw [ite_eq_right hj, ite_eq_right (show ¬ j < m+1 by omega)]
        · rw [ite_eq_right hi, ite_eq_right (show ¬ i < m+1 by omega)]
          by_cases hj : j < m
          · rw [ite_eq_left hj, ite_eq_left (Nat.lt_succ_of_lt hj)]
          · rw [ite_eq_right hj, ite_eq_right (show ¬ j < m+1 by omega)]

/-- Das Skalarprodukt zweier Wurzeln in geschlossener Form. -/
theorem dot_vec_vec {n i j : Nat} {si sj : Int} (hij : i < j) (hjn : j < n) (i' j' : Nat) (si' sj' : Int) :
    dot (vec n i j si sj) (vec n i' j' si' sj') =
      si * (if i = i' then si' else if i = j' then sj' else 0) +
      sj * (if j = i' then si' else if j = j' then sj' else 0) := by
  unfold dot vec
  rw [List.zipWith_map, List.zipWith_self,
    sum_pair i j (Nat.ne_of_lt hij) si sj (fun k => if k = i' then si' else if k = j' then sj' else 0) n,
    ite_eq_left (Nat.lt_trans hij hjn), ite_eq_left hjn]

-- Vorzeichenrechnung
theorem sign_mul_eq_one {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) : s * t = 1 ↔ s = t := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> decide
theorem sign_mul_pm {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) : s * t = 1 ∨ s * t = -1 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> decide
theorem sign_sum_ne_one {s t u v : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) : s * t + u * v ≠ 1 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
theorem sign_sum_values {s t u v : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) : s * t + u * v = 2 ∨ s * t + u * v = 0 ∨ s * t + u * v = -2 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

-- ---------------------------------------------------------------
-- 1. Charakterisierung der Adjazenz
-- ---------------------------------------------------------------
/-- Disjunkte Traeger: dot = 0. -/
theorem dot_disjunkt {n i j i' j' : Nat} {si sj si' sj' : Int} (hij : i < j) (hjn : j < n)
    (h1 : i ≠ i') (h2 : i ≠ j') (h3 : j ≠ i') (h4 : j ≠ j') :
    dot (vec n i j si sj) (vec n i' j' si' sj') = 0 := by
  rw [dot_vec_vec hij hjn, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  simp

/-- Gleicher Traeger: dot = si·si' + sj·sj' ∈ {2, 0, −2}. -/
theorem dot_gleicher_traeger {n i j : Nat} {si sj si' sj' : Int} (hij : i < j) (hjn : j < n)
    (hsi : si = 1 ∨ si = -1) (hsj : sj = 1 ∨ sj = -1) (hsi' : si' = 1 ∨ si' = -1) (hsj' : sj' = 1 ∨ sj' = -1) :
    dot (vec n i j si sj) (vec n i j si' sj') = si * si' + sj * sj' ∧
    (dot (vec n i j si sj) (vec n i j si' sj') = 2 ∨ dot (vec n i j si sj) (vec n i j si' sj') = 0 ∨
     dot (vec n i j si sj) (vec n i j si' sj') = -2) := by
  have h : dot (vec n i j si sj) (vec n i j si' sj') = si * si' + sj * sj' := by
    rw [dot_vec_vec hij hjn, ite_eq_left rfl, ite_eq_right (Nat.ne_of_gt hij), ite_eq_left rfl]
  exact ⟨h, h ▸ sign_sum_values hsi hsi' hsj hsj'⟩

/-- Genau ein gemeinsamer Index: dot = Produkt der beiden Vorzeichen dort, also ±1. -/
theorem dot_ein_gemeinsamer {n i j i' j' : Nat} {si sj si' sj' : Int} (hij : i < j) (hjn : j < n) (hij' : i' < j')
    (hsi : si = 1 ∨ si = -1) (hsj : sj = 1 ∨ sj = -1) (hsi' : si' = 1 ∨ si' = -1) (hsj' : sj' = 1 ∨ sj' = -1) :
    (i = i' ∧ j ≠ j' → dot (vec n i j si sj) (vec n i' j' si' sj') = si * si') ∧
    (i = j' → dot (vec n i j si sj) (vec n i' j' si' sj') = si * sj') ∧
    (j = i' → dot (vec n i j si sj) (vec n i' j' si' sj') = sj * si') ∧
    (j = j' ∧ i ≠ i' → dot (vec n i j si sj) (vec n i' j' si' sj') = sj * sj') ∧
    ((i = i' ∧ j ≠ j') ∨ i = j' ∨ j = i' ∨ (j = j' ∧ i ≠ i') →
      dot (vec n i j si sj) (vec n i' j' si' sj') = 1 ∨ dot (vec n i j si sj) (vec n i' j' si' sj') = -1) := by
  rw [dot_vec_vec hij hjn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h4⟩
    subst h1
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right h4]; simp
  · intro h2
    subst h2
    rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · intro h3
    subst h3
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; simp
  · rintro ⟨h4, h1⟩
    subst h4
    rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; simp
  · rintro (⟨h1, h4⟩ | h2 | h3 | ⟨h4, h1⟩)
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right h4]; simp; exact sign_mul_pm hsi hsi'
    · subst h2
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
      exact sign_mul_pm hsi hsj'
    · subst h3
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; simp; exact sign_mul_pm hsj hsi'
    · subst h4
      rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; simp
      exact sign_mul_pm hsj hsj'

/-- SATZ 1 (allgemein): dot = 1 genau dann, wenn die Traeger genau einen Index gemeinsam haben
    und die Vorzeichen dort gleich sind. -/
theorem adj_iff {n i j i' j' : Nat} {si sj si' sj' : Int}
    (hij : i < j) (hjn : j < n) (hij' : i' < j')
    (hsi : si = 1 ∨ si = -1) (hsj : sj = 1 ∨ sj = -1) (hsi' : si' = 1 ∨ si' = -1) (hsj' : sj' = 1 ∨ sj' = -1) :
    dot (vec n i j si sj) (vec n i' j' si' sj') = 1 ↔
      (i = i' ∧ j ≠ j' ∧ si = si') ∨ (i = j' ∧ si = sj') ∨ (j = i' ∧ sj = si') ∨ (j = j' ∧ i ≠ i' ∧ sj = sj') := by
  rw [dot_vec_vec hij hjn]
  by_cases h1 : i = i'
  · subst h1
    by_cases h4 : j = j'
    · subst h4
      rw [ite_eq_left rfl, ite_eq_right (Nat.ne_of_gt hij), ite_eq_left rfl]
      constructor
      · intro h; exact absurd h (sign_sum_ne_one hsi hsi' hsj hsj')
      · rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩) <;> omega
    · have h2 : i ≠ j' := by omega
      have h3 : j ≠ i := by omega
      rw [ite_eq_left rfl, ite_eq_right h3, ite_eq_right h4, ]
      simp only [Int.mul_zero, Int.add_zero]
      rw [sign_mul_eq_one hsi hsi']
      constructor
      · intro h; exact Or.inl ⟨trivial, h4, h⟩
      · rintro (⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩)
        · exact h
        · exact absurd h h2
        · exact absurd h h3
        · exact absurd h h4
  · by_cases h4 : j = j'
    · subst h4
      have h2 : i ≠ j := Nat.ne_of_lt hij
      have h3 : j ≠ i' := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl, ]
      simp only [Int.mul_zero, Int.zero_add]
      rw [sign_mul_eq_one hsj hsj']
      constructor
      · intro h; exact Or.inr (Or.inr (Or.inr ⟨trivial, h1, h⟩))
      · rintro (⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩)
        · exact absurd h h1
        · exact absurd h h2
        · exact absurd h h3
        · exact h
    · by_cases h2 : i = j'
      · subst h2
        have h3 : j ≠ i' := by omega
        rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right h3, ite_eq_right h4, ]
        simp only [Int.mul_zero, Int.add_zero]
        rw [sign_mul_eq_one hsi hsj']
        constructor
        · intro h; exact Or.inr (Or.inl ⟨trivial, h⟩)
        · rintro (⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩)
          · exact absurd h h1
          · exact h
          · exact absurd h h3
          · exact absurd h h4
      · by_cases h3 : j = i'
        · subst h3
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl, ]
          simp only [Int.mul_zero, Int.zero_add]
          rw [sign_mul_eq_one hsj hsi']
          constructor
          · intro h; exact Or.inr (Or.inr (Or.inl ⟨trivial, h⟩))
          · rintro (⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _, _⟩)
            · exact absurd h h1
            · exact absurd h h2
            · exact h
            · exact absurd h h4
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
          simp only [Int.mul_zero, Int.add_zero]
          constructor
          · intro h; exact absurd h (by decide)
          · rintro (⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩)
            · exact absurd h h1
            · exact absurd h h2
            · exact absurd h h3
            · exact absurd h h4


-- ---------------------------------------------------------------
-- 2. Grad: jede Wurzel hat genau 4(n−2) Nachbarn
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

/-- Das Positionspaar p teilt mit {i, j} genau einen Index (i < j, p.1 < p.2 vorausgesetzt). -/
def teiltGenauEinen (i j : Nat) (p : Nat × Nat) : Bool :=
  decide ((i = p.1 ∨ i = p.2 ∨ j = p.1 ∨ j = p.2) ∧ ¬(i = p.1 ∧ j = p.2))

set_option linter.unusedSimpArgs false in
/-- Zu einem Positionspaar (i', j') sind genau 2 der 4 Vorzeichenwurzeln adjazent, wenn der
    Traeger genau einen Index mit {i, j} teilt, sonst 0. -/
theorem cnt_val {n i j i' j' : Nat} {si sj : Int} (hij : i < j) (hjn : j < n) (hij' : i' < j')
    (hsi : si = 1 ∨ si = -1) (hsj : sj = 1 ∨ sj = -1) :
    ((fourOf n i' j').filter fun w => dot (vec n i j si sj) w == 1).length =
      if teiltGenauEinen i j (i', j') = true then 2 else 0 := by
  simp only [fourOf, List.filter_cons, List.filter_nil, dot_vec_vec hij hjn, teiltGenauEinen, decide_eq_true_eq]
  -- Nur klassikfreie simp-Lemmata/simprocs (ein nacktes `simp` zieht hier Classical.choice).
  by_cases h1 : i = i'
  · subst h1
    by_cases h4 : j = j'
    · subst h4
      have h2 : ¬ i = j := Nat.ne_of_lt hij
      have h3 : ¬ j = i := Nat.ne_of_gt hij
      rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> simp only [h2, h3, Int.reduceMul, Int.reduceAdd, Int.reduceNeg, Int.reduceBEq, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_nil, eq_self_iff_true, true_or, false_or, or_false, or_true, and_true, true_and, and_false, false_and, not_true, not_false_eq_true]
    · have h2 : ¬ i = j' := by omega
      have h3 : ¬ j = i := by omega
      rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> simp only [h2, h3, h4, Int.reduceMul, Int.reduceAdd, Int.reduceNeg, Int.reduceBEq, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_nil, eq_self_iff_true, true_or, false_or, or_false, or_true, and_true, true_and, and_false, false_and, not_true, not_false_eq_true]
  · by_cases h4 : j = j'
    · subst h4
      have h2 : ¬ i = j := Nat.ne_of_lt hij
      have h3 : ¬ j = i' := by omega
      rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> simp only [h1, h2, h3, Int.reduceMul, Int.reduceAdd, Int.reduceNeg, Int.reduceBEq, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_nil, eq_self_iff_true, true_or, false_or, or_false, or_true, and_true, true_and, and_false, false_and, not_true, not_false_eq_true]
    · by_cases h2 : i = j'
      · subst h2
        have h3 : ¬ j = i' := by omega
        rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> simp only [h1, h3, h4, Int.reduceMul, Int.reduceAdd, Int.reduceNeg, Int.reduceBEq, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_nil, eq_self_iff_true, true_or, false_or, or_false, or_true, and_true, true_and, and_false, false_and, not_true, not_false_eq_true]
      · by_cases h3 : j = i'
        · subst h3
          rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> simp only [h1, h2, h4, Int.reduceMul, Int.reduceAdd, Int.reduceNeg, Int.reduceBEq, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_nil, eq_self_iff_true, true_or, false_or, or_false, or_true, and_true, true_and, and_false, false_and, not_true, not_false_eq_true]
        · rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> simp only [h1, h2, h3, h4, Int.reduceMul, Int.reduceAdd, Int.reduceNeg, Int.reduceBEq, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_nil, eq_self_iff_true, true_or, false_or, or_false, or_true, and_true, true_and, and_false, false_and, not_true, not_false_eq_true]

/-- Nachbarn ueber einer Paarliste: 2 × Anzahl der Paare, die genau einen Index teilen. -/
theorem deg_flatMap {n i j : Nat} {si sj : Int} (hij : i < j) (hjn : j < n)
    (hsi : si = 1 ∨ si = -1) (hsj : sj = 1 ∨ sj = -1) :
    ∀ ps : List (Nat × Nat), (∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n) →
      ((ps.flatMap fun p => fourOf n p.1 p.2).filter fun w => dot (vec n i j si sj) w == 1).length
        = 2 * (ps.filter (teiltGenauEinen i j)).length
  | [], _ => rfl
  | p :: ps, hall => by
    have hp := hall p (List.mem_cons_self ..)
    rw [List.flatMap_cons, List.filter_append, List.length_append,
      deg_flatMap hij hjn hsi hsj ps (fun q hq => hall q (List.mem_cons_of_mem p hq)),
      cnt_val hij hjn hp.1 hsi hsj, List.filter_cons]
    by_cases h : teiltGenauEinen i j p = true
    · rw [ite_eq_left h, ite_eq_left h, List.length_cons]; omega
    · rw [ite_eq_right h, ite_eq_right h]; omega

-- Zaehlung der Paare (i', m), i' < m', die genau einen Index mit {i, j} teilen.
-- (Bewusst ohne omega auf zusammengesetzten Negationen: omega wuerde dort Classical.choice ziehen.)
theorem inner_step (P : Nat × Nat → Bool) (m m' : Nat) :
    (((List.range (m'+1)).map fun i' => (i', m)).filter P).length =
      (((List.range m').map fun i' => (i', m)).filter P).length + (if P (m', m) = true then 1 else 0) := by
  rw [List.range_succ, List.map_append, List.filter_append, List.length_append]
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
  split <;> simp

theorem ite_lt_succ_of_ne {i m : Nat} (h : i ≠ m) (a : Nat) :
    (if i < m+1 then a else 0) = (if i < m then a else 0) := by
  by_cases hl : i < m
  · rw [ite_eq_left hl, ite_eq_left (Nat.lt_succ_of_lt hl)]
  · rw [ite_eq_right hl, ite_eq_right (show ¬ i < m+1 by omega)]

theorem inner_count_i (i j : Nat) (hij : i < j) : ∀ m' : Nat, m' ≤ i →
    (((List.range m').map fun i' => (i', i)).filter (teiltGenauEinen i j)).length = m'
  | 0, _ => by simp
  | m'+1, h => by
    rw [inner_step, inner_count_i i j hij m' (Nat.le_of_succ_le h)]
    have hc : teiltGenauEinen i j (m', i) = true :=
      decide_eq_true ⟨Or.inr (Or.inl rfl), fun h' => absurd h'.1 (show i ≠ m' by omega)⟩
    rw [ite_eq_left hc]

theorem inner_count_j (i j : Nat) (hij : i < j) : ∀ m' : Nat, m' ≤ j →
    (((List.range m').map fun i' => (i', j)).filter (teiltGenauEinen i j)).length
      = m' - (if i < m' then 1 else 0)
  | 0, _ => by simp
  | m'+1, h => by
    rw [inner_step, inner_count_j i j hij m' (Nat.le_of_succ_le h)]
    by_cases hi : i = m'
    · have hc : ¬ teiltGenauEinen i j (m', j) = true := fun hc =>
        (of_decide_eq_true hc).2 ⟨hi, rfl⟩
      rw [ite_eq_right hc, ite_eq_right (show ¬ i < m' by omega), ite_eq_left (show i < m'+1 by omega)]
      omega
    · have hc : teiltGenauEinen i j (m', j) = true :=
        decide_eq_true ⟨Or.inr (Or.inr (Or.inr rfl)), fun h' => hi h'.1⟩
      rw [ite_eq_left hc, ite_lt_succ_of_ne hi]
      by_cases hl : i < m'
      · rw [ite_eq_left hl]; omega
      · rw [ite_eq_right hl]; omega

theorem inner_count_other (i j m : Nat) (hij : i < j) (hmi : m ≠ i) (hmj : m ≠ j) : ∀ m' : Nat,
    (((List.range m').map fun i' => (i', m)).filter (teiltGenauEinen i j)).length
      = (if i < m' then 1 else 0) + (if j < m' then 1 else 0)
  | 0 => by simp
  | m'+1 => by
    rw [inner_step, inner_count_other i j m hij hmi hmj m']
    by_cases hi : i = m'
    · have hc : teiltGenauEinen i j (m', m) = true :=
        decide_eq_true ⟨Or.inl hi, fun h' => hmj h'.2.symm⟩
      have hj : j ≠ m' := by omega
      rw [ite_eq_left hc, ite_lt_succ_of_ne hj, ite_eq_right (show ¬ i < m' by omega),
        ite_eq_left (show i < m'+1 by omega)]
      omega
    · by_cases hj : j = m'
      · have hc : teiltGenauEinen i j (m', m) = true :=
          decide_eq_true ⟨Or.inr (Or.inr (Or.inl hj)), fun h' => hi h'.1⟩
        rw [ite_eq_left hc, ite_lt_succ_of_ne hi, ite_eq_right (show ¬ j < m' by omega),
          ite_eq_left (show j < m'+1 by omega)]
      · have hc : ¬ teiltGenauEinen i j (m', m) = true := fun hc => by
          rcases (of_decide_eq_true hc).1 with h1 | h1 | h1 | h1
          · exact hi h1
          · exact hmi h1.symm
          · exact hj h1
          · exact hmj h1.symm
        rw [ite_eq_right hc, ite_lt_succ_of_ne hi, ite_lt_succ_of_ne hj]
        omega

/-- Anzahl der Paare in pairsLt m, die genau einen Index mit {i, j} teilen:
    0 fuer m ≤ i, m−1 fuer i < m ≤ j, 2(m−2) fuer j < m. -/
theorem pair_count (i j : Nat) (hij : i < j) : ∀ m : Nat,
    ((pairsLt m).filter (teiltGenauEinen i j)).length + (if j < m then 2 else 0)
      = (if i < m then m-1 else 0) + (if j < m then m-1 else 0)
  | 0 => by simp [pairsLt]
  | m+1 => by
    have ih := pair_count i j hij m
    rw [pairsLt, List.filter_append, List.length_append]
    by_cases hmi : m = i
    · subst hmi
      rw [inner_count_i m j hij m (Nat.le_refl m)]
      have hj : ¬ j < m := by omega
      have hj' : ¬ j < m+1 := by omega
      simp only [ite_eq_right (Nat.lt_irrefl m), ite_eq_right hj] at ih
      simp only [ite_eq_right hj', ite_eq_left (Nat.lt_succ_self m)]
      omega
    · by_cases hmj : m = j
      · subst hmj
        rw [inner_count_j i m hij m (Nat.le_refl m)]
        simp only [ite_eq_right (Nat.lt_irrefl m), ite_eq_left hij] at ih
        simp only [ite_eq_left (Nat.lt_succ_self m), ite_eq_left (Nat.lt_succ_of_lt hij), ite_eq_left hij]
        omega
      · rw [inner_count_other i j m hij hmi hmj m]
        -- (kein omega auf ↔-Zielen: dort wuerde omega Classical.choice ziehen)
        simp only [ite_lt_succ_of_ne (fun h => hmi h.symm), ite_lt_succ_of_ne (fun h => hmj h.symm)]
        by_cases hi : i < m
        · by_cases hj : j < m
          · simp only [ite_eq_left hi, ite_eq_left hj] at ih ⊢; omega
          · simp only [ite_eq_left hi, ite_eq_right hj] at ih ⊢; omega
        · have hj : ¬ j < m := by omega
          simp only [ite_eq_right hi, ite_eq_right hj] at ih ⊢; omega

/-- SATZ 2 (allgemein): jede Wurzel von D_n hat genau 4(n−2) Nachbarn (dot = 1). -/
theorem grad_allgemein (n : Nat) :
    ∀ v ∈ roots' n, ((roots' n).filter fun w => dot v w == 1).length = 4*(n-2) := by
  intro v hv
  obtain ⟨i, j, si, sj, hij, hjn, hsi, hsj, rfl⟩ := mem_roots' hv
  unfold roots'
  rw [deg_flatMap hij hjn hsi hsj (pairsLt n) (fun p hp => mem_pairsLt hp)]
  have h := pair_count i j hij n
  rw [ite_eq_left (Nat.lt_trans hij hjn), ite_eq_left hjn, ite_eq_left hjn] at h
  omega

-- Gegenprobe per decide fuer n = 2..7.
theorem grad_bis_7 : ((List.range' 2 6).all fun n =>
    (roots' n).all fun v => ((roots' n).filter fun w => dot v w == 1).length == 4*(n-2)) = true := by decide

-- ---------------------------------------------------------------
-- 3. Kantenzahl: Gradsumme = 2E, also E(n) = 4n(n−1)(n−2) = Ef n
-- ---------------------------------------------------------------
-- Eckenzahl (woertlich aus DnFormelAllgemein.lean)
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
theorem roots'_length (n : Nat) : (roots' n).length = 2*n*(n-1) := by
  have h1 := pairsLt_length n
  have h2 := flatMap_fourOf_length n (pairsLt n)
  unfold roots'
  rw [Nat.mul_assoc]
  omega

/-- Gradliste und Gradsumme (= Anzahl geordneter adjazenter Paare). -/
def grade (n : Nat) : List Nat := (roots' n).map fun v => ((roots' n).filter fun w => dot v w == 1).length
def gradsumme (n : Nat) : Nat := (grade n).sum
/-- Adjazenz ueber Positionen in einer Eckenliste. -/
def adjIdx (L : List Vec) (p q : Nat) : Bool := dot L[p]! L[q]! == 1
/-- Die Kanten als Positionspaare p < q (wie Strang.pairsOf, nur mit dot = 1 statt Abstandsquadrat 2). -/
def kanten (n : Nat) : List (Nat × Nat) :=
  (pairsLt (roots' n).length).filter fun pq => adjIdx (roots' n) pq.1 pq.2

theorem sum_const : ∀ (L : List Vec) (f : Vec → Nat) (c : Nat), (∀ v ∈ L, f v = c) → (L.map f).sum = L.length * c
  | [], _, _, _ => by simp
  | v :: L, f, c, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, h v (List.mem_cons_self ..),
      sum_const L f c (fun w hw => h w (List.mem_cons_of_mem v hw))]
    simp only [Nat.add_mul, Nat.one_mul]; omega

/-- SATZ 3a (allgemein): Gradsumme = 2n(n−1)·4(n−2). -/
theorem gradsumme_allgemein (n : Nat) : gradsumme n = 2*n*(n-1) * (4*(n-2)) := by
  unfold gradsumme grade
  rw [sum_const (roots' n) _ (4*(n-2)) (grad_allgemein n), roots'_length]

-- Abstrakte doppelte Abzaehlung: fuer eine symmetrische, auf 0..M−1 irreflexive Relation r auf Indizes gilt
--   Σ_{p<M} #{q<M : r p q} = 2 · #{(p,q) ∈ pairsLt M : r p q}.
def S (r : Nat → Nat → Bool) (M : Nat) : Nat :=
  ((List.range M).map fun p => ((List.range M).filter fun q => r p q).length).sum
def T (r : Nat → Nat → Bool) (M : Nat) : Nat := ((pairsLt M).filter fun pq => r pq.1 pq.2).length

theorem sum_map_add : ∀ (l : List Nat) (f g : Nat → Nat), (l.map fun p => f p + g p).sum = (l.map f).sum + (l.map g).sum
  | [], _, _ => rfl
  | x :: l, f, g => by
    simp only [List.map_cons, List.sum_cons, sum_map_add l f g]; omega

theorem sum_ite_eq_length_filter : ∀ (l : List Nat) (f : Nat → Bool),
    (l.map fun p => if f p = true then 1 else 0).sum = (l.filter f).length
  | [], _ => rfl
  | x :: l, f => by
    rw [List.map_cons, List.sum_cons, sum_ite_eq_length_filter l f, List.filter_cons]
    by_cases h : f x = true
    · rw [ite_eq_left h, ite_eq_left h, List.length_cons]; omega
    · rw [ite_eq_right h, ite_eq_right h]; omega

theorem filter_range_succ (f : Nat → Bool) (M : Nat) :
    ((List.range (M+1)).filter f).length = ((List.range M).filter f).length + (if f M = true then 1 else 0) := by
  rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  by_cases h : f M = true
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem sum_singleton (g : Nat → Nat) (M : Nat) : ([M].map g).sum = g M := by simp

theorem T_succ (r : Nat → Nat → Bool) (M : Nat) :
    T r (M+1) = T r M + ((List.range M).filter fun q => r q M).length := by
  unfold T
  rw [pairsLt, List.filter_append, List.length_append, List.filter_map, List.length_map]
  rfl

theorem S_succ (r : Nat → Nat → Bool) (hsymm : ∀ p q, r p q = r q p) (M : Nat) (hM : r M M = false) :
    S r (M+1) = S r M + 2 * ((List.range M).filter fun q => r q M).length := by
  unfold S
  have key : ∀ p, ((List.range (M+1)).filter fun q => r p q).length
      = ((List.range M).filter fun q => r p q).length + (if r p M = true then 1 else 0) :=
    fun p => filter_range_succ (fun q => r p q) M
  simp only [key]
  rw [List.range_succ, List.map_append, List.sum_append_nat, sum_singleton, sum_map_add,
    sum_ite_eq_length_filter, hM]
  have hc : ((List.range M).filter fun q => r M q) = (List.range M).filter fun q => r q M :=
    List.filter_congr (fun q _ => hsymm M q)
  rw [hc]
  simp only [Bool.false_eq_true, ite_false]
  omega

theorem S_eq_two_T (r : Nat → Nat → Bool) (hsymm : ∀ p q, r p q = r q p) :
    ∀ M, (∀ p, p < M → r p p = false) → S r M = 2 * T r M
  | 0, _ => rfl
  | M+1, h => by
    rw [S_succ r hsymm M (h M (Nat.lt_succ_self M)), T_succ,
      S_eq_two_T r hsymm M (fun p hp => h p (Nat.lt_succ_of_lt hp))]
    omega

-- Uebersetzung Listenform ↔ Indexform
theorem map_eq_range_map : ∀ (L : List Vec) (g : Vec → Nat),
    L.map g = (List.range L.length).map fun p => g L[p]!
  | [], _ => rfl
  | a :: L, g => by
    rw [List.map_cons, map_eq_range_map L g, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [List.getElem!_cons_zero, Function.comp_def, Nat.succ_eq_add_one, List.getElem!_cons_succ]

theorem filter_length_eq_range : ∀ (L : List Vec) (f : Vec → Bool),
    (L.filter f).length = ((List.range L.length).filter fun q => f L[q]!).length
  | [], _ => rfl
  | a :: L, f => by
    rw [List.filter_cons, List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    simp only [List.getElem!_cons_zero, Function.comp_def, Nat.succ_eq_add_one, List.getElem!_cons_succ]
    by_cases h : f a = true
    · rw [ite_eq_left h, ite_eq_left h, List.length_cons, List.length_cons, List.length_map,
        filter_length_eq_range L f]
    · rw [ite_eq_right h, ite_eq_right h, List.length_map, filter_length_eq_range L f]

theorem gradsumme_eq_S (n : Nat) : gradsumme n = S (adjIdx (roots' n)) (roots' n).length := by
  unfold gradsumme grade S adjIdx
  rw [map_eq_range_map]
  simp only [filter_length_eq_range (roots' n)]

theorem dot_comm (a b : Vec) : dot a b = dot b a := by
  unfold dot; rw [List.zipWith_comm_of_comm Int.mul_comm]

-- dot v v = 2 fuer v ∈ roots' n (woertlich aus DnFormelAllgemein: dot_vec_self, hier via dot_vec_vec)
theorem dot_self_eq_two {n : Nat} {v : Vec} (hv : v ∈ roots' n) : dot v v = 2 := by
  obtain ⟨i, j, si, sj, hij, hjn, hsi, hsj, rfl⟩ := mem_roots' hv
  exact (dot_gleicher_traeger hij hjn hsi hsj hsi hsj).1.trans
    (by rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> decide)

theorem adjIdx_symm (L : List Vec) (p q : Nat) : adjIdx L p q = adjIdx L q p := by
  unfold adjIdx; rw [dot_comm]

theorem adjIdx_irrefl (n : Nat) : ∀ p, p < (roots' n).length → adjIdx (roots' n) p p = false := by
  intro p hp
  unfold adjIdx
  rw [getElem!_pos (roots' n) p hp, dot_self_eq_two (List.getElem_mem hp)]
  decide

/-- SATZ 3 (allgemein): die Kantenzahl des D_n-Wurzelgraphen ist 4n(n−1)(n−2) = Ef n. -/
theorem kanten_allgemein (n : Nat) : (kanten n).length = Ef n := by
  have h1 := S_eq_two_T (adjIdx (roots' n)) (adjIdx_symm (roots' n)) (roots' n).length (adjIdx_irrefl n)
  have h2 := gradsumme_eq_S n
  have h3 := gradsumme_allgemein n
  have h4 : 2*n*(n-1)*(4*(n-2)) = 2*(4*n*(n-1)*(n-2)) := by ac_rfl
  have h5 : (kanten n).length = T (adjIdx (roots' n)) (roots' n).length := rfl
  unfold Ef
  omega

theorem kanten_allgemein_eq_Ef (n : Nat) : (kanten n).length = 4*n*(n-1)*(n-2) := kanten_allgemein n

/-- Gradsumme = 2·E(n). -/
theorem gradsumme_eq_zwei_kanten (n : Nat) : gradsumme n = 2 * (kanten n).length := by
  rw [kanten_allgemein, gradsumme_allgemein]
  unfold Ef
  ac_rfl

-- Gegenproben per decide: Kantenzahlen 0, 0, 24, 96, 240, 480 (n = 1..6) und gegen Robertos Ef.
theorem kanten_werte : (List.range' 1 6).map (fun n => (kanten n).length) = [0, 0, 24, 96, 240, 480] := by decide
theorem kanten_bis_7 : ((List.range' 1 7).all fun n => (kanten n).length == Ef n) = true := by decide
-- Unabhaengige Kantenliste wie KellyDn.pairsOf (a < b als Listenordnung): gleiche Anzahl fuer n = 1..6.
def pairsOf (vs : List Vec) : List (Vec × Vec) :=
  vs.flatMap fun a => vs.filterMap fun b => if a < b && (dot a b == 1) then some (a,b) else none
theorem kanten_eq_pairsOf_bis_6 :
    ((List.range' 1 6).all fun n => (pairsOf (roots' n)).length == (kanten n).length) = true := by decide

-- ---------------------------------------------------------------
-- 4. Zusatz (nur per decide, n = 3..6): jede Kante liegt in genau 2n−5 Dreiecken,
--    Dreieckszahl = E(n)(2n−5)/3 = Tf n (Strang). Allsatz offen.
-- ---------------------------------------------------------------
def gemeinsameNachbarn (n : Nat) (pq : Nat × Nat) : Nat :=
  ((List.range (roots' n).length).filter fun k => adjIdx (roots' n) pq.1 k && adjIdx (roots' n) pq.2 k).length
def dreiecke (n : Nat) : Nat :=
  ((kanten n).flatMap fun pq => (List.range (roots' n).length).filterMap fun k =>
    if pq.2 < k && adjIdx (roots' n) pq.1 k && adjIdx (roots' n) pq.2 k then some (pq.1, pq.2, k) else none).length
def Tf (n : Nat) : Nat := 4*n*(n-1)*(n-2)*(2*n-5) / 3
theorem kante_in_2n_minus_5_dreiecken_bis_6 :
    ((List.range' 3 4).all fun n => (kanten n).all fun pq => gemeinsameNachbarn n pq == 2*n-5) = true := by decide
theorem dreiecke_werte : (List.range' 3 4).map dreiecke = [8, 96, 400, 1120] := by decide
theorem dreiecke_eq_Tf_bis_6 : ((List.range' 1 6).all fun n => dreiecke n == Tf n) = true := by decide

-- ---------------------------------------------------------------
-- Zusammenfassung
-- ---------------------------------------------------------------
theorem Dn_Kanten_allgemein (n : Nat) :
    (∀ v ∈ roots' n, ((roots' n).filter fun w => dot v w == 1).length = 4*(n-2)) ∧
    gradsumme n = 2 * (kanten n).length ∧
    (kanten n).length = Ef n :=
  ⟨grad_allgemein n, gradsumme_eq_zwei_kanten n, kanten_allgemein n⟩

#print axioms sum_pair
#print axioms dot_vec_vec
#print axioms dot_disjunkt
#print axioms dot_gleicher_traeger
#print axioms dot_ein_gemeinsamer
#print axioms adj_iff
#print axioms mem_pairsLt
#print axioms mem_roots'
#print axioms cnt_val
#print axioms deg_flatMap
#print axioms inner_step
#print axioms ite_lt_succ_of_ne
#print axioms inner_count_i
#print axioms inner_count_j
#print axioms inner_count_other
#print axioms pair_count
#print axioms grad_allgemein
#print axioms grad_bis_7
#print axioms roots'_length
#print axioms sum_const
#print axioms gradsumme_allgemein
#print axioms sum_map_add
#print axioms sum_ite_eq_length_filter
#print axioms filter_range_succ
#print axioms T_succ
#print axioms S_succ
#print axioms S_eq_two_T
#print axioms map_eq_range_map
#print axioms filter_length_eq_range
#print axioms gradsumme_eq_S
#print axioms dot_comm
#print axioms dot_self_eq_two
#print axioms adjIdx_symm
#print axioms adjIdx_irrefl
#print axioms kanten_allgemein
#print axioms kanten_allgemein_eq_Ef
#print axioms gradsumme_eq_zwei_kanten
#print axioms kanten_werte
#print axioms kanten_bis_7
#print axioms kanten_eq_pairsOf_bis_6
#print axioms kante_in_2n_minus_5_dreiecken_bis_6
#print axioms dreiecke_werte
#print axioms dreiecke_eq_Tf_bis_6
#print axioms Dn_Kanten_allgemein
end DnKantenAllgemein
