import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Strang.lean — Zahlenstrang D5 / D6 / Formeln / verzogenes 24-Zell.
-- Nur Lean-Kern (import Std), nur `decide`, kein native_decide, kein sorry.
-- Vorbild: Main.lean (KARIN, 10.10.2026). Datum: 11.10.2026.
namespace Strang

-- ---------------------------------------------------------------
-- Allgemeines Werkzeug: ganzzahlige Vektoren beliebiger Laenge
-- ---------------------------------------------------------------
abbrev Vec := List Int
def distSq (a b : Vec) : Int := (List.zipWith (fun x y => (x-y)*(x-y)) a b).foldl (·+·) 0
def dot (a b : Vec) : Int := (List.zipWith (·*·) a b).foldl (·+·) 0
-- Alle Vorzeichenmuster der Laenge n (strukturell rekursiv, kernelreduzierbar).
def signs : Nat → List Vec
  | 0 => [[]]
  | n+1 => (signs n).flatMap fun l => [(1:Int)::l, (-1:Int)::l]
-- Kanten = Paare mit Abstandsquadrat 2; Dreiecke/Tetraeder/5-Cliquen aus der jeweils kleineren Stufe.
def edgeOf (vs : List Vec) (i j : Nat) : Bool := distSq (vs[i]!) (vs[j]!) == 2
def pairsOf (vs : List Vec) : List (Nat × Nat) :=
  (List.range vs.length).flatMap fun i => (List.range vs.length).filterMap fun j =>
    if i < j && edgeOf vs i j then some (i,j) else none
def trisOf (vs : List Vec) : List (Nat × Nat × Nat) :=
  (pairsOf vs).flatMap fun (i,j) => (List.range vs.length).filterMap fun k =>
    if j < k && edgeOf vs i k && edgeOf vs j k then some (i,j,k) else none
def tetsOf (vs : List Vec) : List (Nat × Nat × Nat × Nat) :=
  (trisOf vs).flatMap fun (i,j,k) => (List.range vs.length).filterMap fun l =>
    if k < l && edgeOf vs i l && edgeOf vs j l && edgeOf vs k l then some (i,j,k,l) else none
def fivesOf (vs : List Vec) : List (Nat × Nat × Nat × Nat × Nat) :=
  (tetsOf vs).flatMap fun (i,j,k,l) => (List.range vs.length).filterMap fun m =>
    if l < m && edgeOf vs i m && edgeOf vs j m && edgeOf vs k m && edgeOf vs l m then some (i,j,k,l,m) else none

-- ---------------------------------------------------------------
-- 1. D5: alle (±1,±1,0,0,0), 40 Ecken, aufgezaehlt nach Positionspaar i<j und Vorzeichen
-- ---------------------------------------------------------------
def d5 : List Vec := [[1, 1, 0, 0, 0],
  [1, -1, 0, 0, 0],
  [-1, 1, 0, 0, 0],
  [-1, -1, 0, 0, 0],
  [1, 0, 1, 0, 0],
  [1, 0, -1, 0, 0],
  [-1, 0, 1, 0, 0],
  [-1, 0, -1, 0, 0],
  [1, 0, 0, 1, 0],
  [1, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0],
  [-1, 0, 0, -1, 0],
  [1, 0, 0, 0, 1],
  [1, 0, 0, 0, -1],
  [-1, 0, 0, 0, 1],
  [-1, 0, 0, 0, -1],
  [0, 1, 1, 0, 0],
  [0, 1, -1, 0, 0],
  [0, -1, 1, 0, 0],
  [0, -1, -1, 0, 0],
  [0, 1, 0, 1, 0],
  [0, 1, 0, -1, 0],
  [0, -1, 0, 1, 0],
  [0, -1, 0, -1, 0],
  [0, 1, 0, 0, 1],
  [0, 1, 0, 0, -1],
  [0, -1, 0, 0, 1],
  [0, -1, 0, 0, -1],
  [0, 0, 1, 1, 0],
  [0, 0, 1, -1, 0],
  [0, 0, -1, 1, 0],
  [0, 0, -1, -1, 0],
  [0, 0, 1, 0, 1],
  [0, 0, 1, 0, -1],
  [0, 0, -1, 0, 1],
  [0, 0, -1, 0, -1],
  [0, 0, 0, 1, 1],
  [0, 0, 0, 1, -1],
  [0, 0, 0, -1, 1],
  [0, 0, 0, -1, -1]]
theorem d5_vertex_count : d5.length = 40 := by decide
theorem d5_vertices_distinct : d5.Nodup := by decide
-- Jede Ecke hat genau zwei Eintraege ±1 und drei Nullen (Quadratsumme 2, Laenge 5).
theorem d5_shape : d5.all (fun v => v.length == 5 && dot v v == 2 && (v.filter (· == 0)).length == 3) = true := by decide
theorem d5_edge_count : (pairsOf d5).length = 240 := by decide
theorem d5_triangle_count : (trisOf d5).length = 400 := by decide
theorem d5_tetra_count : (tetsOf d5).length = 160 := by decide
theorem d5_no_five_clique : (fivesOf d5).length = 0 := by decide
theorem d5_total_680 : d5.length + (pairsOf d5).length + (trisOf d5).length = 680 := by decide
-- Facetten erster Art: x_i = ±1 (10 Stueck), je 8 Ecken (16-Zellen).
theorem d5_coord_facets :
  ((List.range 5).flatMap fun i => ([1,-1] : List Int).map fun s =>
    (d5.filter fun v => v[i]! == s).length) = List.replicate 10 8 := by decide
-- Facetten zweiter Art: Σ s_i x_i = 2 fuer jedes Vorzeichenmuster s (32 Stueck), je 10 Ecken.
theorem signs5_count : (signs 5).length = 32 := by decide
theorem signs5_distinct : (signs 5).Nodup := by decide
theorem d5_sign_facets :
  ((signs 5).map fun s => (d5.filter fun v => dot s v == 2).length) = List.replicate 32 10 := by decide

-- ---------------------------------------------------------------
-- 2. D6: alle (±1,±1,0,0,0,0), 60 Ecken
-- ---------------------------------------------------------------
def d6 : List Vec := [[1, 1, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0],
  [-1, 1, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0],
  [1, 0, 1, 0, 0, 0],
  [1, 0, -1, 0, 0, 0],
  [-1, 0, 1, 0, 0, 0],
  [-1, 0, -1, 0, 0, 0],
  [1, 0, 0, 1, 0, 0],
  [1, 0, 0, -1, 0, 0],
  [-1, 0, 0, 1, 0, 0],
  [-1, 0, 0, -1, 0, 0],
  [1, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, -1, 0],
  [-1, 0, 0, 0, 1, 0],
  [-1, 0, 0, 0, -1, 0],
  [1, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, -1],
  [-1, 0, 0, 0, 0, 1],
  [-1, 0, 0, 0, 0, -1],
  [0, 1, 1, 0, 0, 0],
  [0, 1, -1, 0, 0, 0],
  [0, -1, 1, 0, 0, 0],
  [0, -1, -1, 0, 0, 0],
  [0, 1, 0, 1, 0, 0],
  [0, 1, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 0],
  [0, -1, 0, -1, 0, 0],
  [0, 1, 0, 0, 1, 0],
  [0, 1, 0, 0, -1, 0],
  [0, -1, 0, 0, 1, 0],
  [0, -1, 0, 0, -1, 0],
  [0, 1, 0, 0, 0, 1],
  [0, 1, 0, 0, 0, -1],
  [0, -1, 0, 0, 0, 1],
  [0, -1, 0, 0, 0, -1],
  [0, 0, 1, 1, 0, 0],
  [0, 0, 1, -1, 0, 0],
  [0, 0, -1, 1, 0, 0],
  [0, 0, -1, -1, 0, 0],
  [0, 0, 1, 0, 1, 0],
  [0, 0, 1, 0, -1, 0],
  [0, 0, -1, 0, 1, 0],
  [0, 0, -1, 0, -1, 0],
  [0, 0, 1, 0, 0, 1],
  [0, 0, 1, 0, 0, -1],
  [0, 0, -1, 0, 0, 1],
  [0, 0, -1, 0, 0, -1],
  [0, 0, 0, 1, 1, 0],
  [0, 0, 0, 1, -1, 0],
  [0, 0, 0, -1, 1, 0],
  [0, 0, 0, -1, -1, 0],
  [0, 0, 0, 1, 0, 1],
  [0, 0, 0, 1, 0, -1],
  [0, 0, 0, -1, 0, 1],
  [0, 0, 0, -1, 0, -1],
  [0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 1, -1],
  [0, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, -1, -1]]
theorem d6_vertex_count : d6.length = 60 := by decide
theorem d6_vertices_distinct : d6.Nodup := by decide
theorem d6_shape : d6.all (fun v => v.length == 6 && dot v v == 2 && (v.filter (· == 0)).length == 4) = true := by decide
theorem d6_edge_count : (pairsOf d6).length = 480 := by decide
theorem d6_triangle_count : (trisOf d6).length = 1120 := by decide
theorem d6_total_1660 : d6.length + (pairsOf d6).length + (trisOf d6).length = 1660 := by decide

-- ---------------------------------------------------------------
-- 3. Robertos Formeln ueber ℕ
-- ---------------------------------------------------------------
def Vf (n : Nat) : Nat := 2*n*(n-1)
def Ef (n : Nat) : Nat := 4*n*(n-1)*(n-2)
def Tnum (n : Nat) : Nat := 4*n*(n-1)*(n-2)*(2*n-5)
def Tf (n : Nat) : Nat := Tnum n / 3
def Sf (n : Nat) : Nat := Vf n + Ef n + Tf n
def ns : List Nat := [1,2,3,4,5,6]
theorem V_values : ns.map Vf = [0,4,12,24,40,60] := by decide
theorem E_values : ns.map Ef = [0,0,24,96,240,480] := by decide
theorem T_divisible : ((List.range' 1 8).all fun n => Tnum n % 3 == 0) = true := by decide
theorem T_values : ns.map Tf = [0,0,8,96,400,1120] := by decide
theorem S_values : ns.map Sf = [0,4,44,216,680,1660] := by decide
-- Formel trifft Geometrie (nur dort bewiesen, wo die Geometrie formalisiert ist: n = 5, 6).
theorem formula_meets_d5 : Vf 5 = d5.length ∧ Ef 5 = (pairsOf d5).length ∧ Tf 5 = (trisOf d5).length := by decide
theorem formula_meets_d6 : Vf 6 = d6.length ∧ Ef 6 = (pairsOf d6).length ∧ Tf 6 = (trisOf d6).length := by decide
-- S n = 6^(n-1) genau fuer n = 4 (auf 1..8).
theorem six_power_only_four : ((List.range' 1 8).filter fun n => Sf n == 6^(n-1)) = [4] := by decide
theorem six_power_iff : ∀ n ∈ List.range' 1 8, (Sf n = 6^(n-1) ↔ n = 4) := by decide

-- ---------------------------------------------------------------
-- 4. Verzogenes 24-Zell (verts_def aus ADRIAN_4D_DREHER.html), Nenner 10^10
-- ---------------------------------------------------------------
abbrev V4 := Int × Int × Int × Int
def defVerts : List V4 := [(10157859597, 9998753940, 0, 0),
  (9842140403, -9998753940, 0, 0),
  (-9842140403, 9998753940, 0, 0),
  (-10157859597, -9998753940, 0, 0),
  (10000000000, 0, 10000000000, 0),
  (10000000000, 0, -10000000000, 0),
  (-10000000000, 0, 10000000000, 0),
  (-10000000000, 0, -10000000000, 0),
  (10000000000, 0, 0, 10000000000),
  (10000000000, 0, 0, -10000000000),
  (-10000000000, 0, 0, 10000000000),
  (-10000000000, 0, 0, -10000000000),
  (157859597, 9998753940, 10000000000, 0),
  (157859597, 9998753940, -10000000000, 0),
  (-157859597, -9998753940, 10000000000, 0),
  (-157859597, -9998753940, -10000000000, 0),
  (157859597, 9998753940, 0, 10000000000),
  (157859597, 9998753940, 0, -10000000000),
  (-157859597, -9998753940, 0, 10000000000),
  (-157859597, -9998753940, 0, -10000000000),
  (0, 0, 10000000000, 10000000000),
  (0, 0, 10000000000, -10000000000),
  (0, 0, -10000000000, 10000000000),
  (0, 0, -10000000000, -10000000000)]
def htmlEdges : List (Nat × Nat) := [(0, 4), (0, 5), (0, 8), (0, 9), (0, 12), (0, 13), (0, 16), (0, 17), (1, 4), (1, 5), (1, 8), (1, 9), (1, 14), (1, 15), (1, 18), (1, 19), (2, 6), (2, 7), (2, 10), (2, 11), (2, 12), (2, 13), (2, 16), (2, 17), (3, 6), (3, 7), (3, 10), (3, 11), (3, 14), (3, 15), (3, 18), (3, 19), (4, 8), (4, 9), (4, 12), (4, 14), (4, 20), (4, 21), (5, 8), (5, 9), (5, 13), (5, 15), (5, 22), (5, 23), (6, 10), (6, 11), (6, 12), (6, 14), (6, 20), (6, 21), (7, 10), (7, 11), (7, 13), (7, 15), (7, 22), (7, 23), (8, 16), (8, 18), (8, 20), (8, 22), (9, 17), (9, 19), (9, 21), (9, 23), (10, 16), (10, 18), (10, 20), (10, 22), (11, 17), (11, 19), (11, 21), (11, 23), (12, 16), (12, 17), (12, 20), (12, 21), (13, 16), (13, 17), (13, 22), (13, 23), (14, 18), (14, 19), (14, 20), (14, 21), (15, 18), (15, 19), (15, 22), (15, 23), (16, 20), (16, 22), (17, 21), (17, 23), (18, 20), (18, 22), (19, 21), (19, 23)]
def dist4 (a b : V4) : Int :=
  (a.1-b.1)*(a.1-b.1) + (a.2.1-b.2.1)*(a.2.1-b.2.1) + (a.2.2.1-b.2.2.1)*(a.2.2.1-b.2.2.1) + (a.2.2.2-b.2.2.2)*(a.2.2.2-b.2.2.2)
def dsq (i j : Nat) : Int := dist4 (defVerts[i]!) (defVerts[j]!)
-- Kante im verzogenen Koerper: Abstandsquadrat im Fenster [1.9, 2.1]·10^20.
def defEdge (i j : Nat) : Bool := 190000000000000000000 ≤ dsq i j && dsq i j ≤ 210000000000000000000
def defPairs : List (Nat × Nat) := (List.range 24).flatMap fun i =>
  (List.range 24).filterMap fun j => if i < j && defEdge i j then some (i,j) else none
def defTris : List (Nat × Nat × Nat) := defPairs.flatMap fun (i,j) =>
  (List.range 24).filterMap fun k => if j < k && defEdge i k && defEdge j k then some (i,j,k) else none
theorem def_vertex_count : defVerts.length = 24 := by decide
theorem def_vertices_distinct : defVerts.Nodup := by decide
theorem def_edges_match_html : defPairs = htmlEdges := by decide
theorem def_edge_count : defPairs.length = 96 := by decide
-- Kein Nicht-Kanten-Paar liegt auch nur in der Naehe: alle uebrigen Abstandsquadrate > 3.9·10^20.
theorem def_gap : ((List.range 24).all fun i => (List.range 24).all fun j =>
  !(i < j) || defEdge i j || dsq i j > 390000000000000000000) = true := by decide
theorem def_triangle_count : defTris.length = 96 := by decide
theorem def_total_216 : defVerts.length + defPairs.length + defTris.length = 216 := by decide
theorem def_total_is_S4 : defVerts.length + defPairs.length + defTris.length = Sf 4 := by decide
-- Drei Kantenklassen nach Abstandsquadrat: kurz (<1.99), mittel, lang (>2.01), je ·10^20.
def shortE (e : Nat × Nat) : Bool := dsq e.1 e.2 < 199000000000000000000
def longE  (e : Nat × Nat) : Bool := dsq e.1 e.2 > 201000000000000000000
def midE   (e : Nat × Nat) : Bool := !shortE e && !longE e
theorem def_classes_8_80_8 :
  (htmlEdges.filter shortE).length = 8 ∧ (htmlEdges.filter midE).length = 80 ∧ (htmlEdges.filter longE).length = 8 := by decide
-- Exakte Werte: kurz = 1.96842808065030526009, lang = 2.03157191945030526009 (·10^20);
-- die 80 mittleren zerfallen exakt in 48 mit genau 2·10^20 und 32 mit 2·10^20 + 5030526009 (Abweichung 5·10^-11).
theorem def_short_exact : (htmlEdges.filter shortE).all (fun e => dsq e.1 e.2 == 196842808065030526009) = true := by decide
theorem def_long_exact  : (htmlEdges.filter longE).all  (fun e => dsq e.1 e.2 == 203157191945030526009) = true := by decide
theorem def_mid_split :
  (htmlEdges.filter fun e => dsq e.1 e.2 == 200000000000000000000).length = 48 ∧
  (htmlEdges.filter fun e => dsq e.1 e.2 == 200000000005030526009).length = 32 := by decide
-- Kurz- und Langklasse sind spiegelbildlich um 2·10^20: Summe = 4·10^20 + 2·5030526009.
theorem def_short_long_mirror : 196842808065030526009 + 203157191945030526009 = 2*200000000000000000000 + 2*5030526009 := by decide

#print axioms d5_vertex_count
#print axioms d5_vertices_distinct
#print axioms d5_shape
#print axioms d5_edge_count
#print axioms d5_triangle_count
#print axioms d5_tetra_count
#print axioms d5_no_five_clique
#print axioms d5_total_680
#print axioms d5_coord_facets
#print axioms signs5_count
#print axioms signs5_distinct
#print axioms d5_sign_facets
#print axioms d6_vertex_count
#print axioms d6_vertices_distinct
#print axioms d6_shape
#print axioms d6_edge_count
#print axioms d6_triangle_count
#print axioms d6_total_1660
#print axioms V_values
#print axioms E_values
#print axioms T_divisible
#print axioms T_values
#print axioms S_values
#print axioms formula_meets_d5
#print axioms formula_meets_d6
#print axioms six_power_only_four
#print axioms six_power_iff
#print axioms def_vertex_count
#print axioms def_vertices_distinct
#print axioms def_edges_match_html
#print axioms def_edge_count
#print axioms def_gap
#print axioms def_triangle_count
#print axioms def_total_216
#print axioms def_total_is_S4
#print axioms def_classes_8_80_8
#print axioms def_short_exact
#print axioms def_long_exact
#print axioms def_mid_split
#print axioms def_short_long_mirror

-- ===============================================================
-- 11.10.2026 abends (Anna, auf Robertos Ja): Ramanujan-Grenze der D_n-Familie,
-- Ihara-Vieta, Fibonacci-Dreiecke (kongruente Zahlen 5, 6, 7) und die
-- Schatten-Dreiecke des D5. Quelle der Zahlen: Browser-Claude (Ihara), ChatGPT
-- (Spektrum, Korrekturen), Anna (lauf31_IHARA.py). Alles weiter nur Lean-Kern.
-- ===============================================================
namespace Ihara

-- D_n-Graph (Ecken ±e_i±e_j, Kante = Skalarprodukt 1): Grad k = 4(n−2),
-- zweitgroesster Eigenwertbetrag 2(n−2) (numerisch n=3..8, lauf31_IHARA.py).
-- Ramanujan-Bedingung: (2(n−2))² ≤ 4(k−1) = 4(4n−9).
def deg  (n : Nat) : Nat := 4*(n-2)
def lam2 (n : Nat) : Nat := 2*(n-2)
def ramanujan (n : Nat) : Bool := lam2 n * lam2 n ≤ 4 * (deg n - 1)

theorem ramanujan_3_4_5 : ramanujan 3 = true ∧ ramanujan 4 = true ∧ ramanujan 5 = true := by decide
theorem nicht_ramanujan_6_7_8 : ramanujan 6 = false ∧ ramanujan 7 = false ∧ ramanujan 8 = false := by decide
-- Der Dimensionsuebergang als Satz: unter n ≤ 12 ist D_n Ramanujan genau fuer n ≤ 5.
theorem ramanujan_iff_le5 : (List.range 10).all (fun i => ramanujan (i+3) == decide (i+3 ≤ 5)) = true := by decide
-- bis n = 202 (KARIN 12.10.: "allgemeiner Satz"; (2(n-2))^2 <= 4(4n-9) <=> n^2-8n+13 <= 0 <=> n in {3,4,5}; hier auf 3..202 entschieden)
theorem ramanujan_iff_le5_bis_202 : (List.range 200).all (fun i => ramanujan (i+3) == decide (i+3 ≤ 5)) = true := by decide
-- KARINs Formel lambda_n = 4(n-3) ist falsch: fuer D5 gibt sie 8, der zweite Eigenwert ist 6 = 2(n-2).
theorem karin_formel_falsch : 4*(5-3) ≠ lam2 5 ∧ lam2 5 = 6 := by decide
-- Grenzlage von D5: 36 ≤ 44, aber 2(n−2)² waechst quadratisch gegen linear 4(4n−9).
theorem d5_grenze : lam2 5 * lam2 5 = 36 ∧ 4 * (deg 5 - 1) = 44 := by decide
theorem d6_bruch  : lam2 6 * lam2 6 = 64 ∧ 4 * (deg 6 - 1) = 60 := by decide

-- Spektrum des D5-Graphen (gemessen, hier als Daten): 12¹ 6⁵ 2⁴ 0¹⁰ (−2)¹⁵ (−4)⁵.
def spec5 : List (Int × Int) := [(12,1),(6,5),(2,4),(0,10),(-2,15),(-4,5)]
theorem spec5_summe_40 : (spec5.map (·.2)).foldl (·+·) 0 = 40 := by decide
theorem spec5_spur_0 : (spec5.map (fun p => p.1 * p.2)).foldl (·+·) 0 = 0 := by decide
-- Spur von A² = 2·|E| = 480: Σ λ²·m = 144+180+16+0+60+80 = 480.
theorem spec5_spur_A2_480 : (spec5.map (fun p => p.1 * p.1 * p.2)).foldl (·+·) 0 = 480 := by decide
-- Graph-RH ⇔ fuer jeden nichttrivialen Eigenwert λ² < 4(k−1) = 44 (dann Nullstellen konjugiert, |u| = 1/√11).
theorem spec5_nichttrivial_unter_44 : ((spec5.drop 1).map (·.1)).all (fun l => l*l < 44) = true := by decide
theorem spec5_trivial_ueber_44 : (12:Int)*12 > 44 := by decide

-- Ihara-Polynom fuer einen Eigenwert λ: (k−1)u² − λu + 1.  Fuer D5: 11u² − λu + 1.
-- Vieta (ganzzahliger Schatten der komplexen Aussage; dieselbe Rechnung gilt in jedem kommutativen Ring):
-- ist a·u² − b·u + c = a·(u−r)(u−s) fuer alle u, dann ist a·r·s = c — fuer D5: 11·r·s = 1,
-- also |u_innen|·|u_aussen| = 1/11, egal ob die Wurzeln auf dem Kreis liegen oder nicht.
theorem vieta_entwicklung (a r s u : Int) : a*(u-r)*(u-s) = a*u*u - a*(r+s)*u + a*r*s := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
  have h1 : a*s*u = a*u*s := by ac_rfl
  omega
theorem vieta_produkt (a b c r s : Int) (h : ∀ u : Int, a*u*u - b*u + c = a*(u-r)*(u-s)) : a*r*s = c := by
  have := h 0
  simp only [Int.mul_zero, Int.zero_sub, Int.sub_zero, Int.zero_add, Int.mul_neg, Int.neg_mul, Int.neg_neg] at this
  exact this.symm
theorem vieta_summe (a b c r s : Int) (h : ∀ u : Int, a*u*u - b*u + c = a*(u-r)*(u-s)) : a*(r+s) = b := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [vieta_entwicklung] at h0 h1 h2; omega
-- Die trivialen Nullstellen (λ = 12): 11u² − 12u + 1 = (11u − 1)(u − 1), also u = 1 und u = 1/11 (nicht 1/12).
theorem trivial_faktorisierung (u : Int) : 11*u*u - 12*u + 1 = (11*u - 1)*(u - 1) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
theorem trivial_nullstelle_1 : 11*(1:Int)*1 - 12*1 + 1 = 0 := by decide
-- Getwistet (χ = Produkt der zwei Vorzeichen, DA): Eigenwerte −1 ± i√11; Vieta: Produkt der Wurzeln = 1/11,
-- numerisch |u_innen| = 0,18558, |u_aussen| = 0,48986, Produkt 0,0909 = 1/11 (lauf31_IHARA.py). Komplex hier nicht formalisiert.

-- D6, λ = 8, q = 15: 15u² − 8u + 1 = (3u − 1)(5u − 1) ⇒ u = 1/3 und 1/5, also s = log3/log15 = 0,4057 und log5/log15 = 0,5943;
-- Produkt 1/15 = 1/q ⇒ s₁ + s₂ = 1: die „Funktionalgleichung" s ↔ 1−s IST Vieta (Browser-Claude 12.10.2026, Anna geprüft).
theorem d6_pol_faktorisierung (u : Int) : 15*u*u - 8*u + 1 = (3*u - 1)*(5*u - 1) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
  have h : 3*u*(5*u) = 15*u*u := by ac_rfl
  omega
theorem d6_pole_nicht_konjugiert : (8:Int)*8 > 4*15 := by decide
-- Geschlossene rueckschrittfreie Wege der Laenge 3 = 6 · Dreiecke (3 Startpunkte × 2 Richtungen): N₃ = 2400 (Hashimoto-Spur, lauf31_IHARA2.py).
theorem N3_aus_dreiecken : 6 * (trisOf d5).length = 2400 := by decide

-- Teilerwuerfel Q_r (Browser-Claude Ansatz 20, 12.10.2026): r-regulaer, q = r−1, λ₂ = r−2 (Lehrbuch: Eigenwerte r−2j).
-- Ramanujan ⇔ (r−2)² ≤ 4(r−1) ⇔ r² − 8r + 8 ≤ 0 ⇔ r ≤ 6 (bis 13, Produkt 30030); hier auf r = 2..201 entschieden.
def qr_ramanujan (r : Nat) : Bool := (r-2)*(r-2) ≤ 4*(r-1)
theorem teilerwuerfel_iff_le6 : (List.range 200).all (fun i => qr_ramanujan (i+2) == decide (i+2 ≤ 6)) = true := by decide
theorem teilerwuerfel_30030 : 2*3*5*7*11*13 = 30030 := by decide
-- Browser-Claudes Spektrumstabelle fuer D·A (Ansatz 18): 0^(n(n−1)), (+2)^C(n−1,2), (−2)^(C(n−1,2)−1), (−1±i√(4n−9))^(n−1), (2n−4)^1.
-- Im Lean-Kern NICHT beweisbar (ℂ, lineare Algebra). Entscheidbar sind die notwendigen Bedingungen:
-- Σ Vielfachheiten = 2n(n−1); Spur = 0; Spur von (D·A)² = Σ λ²·m = 0 (Re((−1±i√q)²) = 1−q).
def C2 (m : Nat) : Nat := m*(m-1)/2
def DA_mult_summe (n : Nat) : Nat := n*(n-1) + C2 (n-1) + (C2 (n-1) - 1) + 2*(n-1) + 1
def DA_spur (n : Nat) : Int := 2*(C2 (n-1) : Int) - 2*((C2 (n-1) : Int) - 1) - 2*((n:Int)-1) + (2*(n:Int)-4)
def DA_spur2 (n : Nat) : Int := 4*(C2 (n-1) : Int) + 4*((C2 (n-1) : Int) - 1) + 2*((n:Int)-1)*(1 - (4*(n:Int)-9)) + (2*(n:Int)-4)*(2*(n:Int)-4)
theorem DA_tabelle_konsistent : (List.range 200).all (fun i => let n := i+3;
  DA_mult_summe n == 2*n*(n-1) && DA_spur n == 0 && DA_spur2 n == 0) = true := by decide

-- Ansatz 17 (Browser-Claude 12.10.2026): der Schnitt des Charakters χ(v) = Produkt der Vorzeichen ist exakt k/2-regulaer.
def chiV (v : Vec) : Int := (v.filter (· != 0)).foldl (·*·) 1
def schnittgrad (vs : List Vec) (i : Nat) : Nat :=
  ((List.range vs.length).filter fun j => j != i && edgeOf vs i j && chiV (vs[i]!) != chiV (vs[j]!)).length
theorem schnitt_d5_k_halbe : (List.range 40).all (fun i => schnittgrad d5 i == 6) = true := by decide
theorem schnittkanten_d5_120 : ((pairsOf d5).filter fun (i,j) => chiV (d5[i]!) != chiV (d5[j]!)).length = 120 := by decide
theorem schnitt_d6_k_halbe : (List.range 60).all (fun i => schnittgrad d6 i == 8) = true := by decide
theorem chi_d5_ausgeglichen : (d5.filter fun v => chiV v == 1).length = 20 ∧ (d5.filter fun v => chiV v == -1).length = 20 := by decide

end Ihara

-- ---------------------------------------------------------------
-- Fibonacci 1225, Liber Quadratorum: kongruente Zahlen. Robertos Hinweis 11.10.2026:
-- „Leonardo Fibonacci — kongruente Zahlen 5 und 7 … mir geht es um die Dreiecke."
-- Ganzzahlig skaliert: rationales rechtwinkliges Dreieck mit Flaeche n  ⇔  (a,b,c) mit a²+b²=c², ab/2 = n·m².
-- ---------------------------------------------------------------
namespace Fibonacci

def rechtwinklig (a b c : Nat) : Bool := a*a + b*b == c*c
def flaeche_ist (a b n m : Nat) : Bool := a*b == 2*n*m*m
-- 6: das (3,4,5)-Dreieck.  5: der arabische Mathematiker, 11. Jh.: (3/2, 20/3, 41/6) ×6 = (9, 40, 41).
-- 7: Fibonacci: (24/5, 35/12, 337/60) ×60 = (288, 175, 337).
theorem sechs_kongruent  : rechtwinklig 3 4 5 = true ∧ flaeche_ist 3 4 6 1 = true := by decide
theorem fuenf_kongruent  : rechtwinklig 9 40 41 = true ∧ flaeche_ist 9 40 5 6 = true := by decide
theorem sieben_kongruent : rechtwinklig 288 175 337 = true ∧ flaeche_ist 288 175 7 60 = true := by decide
-- Die Kaiseraufgabe (Johannes von Palermo): x² − n und x² + n beide Quadrate, x = c/(2m), ganzzahlig: c² ∓ 4nm² Quadrate.
theorem kaiser_fuenf  : 41*41 - 5*144 = 31*31 ∧ 41*41 + 5*144 = 49*49 := by decide
theorem kaiser_sieben : 337*337 - 7*14400 = 113*113 ∧ 337*337 + 7*14400 = 463*463 := by decide
theorem kaiser_sechs  : 5*5 - 6*4 = 1*1 ∧ 5*5 + 6*4 = 7*7 := by decide
-- Fermat: 1, 2, 3 sind NICHT kongruent — unendlicher Abstieg, hier nicht formalisiert (kein `decide`).
-- Tunnell 1983 (unter BSD): Kriterium ueber Darstellungszahlen ternaerer Formen — nicht formalisiert.

end Fibonacci

-- ---------------------------------------------------------------
-- Die Dreiecke des D5 im Schatten (Robertos „mir geht es um die Dreiecke").
-- Jede der 400 Flaechen ist gleichseitig (Seite² = 2). Orthogonaler 3D-Schatten = zwei Koordinaten weglassen.
-- Befund (lauf31_IHARA-Nachlauf, numerisch): je Richtung wird jede Flaeche zu (1,1,2) rechtwinklig-gleichschenklig
-- (Flaeche 1/2), zu (0,1,1) entartet (Kante) oder bleibt (2,2,2). Ueber alle 10 Richtungen: 2400 / 1200 / 400.
-- Die Hypotenuse √2 ist irrational — es sind KEINE Fibonacci-Dreiecke (rationale Seiten); die Flaeche 1/2 ist rational.
-- ---------------------------------------------------------------
namespace Schatten

def drop2 (p q : Nat) (v : Vec) : Vec :=
  (List.range v.length).filterMap fun i => if i == p || i == q then none else some (v[i]!)
def seiten2 (vs : List Vec) (p q : Nat) (t : Nat × Nat × Nat) : List Int :=
  let a := drop2 p q (vs[t.1]!); let b := drop2 p q (vs[t.2.1]!); let c := drop2 p q (vs[t.2.2]!)
  [distSq a b, distSq a c, distSq b c]
-- Seiten² im Schatten liegen in {0,1,2}; ohne 0, mit einer 1 und Summe 4 bleibt nur (1,1,2).
def rechtwinklig_gleichschenklig (l : List Int) : Bool :=
  !l.contains 0 && l.contains 1 && (l.foldl (·+·) 0 == 4)
def entartet (l : List Int) : Bool := l.contains 0
def gleichseitig (l : List Int) : Bool := l == [2,2,2]
def zaehle (p q : Nat) (f : List Int → Bool) : Nat :=
  ((trisOf d5).filter fun t => f (seiten2 d5 p q t)).length
-- Richtung „(3,4) weglassen" = unser 3D-Schatten (x1,x2,x3):
theorem schatten_34 : zaehle 3 4 rechtwinklig_gleichschenklig = 240 ∧ zaehle 3 4 entartet = 120 ∧ zaehle 3 4 gleichseitig = 40 := by decide
theorem schatten_34_vollstaendig : zaehle 3 4 rechtwinklig_gleichschenklig + zaehle 3 4 entartet + zaehle 3 4 gleichseitig = 400 := by decide
-- Alle 10 Richtungen gleich (Symmetrie des D5):
def richtungen : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
theorem schatten_alle_richtungen :
  richtungen.all (fun (p,q) => zaehle p q rechtwinklig_gleichschenklig == 240 && zaehle p q entartet == 120 && zaehle p q gleichseitig == 40) = true := by decide

end Schatten

#print axioms Ihara.ramanujan_iff_le5
#print axioms Ihara.ramanujan_iff_le5_bis_202
#print axioms Ihara.karin_formel_falsch
#print axioms Ihara.teilerwuerfel_iff_le6
#print axioms Ihara.DA_tabelle_konsistent
#print axioms Ihara.schnitt_d5_k_halbe
#print axioms Ihara.schnitt_d6_k_halbe
#print axioms Ihara.schnittkanten_d5_120
#print axioms Ihara.spec5_nichttrivial_unter_44
#print axioms Ihara.vieta_entwicklung
#print axioms Ihara.vieta_produkt
#print axioms Ihara.vieta_summe
#print axioms Ihara.trivial_faktorisierung
#print axioms Ihara.d6_pol_faktorisierung
#print axioms Ihara.N3_aus_dreiecken
#print axioms Fibonacci.sieben_kongruent
#print axioms Fibonacci.kaiser_sieben
#print axioms Schatten.schatten_34
#print axioms Schatten.schatten_alle_richtungen
end Strang
