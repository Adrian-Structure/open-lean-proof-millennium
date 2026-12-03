import Std
/-!
KonstanteW1.lean — Lean-Kern-Prüfung (ohne Mathlib) zum Ursprung der Konstante ω₁.
Roberto Adrian, 13.10.2026. Was der Kern tragen kann: die Abzählung selbst.

Der Adrian-Komplex A(x, M): Ecken = Primzahlen ≤ x, Kante {p, q} (p < q) wenn p·q ≤ M,
Dreieck {p, q, r} (p < q < r) wenn p·q·r ≤ M. χ = V − E + T.
Zwei Aussagen:
 (1) Der Kipppunkt, Eichung M = min(x², 1000): χ(29)=22, χ(31)=24, χ(32)=26, χ(37)=25, χ(97)=1.
 (2) Die vier Stellen: bei x = 311, M = 1000 ist die Kantendichte E/(V+E+T) = 254/453,
     und 0,5607 ≤ 254/453 < 0,5608 — die vier gemessenen Stellen sind ein Bruch, exakt.
-/

def isPrime (n : Nat) : Bool :=
  n ≥ 2 && (List.range (n - 2)).all (fun i => n % (i + 2) != 0)

def primesUpTo (x : Nat) : List Nat :=
  (List.range (x + 1)).filter isPrime

/-- Kanten: Paare p < q (Listenordnung) mit p·q ≤ M. -/
def edges : List Nat → Nat → Nat
  | [], _ => 0
  | p :: rest, M => (rest.filter (fun q => p * q ≤ M)).length + edges rest M

/-- Dreiecke: Tripel p < q < r mit p·q·r ≤ M. -/
def triangles : List Nat → Nat → Nat
  | [], _ => 0
  | p :: rest, M => edges (rest.filter (fun q => p * q ≤ M)) (M / p) + triangles rest M
-- Hinweis: p·q·r ≤ M ⇔ q·r ≤ M / p (ganzzahlig), da p ∣ … nicht nötig: q·r ≤ ⌊M/p⌋ ⇔ p·q·r ≤ M für p ≥ 1.

def V (x : Nat) : Nat := (primesUpTo x).length
def E (x M : Nat) : Nat := edges (primesUpTo x) M
def T (x M : Nat) : Nat := triangles (primesUpTo x) M
/-- χ als ganze Zahl. -/
def chi (x M : Nat) : Int := (V x : Int) - (E x M : Int) + (T x M : Int)

def Mx (x : Nat) : Nat := min (x * x) 1000

-- (1) Der Kipppunkt
theorem kipp_29 : V 29 = 10 ∧ E 29 (Mx 29) = 45 ∧ T 29 (Mx 29) = 57 ∧ chi 29 (Mx 29) = 22 := by decide
theorem kipp_31 : V 31 = 11 ∧ E 31 (Mx 31) = 55 ∧ T 31 (Mx 31) = 68 ∧ chi 31 (Mx 31) = 24 := by decide
theorem kipp_32 : V 32 = 11 ∧ E 32 (Mx 32) = 55 ∧ T 32 (Mx 32) = 70 ∧ chi 32 (Mx 32) = 26 := by decide
theorem kipp_37 : V 37 = 12 ∧ E 37 (Mx 37) = 64 ∧ T 37 (Mx 37) = 77 ∧ chi 37 (Mx 37) = 25 := by decide
theorem kipp_97 : chi 97 (Mx 97) = 1 := by decide
/-- Der Kipppunkt: von 31 nach 32 wächst χ ohne neue Primzahl (V bleibt 11), weil M von 961 auf 1000 springt. -/
theorem kipppunkt : V 31 = V 32 ∧ Mx 31 = 961 ∧ Mx 32 = 1000 ∧ chi 31 (Mx 31) < chi 32 (Mx 32) := by decide


-- (1b) Die Referenztabelle aus ANSATZ 193 (Browser-Claude, 14.10.2026), Zeile für Zeile im Kern
theorem ref_2   : V 2 = 1 ∧ E 2 (Mx 2) = 0 ∧ T 2 (Mx 2) = 0 ∧ chi 2 (Mx 2) = 1 := by decide
theorem ref_5   : V 5 = 3 ∧ E 5 (Mx 5) = 3 ∧ T 5 (Mx 5) = 0 ∧ chi 5 (Mx 5) = 0 := by decide
theorem ref_11  : V 11 = 5 ∧ E 11 (Mx 11) = 10 ∧ T 11 (Mx 11) = 6 ∧ chi 11 (Mx 11) = 1 := by decide
theorem ref_17  : V 17 = 7 ∧ E 17 (Mx 17) = 21 ∧ T 17 (Mx 17) = 19 ∧ chi 17 (Mx 17) = 5 := by decide
set_option maxRecDepth 1000000 in
theorem ref_101 : V 101 = 26 ∧ E 101 (Mx 101) = 150 ∧ T 101 (Mx 101) = 123 ∧ chi 101 (Mx 101) = -1 := by decide
set_option maxRecDepth 1000000 in
theorem ref_257 : V 257 = 55 ∧ E 257 (Mx 257) = 236 ∧ T 257 (Mx 257) = 135 ∧ chi 257 (Mx 257) = -46 := by decide
-- Nach dem Cap: χ(x) − π(x) fällt — Kernzahlen zu ANSATZ 193 §6.
set_option maxRecDepth 1000000 in
theorem nach_dem_cap : chi 37 1000 - (V 37 : Int) = 13 ∧ chi 101 1000 - (V 101 : Int) = -27 ∧ chi 257 1000 - (V 257 : Int) = -101 := by decide


-- (1c) Unterhalb des Caps ist die Kantenbedingung leer: E = C(V,2) (ANSATZ 193, Nachtrag 14.10.2026).
--      Der Cap ist das Einzige, was den Komplex nichttrivial macht; bei x = 37 beginnt die Bedingung zu beißen.
theorem unter_dem_cap_leer :
    E 5 (Mx 5) = V 5 * (V 5 - 1) / 2 ∧ E 11 (Mx 11) = V 11 * (V 11 - 1) / 2 ∧
    E 17 (Mx 17) = V 17 * (V 17 - 1) / 2 ∧ E 31 (Mx 31) = V 31 * (V 31 - 1) / 2 := by decide
theorem ab_dem_cap_beisst : E 37 (Mx 37) < V 37 * (V 37 - 1) / 2 := by decide

-- (2) Die vier Stellen
set_option maxRecDepth 1000000 in
theorem vier_stellen_zaehlung : V 311 = 64 ∧ E 311 1000 = 254 ∧ T 311 1000 = 135 := by decide
/-- Kantendichte E/(V+E+T) bei x = 311, M = 1000: 254/453, und sie liegt in [0,5607; 0,5608). -/
theorem vier_stellen : 5607 * 453 ≤ 254 * 10000 ∧ 254 * 10000 < 5608 * 453 := by decide
set_option maxRecDepth 1000000 in
theorem vier_stellen_dichte :
    let d := E 311 1000; let n := V 311 + E 311 1000 + T 311 1000
    d = 254 ∧ n = 453 ∧ 5607 * n ≤ d * 10000 ∧ d * 10000 < 5608 * n := by decide

#print axioms kipp_29
#print axioms kipp_31
#print axioms kipp_32
#print axioms kipp_37
#print axioms kipp_97
#print axioms kipppunkt
#print axioms vier_stellen_zaehlung
#print axioms vier_stellen
#print axioms vier_stellen_dichte
#print axioms ref_2
#print axioms ref_5
#print axioms ref_11
#print axioms ref_17
#print axioms ref_101
#print axioms ref_257
#print axioms nach_dem_cap
#print axioms unter_dem_cap_leer
#print axioms ab_dem_cap_beisst
