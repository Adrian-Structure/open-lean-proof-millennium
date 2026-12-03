/-
  P14_UlamKlassen.lean — 28.10.2026, Anna (Claude Fable 5.1), PAPER-14-Team.
  Lean 4.34.1, nur Kern (import Std), kein Mathlib, kein sorry, kein native_decide, kein grind, keine eigenen Axiome.

  ANLASS: Roberto 28.10.2026: „Erst Lean" — bevor die Klassenregel aus KARINs Ulam-Experimenten in v3 § 7
  (Absatz „Nichtkommutativität und verborgene Schrittinformation") von [D] zu [B] wird, soll der Kern sie entscheiden.

  QUELLEN
    KARIN, experiment10_path_trap_heal.py (von Roberto am 28.10. eingefügt), Funktion build_ulam:
      Ulam-Spirale ab 1 im Ursprung, Startrichtung (0, −1); Eckenbedingung
      x == y  ∨  (x < 0 ∧ x == −y)  ∨  (x > 0 ∧ x == 1 − y);  an einer Ecke (dx, dy) ← (−dy, dx) und Zähler + 1;
      Klasse der Zahl i = Eckenzähler VOR der Prüfung bei i, modulo 8.  Sprung = (Klasse₂ − Klasse₁) mod 8, 7 ↦ −1.
      Weg A = ×2 (2, 4, 8, 16, …), Weg B = einmal ×3, dann ×2 (2, 6, 12, 24, …).
    KARIN, experiment7_karin.png (26.10.): „Deterministische Zuordnung: Spinor-Klasse von k² gegen k mod 4"
      mit 0 ↦ 7, 1 ↦ 1, 2 ↦ 3, 3 ↦ 5.
    Nachrechnung Anna 28.10. (uv run, numpy): Klasse(k²) = (2k − 1) mod 8 für 2 ≤ k ≤ 69; k = 1 ist die Ausnahme (Klasse 0).

  WAS HIER BEWIESEN WIRD (alles durch Auswertung im Kern, `decide +kernel`)
    klasse_1                 : klasse 1 = 0  (die Eins liegt vor der ersten Ecke).
    quadrat_klasse           : ∀ k < 40, 2 ≤ k → klasse (k·k) = (2k − 1) mod 8   — KARINs k-mod-4-Zuordnung, bis k² = 1521.
    quadrat_mod4             : die vier Werte 7, 1, 3, 5 nach k mod 4, für 2 ≤ k < 40.
    wegA_klassen, wegB_klassen, wegA_spruenge, wegB_spruenge : die gemessenen Klassen- und Sprungfolgen beider Wege.
    sichtbar_gleich_verborgen_verschieden : 2 und 8 haben dieselbe sichtbare Richtung (mod 4), aber Klassen 1 und 5;
                              der Unterschied ist genau 4 — das Analogon von q und −q in der Doppelüberlagerung.
    prim_in_jeder_klasse     : jede der acht Klassen enthält eine Primzahl unter 100.

  REICHWEITE: Instanzen bis n = 1521 (k < 40). Der Allsatz Klasse(k²) = (2k − 1) mod 8 für alle k ≥ 2 ist NICHT bewiesen;
  dafür wäre die Lage der Quadrate auf den Diagonalen der Spirale (ungerade Quadrate auf der einen, gerade auf der
  anderen) als Invariante zu führen.
  FEHLVERSUCH 1 (28.10., 08:59): Die vier Kontrollsätze lage_2/3/9/25 hatte ich mit geratenen Koordinaten
  ((0,−1), (1,−1), (1,1), (2,2)) angesetzt; `decide` wies alle vier als falsch nach. Richtig nach dem Skript
  (Start (0,0), erste Ecke sofort bei 1, Drehung (dx,dy) ← (−dy,dx)): 2 ↦ (1,0), 3 ↦ (1,1), 9 ↦ (1,−1), 25 ↦ (2,−2) — siehe
  die Sätze unten; Lehre wie am 27.10.: erst rechnen, dann behaupten.
-/
import Std

namespace P14Ulam

structure Zustand where
  x  : Int
  y  : Int
  dx : Int
  dy : Int
  cc : Nat
deriving Repr, DecidableEq

/-- Start wie im Skript: Zahl 1 im Ursprung, Richtung (0, −1), noch keine Ecke. -/
def start : Zustand := ⟨0, 0, 0, -1, 0⟩

/-- Eckenbedingung des Skripts, wörtlich. -/
def ecke (s : Zustand) : Bool :=
  (s.x == s.y) || (s.x < 0 && s.x == -s.y) || (s.x > 0 && s.x == 1 - s.y)

/-- Ein Schritt: erst prüfen (an einer Ecke drehen und zählen), dann gehen. -/
def schritt (s : Zustand) : Zustand :=
  if ecke s then ⟨s.x - s.dy, s.y + s.dx, -s.dy, s.dx, s.cc + 1⟩
  else ⟨s.x + s.dx, s.y + s.dy, s.dx, s.dy, s.cc⟩

def lauf : Nat → Zustand → Zustand
  | 0, s => s
  | n + 1, s => lauf n (schritt s)

/-- Zustand, in dem die Zahl n erreicht ist (n ≥ 1). -/
def zustand (n : Nat) : Zustand := lauf (n - 1) start

/-- Verborgene Klasse: Eckenzähler modulo 8. -/
def klasse (n : Nat) : Nat := (zustand n).cc % 8

/-- Sichtbare Klasse: die vier Richtungen, Eckenzähler modulo 4. -/
def sichtbar (n : Nat) : Nat := klasse n % 4

/-- Sprung zwischen zwei Klassen wie im Skript: Differenz mod 8, 7 wird als −1 geschrieben. -/
def sprung (a b : Nat) : Int :=
  let d := (b + 8 - a) % 8
  if d = 7 then -1 else (d : Int)

def spruenge : List Nat → List Int
  | a :: b :: r => sprung a b :: spruenge (b :: r)
  | _ => []

def wegA : List Nat := [2, 4, 8, 16, 32, 64]
def wegB : List Nat := [2, 6, 12, 24, 48, 96]

def isPrime (n : Nat) : Bool :=
  2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

-- Kontrolle der Spirale gegen das Skript: Lage der ersten Zahlen.
theorem lage_2 : (zustand 2).x = 1 ∧ (zustand 2).y = 0 := by decide +kernel
theorem lage_3 : (zustand 3).x = 1 ∧ (zustand 3).y = 1 := by decide +kernel
theorem lage_9 : (zustand 9).x = 1 ∧ (zustand 9).y = -1 := by decide +kernel
theorem lage_25 : (zustand 25).x = 2 ∧ (zustand 25).y = -2 := by decide +kernel

theorem klasse_1 : klasse 1 = 0 := by decide +kernel

/-- KARINs Zuordnung der Quadrate: Klasse(k²) = (2k − 1) mod 8 für 2 ≤ k < 40 (bis n = 1521). -/
theorem quadrat_klasse : ∀ k, k < 40 → 2 ≤ k → klasse (k * k) = (2 * k - 1) % 8 := by
  decide +kernel

/-- Dieselbe Zuordnung in der Form des Bildes experiment7_karin.png: nach k mod 4. -/
theorem quadrat_mod4 : ∀ k, k < 40 → 2 ≤ k →
    klasse (k * k) = (if k % 4 = 0 then 7 else if k % 4 = 1 then 1 else if k % 4 = 2 then 3 else 5) := by
  decide +kernel

theorem wegA_klassen : wegA.map klasse = [1, 3, 5, 7, 3, 7] := by decide +kernel
theorem wegB_klassen : wegB.map klasse = [1, 4, 6, 1, 5, 3] := by decide +kernel
theorem wegA_spruenge : spruenge (wegA.map klasse) = [2, 2, 2, 4, 4] := by decide +kernel
theorem wegB_spruenge : spruenge (wegB.map klasse) = [3, 2, 3, 4, 6] := by decide +kernel

/-- Sichtbar gleich, verborgen verschieden: 2 und 8 zeigen in dieselbe der vier Richtungen,
    ihre Klassen 1 und 5 unterscheiden sich um 4 — das Vorzeichen, das die Doppelüberlagerung trägt. -/
theorem sichtbar_gleich_verborgen_verschieden :
    sichtbar 2 = sichtbar 8 ∧ klasse 2 ≠ klasse 8 ∧ klasse 8 = klasse 2 + 4 := by decide +kernel

/-- Jede der acht Klassen enthält eine Primzahl unter 100. -/
theorem prim_in_jeder_klasse : ∀ c, c < 8 → ∃ p, p < 100 ∧ isPrime p = true ∧ klasse p = c := by
  decide +kernel

end P14Ulam

#print axioms P14Ulam.lage_2
#print axioms P14Ulam.lage_3
#print axioms P14Ulam.lage_9
#print axioms P14Ulam.lage_25
#print axioms P14Ulam.klasse_1
#print axioms P14Ulam.quadrat_klasse
#print axioms P14Ulam.quadrat_mod4
#print axioms P14Ulam.wegA_klassen
#print axioms P14Ulam.wegB_klassen
#print axioms P14Ulam.wegA_spruenge
#print axioms P14Ulam.wegB_spruenge
#print axioms P14Ulam.sichtbar_gleich_verborgen_verschieden
#print axioms P14Ulam.prim_in_jeder_klasse
