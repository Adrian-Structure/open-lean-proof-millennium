import Std
/-!
MoebiusBruecke.lean — die Möbius-Brücke (Buch „Die Adrian-Struktur" § 8.8, 8.11, 8.12; ANSATZ 194 des Browser-Claude, 14.10.2026)
im Lean-Kern ohne Mathlib, für M = 1000.

Vollständiger Komplex K(x, M): k-Simplex = k verschiedene Primzahlen ≤ x mit Produkt ≤ M. Bei M = 1000 gibt es keine Fünfer
(2·3·5·7·11 = 2310 > 1000), der Komplex ist endlich und der Kern zählt ihn ganz:
  χ_voll(x, M) = f₀ − f₁ + f₂ − f₃ + f₄.
Mertens(M) = Σ_{n ≤ M} μ(n), μ über die Primfaktoren.
Sätze: (1) f(500, 1000) = (95, 288, 135, 16, 0): χ_trunc = −58, χ_voll = −74 (beide Buchzahlen);
       (2) die Trunkierungslücke ist −16 = −f₃;
       (3) die Möbius-Brücke χ_voll(1000, 1000) = 1 − Mertens(1000) = −1 — mit der Bedingung x ≥ M;
       (4) bei x = 500 < M fehlt sie um genau π(1000) − π(500) = 73 Ecken.
-/

def isPrime (n : Nat) : Bool :=
  n ≥ 2 && (List.range (n - 2)).all (fun i => n % (i + 2) != 0)

def primesUpTo (x : Nat) : List Nat :=
  (List.range (x + 1)).filter isPrime

set_option maxRecDepth 4000000
set_option maxHeartbeats 0

/-- Summe von g über alle echten Anfangs-Tails (p :: rest) der Liste — strukturell über die Liste. -/
def sumTails (g : Nat → List Nat → Nat) : List Nat → Nat
  | [] => 0
  | p :: rest => g p rest + sumTails g rest

/-- Anzahl der k-elementigen Teilmengen (in Listenordnung) mit Produkt ≤ M — strukturell über k.
    Trick: p·q·… ≤ M ⇔ q·… ≤ ⌊M/p⌋ (p ≥ 1). -/
def simplices : Nat → List Nat → Nat → Nat
  | 0 => fun _ _ => 1
  | k + 1 => fun L M => sumTails (fun p rest => simplices k (rest.filter (fun q => p * q ≤ M)) (M / p)) L

def f (k x M : Nat) : Nat := simplices k (primesUpTo x) M

def chiTrunc (x M : Nat) : Int := (f 1 x M : Int) - f 2 x M + f 3 x M
def chiVoll (x M : Nat) : Int := (f 1 x M : Int) - f 2 x M + f 3 x M - f 4 x M + f 5 x M

/-- μ(n) per Probedivision ab p, mit Treibstoff (strukturell): 0 bei Quadratteiler, sonst (−1)^{Anzahl Primteiler}. -/
def muAux : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | fuel + 1, n, p =>
    if n ≤ 1 then 1
    else if n < p * p then -1
    else if n % (p * p) == 0 then 0
    else if n % p == 0 then - muAux fuel (n / p) (p + 1)
    else muAux fuel n (p + 1)

def mu (n : Nat) : Int := muAux 64 n 2

def mertens (M : Nat) : Int :=
  ((List.range M).map (fun i => mu (i + 1))).foldl (· + ·) 0

-- Kontrolle der μ-Definition an kleinen Werten
theorem mu_klein : mu 1 = 1 ∧ mu 2 = -1 ∧ mu 4 = 0 ∧ mu 6 = 1 ∧ mu 30 = -1 ∧ mu 12 = 0 ∧ mu 97 = -1 ∧ mu 1000 = 0 := by decide
theorem mertens_klein : mertens 1 = 1 ∧ mertens 2 = 0 ∧ mertens 10 = -1 ∧ mertens 100 = 1 := by decide

-- Die Kanten-Definition ist dieselbe wie in KonstanteW1.lean/Leerheit.lean (Kontrolle am Kipppunkt)
theorem f_kipppunkt : f 1 31 961 = 11 ∧ f 2 31 961 = 55 ∧ f 3 31 961 = 68 ∧ f 1 37 1000 = 12 ∧ f 2 37 1000 = 64 ∧ f 3 37 1000 = 77 := by decide

/-- (1) Die Buchzahlen bei x = 500, M = 1000: Trunkiert −58, voll −74. -/
theorem buch_500_1000 : f 1 500 1000 = 95 ∧ f 2 500 1000 = 288 ∧ f 3 500 1000 = 135 ∧ f 4 500 1000 = 16 ∧ f 5 500 1000 = 0
    ∧ chiTrunc 500 1000 = -58 ∧ chiVoll 500 1000 = -74 := by decide

/-- (2) Die Trunkierungslücke ist die Zahl der Tetraeder. -/
theorem trunkierungsluecke : chiVoll 500 1000 - chiTrunc 500 1000 = -(f 4 500 1000 : Int) := by decide

/-- (3) Die Möbius-Brücke bei x ≥ M: χ_voll(1000, 1000) = 1 − Mertens(1000). -/
theorem moebius_bruecke_1000 : chiVoll 1000 1000 = 1 - mertens 1000 ∧ mertens 1000 = 2 ∧ chiVoll 1000 1000 = -1 := by decide +kernel

/-- (4) Bei x = 500 < M = 1000 fehlt die Brücke um genau die fehlenden Ecken π(1000) − π(500) = 73. -/
theorem bedingung_x_ge_M : chiVoll 500 1000 - (1 - mertens 1000) = -((f 1 1000 1000 : Int) - f 1 500 1000)
    ∧ f 1 1000 1000 - f 1 500 1000 = 73 := by decide +kernel

#print axioms mu_klein
#print axioms mertens_klein
#print axioms f_kipppunkt
#print axioms buch_500_1000
#print axioms trunkierungsluecke
#print axioms moebius_bruecke_1000
#print axioms bedingung_x_ge_M
