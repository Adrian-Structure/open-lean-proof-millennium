-- MoebiusPotenzspur.lean — 17.10.2026, Anna-b1. Lean-Kern (import Std, kein Mathlib).
-- Robertos Erkenntnis 17.10.: „Die Atome sind ✱90" (Principia, Ahnenrelation): die Möbius-Formel χ = 1 − Σ μ(n)
-- vergisst den Schrittindex (Vielfachheit der Primfaktoren). Eine Sprosse höher auf der Leiter des Vergessens
-- (Multimenge statt Menge) zählt die Liouville-Funktion λ(n) = (−1)^Ω(n) jeden Schritt der Potenzspur.
-- Hier im Kern: (1) Instanzen χ_Menge = 1 − M(B) und χ_Multimenge = 1 − L(B) für B = 30…2000,
-- (2) die Skalen-Identität L(B) = Σ_k M(⌊B/k²⌋) (die Potenzspur ist der Mengen-Komplex auf allen Quadratfenstern k²),
-- (3) μ(n) ∈ {0, λ(n)} und λ(n) ∈ {±1} für alle n ≤ 2000, (4) Pólya: alle L(b) ≤ 0 für 2 ≤ b ≤ 2000
--     (bekannt: bricht erst bei 906 150 257, Haselgrove 1958 / Tanaka 1980 — hier NICHT bewiesen, nur die Instanz).
import Std
set_option maxRecDepth 4000000
set_option maxHeartbeats 0

-- Möbius wie in MoebiusInstanzen.lean (Treibstoff-Rekursion, damit der Kern rechnet)
def muAux : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | fuel + 1, n, p =>
    if n ≤ 1 then 1 else if n < p * p then -1 else if n % (p * p) == 0 then 0
    else if n % p == 0 then - muAux fuel (n / p) (p + 1) else muAux fuel n (p + 1)
def mu (n : Nat) : Int := muAux 200 n 2
def mertens (B : Nat) : Int := ((List.range B).map (fun i => mu (i + 1))).foldl (· + ·) 0

-- Ω(n) = Zahl der Primfaktoren mit Vielfachheit (jeder Schritt der Potenzspur zählt)
def omegaAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, n, p =>
    if n ≤ 1 then 0 else if n < p * p then 1
    else if n % p == 0 then 1 + omegaAux fuel (n / p) p else omegaAux fuel n (p + 1)
def bigOmega (n : Nat) : Nat := omegaAux 200 n 2
-- Liouville λ(n) = (−1)^Ω(n)
def lam (n : Nat) : Int := if bigOmega n % 2 == 0 then 1 else -1
def liouvilleSum (B : Nat) : Int := ((List.range B).map (fun i => lam (i + 1))).foldl (· + ·) 0

def chiMenge (B : Nat) : Int := 1 - mertens B          -- Möbius-Brücke (Mengen-Stufe)
def chiMultimenge (B : Nat) : Int := 1 - liouvilleSum B -- Potenzspur mitgeführt (Multimengen-Stufe)

-- Σ_{k ≥ 1, k² ≤ B} M(⌊B/k²⌋)
def skalenSumme (B : Nat) : Int :=
  (((List.range B).filter (fun k => (k + 1) * (k + 1) ≤ B)).map (fun k => mertens (B / ((k + 1) * (k + 1))))).foldl (· + ·) 0

-- Pólya-Prüfung in einem Durchlauf: alle Teilsummen L(b) für 2 ≤ b ≤ B sind ≤ 0
def polyaBis (B : Nat) : Bool :=
  let step := fun (acc : Int × Bool) (i : Nat) =>
    let s := acc.1 + lam (i + 1)
    (s, acc.2 && (i + 1 < 2 || s ≤ 0))
  ((List.range B).foldl step (0, true)).2

-- (1) Instanzen beider Stufen
theorem stufen_30   : chiMenge 30   = 4  ∧ chiMultimenge 30   = 5  := by decide +kernel
theorem stufen_100  : chiMenge 100  = 0  ∧ chiMultimenge 100  = 3  := by decide +kernel
theorem stufen_250  : chiMenge 250  = 2  ∧ chiMultimenge 250  = 7  := by decide +kernel
theorem stufen_500  : chiMenge 500  = 7  ∧ chiMultimenge 500  = 21 := by decide +kernel
theorem stufen_1000 : chiMenge 1000 = -1 ∧ chiMultimenge 1000 = 15 := by decide +kernel
theorem stufen_2000 : chiMenge 2000 = -4 ∧ chiMultimenge 2000 = 23 := by decide +kernel
-- Differenz = Beitrag der Potenzspur (nicht quadratfreie n)
theorem potenzspur_1000 : mertens 1000 - liouvilleSum 1000 = 16 := by decide +kernel

-- (2) Skalen-Identität L(B) = Σ_k M(⌊B/k²⌋)
theorem skalen_30   : liouvilleSum 30   = skalenSumme 30   := by decide +kernel
theorem skalen_100  : liouvilleSum 100  = skalenSumme 100  := by decide +kernel
theorem skalen_250  : liouvilleSum 250  = skalenSumme 250  := by decide +kernel
theorem skalen_500  : liouvilleSum 500  = skalenSumme 500  := by decide +kernel
theorem skalen_1000 : liouvilleSum 1000 = skalenSumme 1000 := by decide +kernel
theorem skalen_2000 : liouvilleSum 2000 = skalenSumme 2000 := by decide +kernel

-- (3) μ vergisst, λ behält: für alle n ≤ 2000 ist μ(n) = 0 oder μ(n) = λ(n); λ ist nie 0
theorem mu_null_oder_lam : ∀ n, n < 2001 → (mu n = 0 ∨ mu n = lam n) := by decide +kernel
theorem lam_plus_minus_eins : ∀ n, n < 2001 → (lam n = 1 ∨ lam n = -1) := by decide +kernel
theorem lam_ne_zero (n : Nat) : lam n ≠ 0 := by
  unfold lam; split <;> decide

-- (4) Pólya-Instanz: alle Teilsummen L(b), 2 ≤ b ≤ 2000, sind ≤ 0 (Allaussage ist FALSCH ab 906 150 257)
theorem polya_bis_2000 : polyaBis 2000 = true := by decide +kernel

#print axioms stufen_2000
#print axioms skalen_2000
#print axioms mu_null_oder_lam
#print axioms lam_ne_zero
#print axioms polya_bis_2000
