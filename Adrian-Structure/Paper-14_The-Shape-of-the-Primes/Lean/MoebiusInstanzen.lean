-- MoebiusInstanzen.lean — 15.10.2026, Anna. Lean-Kern. Möbius-Brücke χ_voll(M,M) = 1 − Mertens(M) für M = 30, 100, 250, 500, 1000, 2000
-- (Buch § 8.8, Abb. 4; Arbeitsprogramm Kandidat 1). Definitionen wie MoebiusBruecke.lean.
import Std
set_option maxRecDepth 4000000
set_option maxHeartbeats 0
def isPrime (n : Nat) : Bool := n ≥ 2 && (List.range (n - 2)).all (fun i => n % (i + 2) != 0)
def primesUpTo (x : Nat) : List Nat := (List.range (x + 1)).filter isPrime
def sumTails (g : Nat → List Nat → Nat) : List Nat → Nat
  | [] => 0
  | p :: rest => g p rest + sumTails g rest
def simplices : Nat → List Nat → Nat → Nat
  | 0 => fun _ _ => 1
  | k + 1 => fun L M => sumTails (fun p rest => simplices k (rest.filter (fun q => p * q ≤ M)) (M / p)) L
def f (k x M : Nat) : Nat := simplices k (primesUpTo x) M
def chiVoll (x M : Nat) : Int := (f 1 x M : Int) - f 2 x M + f 3 x M - f 4 x M + f 5 x M
def muAux : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | fuel + 1, n, p =>
    if n ≤ 1 then 1 else if n < p * p then -1 else if n % (p * p) == 0 then 0
    else if n % p == 0 then - muAux fuel (n / p) (p + 1) else muAux fuel n (p + 1)
def mu (n : Nat) : Int := muAux 64 n 2
def mertens (M : Nat) : Int := ((List.range M).map (fun i => mu (i + 1))).foldl (· + ·) 0
theorem bruecke_30 : chiVoll 30 30 = 1 - mertens 30 ∧ chiVoll 30 30 = 4 := by decide +kernel
theorem bruecke_100 : chiVoll 100 100 = 1 - mertens 100 ∧ chiVoll 100 100 = 0 := by decide +kernel
theorem bruecke_250 : chiVoll 250 250 = 1 - mertens 250 ∧ chiVoll 250 250 = 2 := by decide +kernel
theorem bruecke_500 : chiVoll 500 500 = 1 - mertens 500 ∧ chiVoll 500 500 = 7 := by decide +kernel
theorem bruecke_1000 : chiVoll 1000 1000 = 1 - mertens 1000 ∧ chiVoll 1000 1000 = -1 := by decide +kernel
theorem bruecke_2000 : chiVoll 2000 2000 = 1 - mertens 2000 ∧ chiVoll 2000 2000 = -4 ∧ f 4 2000 2000 = 46 := by decide +kernel
#print axioms bruecke_30
#print axioms bruecke_500
#print axioms bruecke_2000
