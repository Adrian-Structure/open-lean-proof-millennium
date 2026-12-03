-- P06_Tabelle1.lean — PAPER-06 § 26.1 Tabelle 1: χ = V − E + T und κ = T/E bei Horizont X = M/2 (Ecken p ≤ X, Kanten pq ≤ M, Dreiecke pqr ≤ M).
-- Paper: M = 500 → χ = −31, κ = 0,4207; 1000 → −58, 0,4688; 5000 → −134, 0,6278; 10 000 → −131, 0,6923 (100 000 bleibt [B], zu groß für decide).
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
theorem t500 : f 1 250 500 = 53 ∧ f 2 250 500 = 145 ∧ f 3 250 500 = 61 ∧ (53 : Int) - 145 + 61 = -31 ∧ 61 * 10000 / 145 = 4206 := by decide +kernel
theorem t1000 : f 1 500 1000 = 95 ∧ f 2 500 1000 = 288 ∧ f 3 500 1000 = 135 ∧ (95 : Int) - 288 + 135 = -58 ∧ 135 * 10000 / 288 = 4687 := by decide +kernel
-- (5000 und 10000 in P06_Tabelle1_gross.lean)
-- theorem t5000 : f 1 2500 5000 = 367 ∧ f 2 2500 5000 = 1346 ∧ f 3 2500 5000 = 845 ∧ (367 : Int) - 1346 + 845 = -134 ∧ 845 * 10000 / 1346 = 6277 := by decide +kernel
-- theorem t10000 : f 1 5000 10000 = 669 ∧ f 2 5000 10000 = 2600 ∧ f 3 5000 10000 = 1800 ∧ (669 : Int) - 2600 + 1800 = -131 ∧ 1800 * 10000 / 2600 = 6923 := by decide +kernel
#print axioms t500
#print axioms t1000
