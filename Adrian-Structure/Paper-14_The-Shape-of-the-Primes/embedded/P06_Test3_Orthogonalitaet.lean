-- P06_Test3_Orthogonalitaet.lean — PAPER-06 § 6 / TEST 3 („A′ ⊥ P′ an Primzahlen, 100 %") so, wie das Skript ADRIAN_STRUCTURE_CLAY_VERIFICATION.py es misst:
--   dP = count_products(p+1) − count_products(p), count_products(x) = #{(q,r): q<r prim ≤ x, q·r ≤ 1000}; „orthogonal" ⇔ |dP| < 0,5; getestet 5 ≤ p ≤ 450.
-- Befund im Kern: (1) dP ist für JEDE Primzahl p ≥ 3 null, weil p+1 gerade und nicht prim ist — die Primzahlmenge ändert sich von p nach p+1 nicht.
--     Der Test kann also nicht fehlschlagen; seine 100 % sind die Indizierung, nicht die Struktur. (2) Die inhaltliche Aussage „P′(p) = 0 an der Primzahl
--     selbst" ist unter der Skript-Definition FALSCH: beim Schritt p−1 → p kommt mit p die Kante (2, p) hinzu, sobald 2p ≤ 1000 — für alle Primzahlen 5 ≤ p ≤ 450
--     wächst E um mindestens 1. (3) Was stimmt und im Kern allgemein steht: an einer Primzahl springt π um 1 und die Zahl der zusammengesetzten Zahlen nicht
--     (P06_Pfad1_Konstrukte.lean: orthogonal). → Status für Roberto: „braucht Info" — welches P′ ist gemeint? Nicht „falsch", aber so, wie das Skript misst, leer.
import Std
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace P06T3
def isPrime (n : Nat) : Bool := n ≥ 2 && (List.range (n - 2)).all (fun i => n % (i + 2) != 0)
def primesUpTo (x : Nat) : List Nat := (List.range (x + 1)).filter isPrime
def countProducts (x M : Nat) : Nat := ((primesUpTo x).flatMap (fun q => ((primesUpTo x).filter (fun r => q < r && q * r ≤ M)).map (fun _ => 1))).length
-- (1) gerade Zahlen ≥ 4 sind nicht prim.
theorem even_not_prime (n : Nat) (h4 : 4 ≤ n) (he : n % 2 = 0) : isPrime n = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  unfold isPrime at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h0 := h.2 0 (List.mem_range.mpr (by omega))
  rw [show n % (0 + 2) = 0 from he] at h0
  exact absurd h0 (by decide)
theorem primes_p_plus_1 (p : Nat) (hp : isPrime p = true) (h3 : 3 ≤ p) (hodd : p % 2 = 1) : primesUpTo (p + 1) = primesUpTo p := by
  unfold primesUpTo; rw [List.range_succ, List.filter_append]
  have : isPrime (p + 1) = false := even_not_prime (p + 1) (by omega) (by omega)
  simp [List.filter, this]
-- Folge: dP = 0 für jede ungerade Primzahl — unabhängig von M, unabhängig von der Struktur.
theorem dP_ist_null (p M : Nat) (hp : isPrime p = true) (h3 : 3 ≤ p) (hodd : p % 2 = 1) : countProducts (p + 1) M = countProducts p M := by
  unfold countProducts; rw [primes_p_plus_1 p hp h3 hodd]
-- (2) Beim Schritt p−1 → p wächst die Kantenzahl für alle Primzahlen 5 ≤ p ≤ 450 (M = 1000) um mindestens 1 — Instanz, Kern.
def primes5to450 : List Nat := (List.range 451).filter (fun p => isPrime p && p ≥ 5)
theorem kante_kommt_hinzu : primes5to450.all (fun p => decide (countProducts (p - 1) 1000 + 1 ≤ countProducts p 1000)) = true := by decide +kernel
theorem anzahl_getestet : primes5to450.length = 85 := by decide +kernel
end P06T3
#print axioms P06T3.even_not_prime
#print axioms P06T3.primes_p_plus_1
#print axioms P06T3.dP_ist_null
#print axioms P06T3.kante_kommt_hinzu
