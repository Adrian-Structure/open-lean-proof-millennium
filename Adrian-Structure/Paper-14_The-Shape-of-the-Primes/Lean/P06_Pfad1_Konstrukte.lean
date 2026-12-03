-- P06_Pfad1_Konstrukte.lean — PAPER-06 § 6 (vier Konstrukte: A′ ≠ 0, P′ ≈ 0 an Primzahlen, „A′ ⊥ P′, 100 %") und Pfad 1 („χ ändert sich NUR an Primzahlen").
-- Im Kern ALLGEMEIN: (a) ist x keine Primzahl, so ist primesUpTo x = primesUpTo (x−1), also V, E, T und χ unverändert — χ ändert sich nur an Primzahlen;
-- (b) an einer Primzahl p springt π um 1 (A′ = 1) und die Anzahl der zusammengesetzten Zahlen ≤ x springt nicht (P′ = 0); an Nicht-Primzahlen umgekehrt —
-- genau einer der beiden Zähler bewegt sich: das ist die „Orthogonalität" der Konstrukte, als Satz.
import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P06P1
def isPrime (n : Nat) : Bool := n ≥ 2 && (List.range (n - 2)).all (fun i => n % (i + 2) != 0)
def primesUpTo (x : Nat) : List Nat := (List.range (x + 1)).filter isPrime
def piN (x : Nat) : Nat := (primesUpTo x).length
-- zusammengesetzte Zahlen ≤ x (≥ 4, nicht prim)
def compUpTo (x : Nat) : Nat := ((List.range (x + 1)).filter (fun n => n ≥ 4 && !isPrime n)).length
theorem primesUpTo_succ (x : Nat) : primesUpTo (x + 1) = primesUpTo x ++ (if isPrime (x + 1) then [x + 1] else []) := by
  unfold primesUpTo; rw [List.range_succ, List.filter_append]
  cases h : isPrime (x + 1) <;> simp [List.filter, h]
-- (a) χ ändert sich nur an Primzahlen: ist x+1 keine Primzahl, bleibt die Eckenliste gleich — damit jede daraus gebaute Zahl (V, E, T, χ).
theorem keine_aenderung_ohne_primzahl (x : Nat) (h : isPrime (x + 1) = false) : primesUpTo (x + 1) = primesUpTo x := by
  rw [primesUpTo_succ, h]; simp
-- (b) A′ und P′: genau einer der beiden Zähler springt.
theorem pi_springt (x : Nat) (h : isPrime (x + 1) = true) : piN (x + 1) = piN x + 1 := by
  unfold piN; rw [primesUpTo_succ, h]; simp
theorem pi_bleibt (x : Nat) (h : isPrime (x + 1) = false) : piN (x + 1) = piN x := by
  unfold piN; rw [keine_aenderung_ohne_primzahl x h]
theorem comp_bleibt_an_primzahl (x : Nat) (h : isPrime (x + 1) = true) : compUpTo (x + 1) = compUpTo x := by
  unfold compUpTo; rw [List.range_succ, List.filter_append]; simp [List.filter, h]
theorem comp_springt_an_zusammengesetzter (x : Nat) (h : isPrime (x + 1) = false) (h4 : x + 1 ≥ 4) : compUpTo (x + 1) = compUpTo x + 1 := by
  unfold compUpTo; rw [List.range_succ, List.filter_append]; simp [List.filter, h, h4]
-- Orthogonalität als Satz: für jedes x ≥ 3 bewegt sich genau einer der beiden Zähler beim Schritt x → x+1.
theorem orthogonal (x : Nat) (h4 : x + 1 ≥ 4) :
    (piN (x + 1) = piN x + 1 ∧ compUpTo (x + 1) = compUpTo x) ∨ (piN (x + 1) = piN x ∧ compUpTo (x + 1) = compUpTo x + 1) := by
  cases h : isPrime (x + 1)
  · right; exact ⟨pi_bleibt x h, comp_springt_an_zusammengesetzter x h h4⟩
  · left; exact ⟨pi_springt x h, comp_bleibt_an_primzahl x h⟩
-- Instanz: π(1000) = 168, zusammengesetzte ≤ 1000: 1000 − 168 − 1 = 831.
theorem instanz_1000 : piN 1000 = 168 ∧ compUpTo 1000 = 831 := by decide +kernel
end P06P1
#print axioms P06P1.keine_aenderung_ohne_primzahl
#print axioms P06P1.orthogonal
#print axioms P06P1.instanz_1000
