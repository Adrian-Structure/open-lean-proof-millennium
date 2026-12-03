import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Schritt 2 der Kette: Robertos Komplex ist *shifted*

Die Seiten von `K_{x,M}` sind die endlichen Primzahlmengen mit Produkt `≤ M`.
`shifted` heisst: ersetzt man ein Element einer Seite durch ein **kleineres**,
das noch nicht darin ist, so ist das Ergebnis wieder eine Seite.

Daraus folgt (Duval-Reiner 1999) Laplace-Integralitaet, daraus (Bjoerner-Kalai)
die Betti-Formel, daraus `sum (-1)^(i-1) betti_(i-1) = -M(M)` exakt.

Hier steht nur Schritt 2. Primalitaet wird nicht gebraucht.
-/

open Finset

/-- Ersetzt man `i` in `S` durch ein kleineres `j ∉ S`, so schrumpft das Produkt. -/
theorem prod_replace_le (S : Finset ℕ) {i j : ℕ}
    (hi : i ∈ S) (hj : j ∉ S) (hji : j ≤ i) :
    ∏ p ∈ insert j (S.erase i), p ≤ ∏ p ∈ S, p := by
  have hj' : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
  rw [prod_insert hj', ← Finset.prod_erase_mul S _ hi, mul_comm]
  gcongr

/-- **Der Komplex ist shifted.** -/
theorem shifted {M : ℕ} (S : Finset ℕ) {i j : ℕ}
    (hi : i ∈ S) (hj : j ∉ S) (hji : j ≤ i)
    (hS : ∏ p ∈ S, p ≤ M) :
    ∏ p ∈ insert j (S.erase i), p ≤ M :=
  le_trans (prod_replace_le S hi hj hji) hS

#print axioms shifted
