-- SaettigerDominanz.lean — 15.10.2026, Anna. Lean-Kern (import Std). PAPER-11 (Zenodo 18649918), Satz 3.7 + Korollar 3.8, allgemein + Instanz M = 1000.
import Std
set_option maxRecDepth 100000
namespace Saettiger
-- Satz 3.7 (Sättiger-Dominanz), allgemein: pq ≤ M ⇒ (p−1)(q−1) ≤ M; pqr ≤ M ⇒ (p−1)(q−1)(r−1) ≤ M. (Nat-Subtraktion; für p,q,r ≥ 1 ist das die Feynman-Identität.)
theorem kante (p q M : Nat) (h : p * q ≤ M) : (p - 1) * (q - 1) ≤ M :=
  Nat.le_trans (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)) h
theorem dreieck (p q r M : Nat) (h : p * q * r ≤ M) : (p - 1) * (q - 1) * (r - 1) ≤ M :=
  Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)) (Nat.sub_le r 1)) h
-- Feynman-Identität pq = (p−1)(q−1) + (p−1) + (q−1) + 1 (über Int, allgemein).
theorem feynman (p q : Int) : p * q = (p - 1) * (q - 1) + (p - 1) + (q - 1) + 1 := by
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
-- Korollar 3.8: χ_shf − χ_std = (T_add − T_prod) − (E_add − E_prod) (reine Algebra).
theorem chi_ungleichung (V Ep Tp Ea Ta : Int) : (V - Ea + Ta) - (V - Ep + Tp) = (Ta - Tp) - (Ea - Ep) := by omega
-- Instanz M = 1000 mit der Eckenregel des Papers (p ≤ √M, also p ≤ 31): Kanten/Dreiecke beider Regeln gezählt, Bem. 3.9 (χ_shf > χ_std) konkret.
def isPrime (n : Nat) : Bool := n ≥ 2 && (List.range (n - 2)).all (fun i => n % (i + 2) != 0)
def V1000 : List Nat := (List.range 32).filter isPrime
def pairs (L : List Nat) : List (Nat × Nat) := L.flatMap (fun p => (L.filter (fun q => p < q)).map (fun q => (p, q)))
def triples (L : List Nat) : List (Nat × Nat × Nat) := L.flatMap (fun p => (L.filter (fun q => p < q)).flatMap (fun q => (L.filter (fun r => q < r)).map (fun r => (p, q, r))))
def Eprod (M : Nat) : Nat := ((pairs V1000).filter (fun pq => pq.1 * pq.2 ≤ M)).length
def Eadd (M : Nat) : Nat := ((pairs V1000).filter (fun pq => (pq.1 - 1) * (pq.2 - 1) ≤ M)).length
def Tprod (M : Nat) : Nat := ((triples V1000).filter (fun t => t.1 * t.2.1 * t.2.2 ≤ M)).length
def Tadd (M : Nat) : Nat := ((triples V1000).filter (fun t => (t.1 - 1) * (t.2.1 - 1) * (t.2.2 - 1) ≤ M)).length
theorem instanz_1000 : V1000.length = 11 ∧ Eprod 1000 = 55 ∧ Tprod 1000 = 70 ∧ Eadd 1000 = 55 ∧ Tadd 1000 = 91 := by decide
theorem bem_3_9_bei_1000 : (11 : Int) - Eadd 1000 + Tadd 1000 > (11 : Int) - Eprod 1000 + Tprod 1000 := by decide
theorem dominanz_1000 : Eprod 1000 ≤ Eadd 1000 ∧ Tprod 1000 ≤ Tadd 1000 := by decide
end Saettiger
#print axioms Saettiger.kante
#print axioms Saettiger.dreieck
#print axioms Saettiger.feynman
#print axioms Saettiger.chi_ungleichung
#print axioms Saettiger.instanz_1000
#print axioms Saettiger.bem_3_9_bei_1000
#print axioms Saettiger.dominanz_1000
