-- EulerPoincare.lean — 16.10.2026, Anna-b1. Lean-Kern. Robertos Stoß (Gauß–Bonnet, Poincaré, Hopf/Noether): χ als Wechselsumme der Seitenzahlen.
-- Hopf: geschlossene Mannigfaltigkeiten ungerader Dimension haben χ = 0 (Poincaré-Dualität); gerade Dimension: χ(S^{2n}) = 2.
-- Aus den f-Vektoren der Paper-Tabelle (§ 5): Rand des 24-Zells = S³ (χ = 0), Rand des rektifizierten 5-Orthoplex = S⁴ (χ = 2).
-- Status: Arithmetik im Kern aus den gegebenen Zahlen; V, E, T stehen in Strang.lean [A], die Zellenzahlen 24 / 240 / 42 sind Literatur [B].
-- Gauß' Winkeldefekt: Winkelsumme − π = ∫K. Für die 81° der Achsen: Defekt 90° − 81° = 9° — Krümmung, keine Zählung (nicht im Kern, reell).
import Std
namespace EP
-- 24-Zell: (V, E, F, C) = (24, 96, 96, 24): Rand S³, χ = 0.
theorem zell24_rand_S3 : (24 : Int) - 96 + 96 - 24 = 0 := by decide
-- rektifiziertes 5-Orthoplex: (V, E, F, C, Z) = (40, 240, 400, 240, 42): Rand S⁴, χ = 2.
theorem d5_rand_S4 : (40 : Int) - 240 + 400 - 240 + 42 = 2 := by decide
-- Kuboktaeder (D₃): (12, 24, 14 Flächen: 8 Dreiecke + 6 Quadrate): Rand S², χ = 2.
theorem d3_rand_S2 : (12 : Int) - 24 + (8 + 6) = 2 := by decide
-- Hopfs Vorzeichenbeobachtung in der kleinsten Form: Wechselsumme eines Simplex-Randes (Dreieck, Tetraeder) ist 2 bzw. 0:
theorem dreieck_rand : (3 : Int) - 3 = 0 ∧ (4 : Int) - 6 + 4 = 2 := by decide   -- S¹: χ = 0, S²: χ = 2
-- Winkeldefekt als Zahl: 90 − 81 = 9 (Grad), 2,5·360·ω₃ ≈ 9,045 (skaliert ×10⁶): 900·10050 = 9 045 000 → 9,045°.
theorem winkeldefekt : (90 : Int) - 81 = 9 ∧ 900 * 10050 = 9045000 := by decide
end EP
#print axioms EP.d5_rand_S4
#print axioms EP.zell24_rand_S3
