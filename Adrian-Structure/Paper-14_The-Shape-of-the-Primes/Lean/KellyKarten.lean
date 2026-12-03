-- KellyKarten.lean — 15.10.2026, Anna. Lean-Kern. Kellys Lemma am Primzahlkomplex, Instanz M = 1000 (Karten-Paper 06.10.2026):
-- Ecken p ≤ M/2, Kanten pq ≤ M, Dreiecke pqr ≤ M; Kartensummen Σ_v f_d(K−v) = f_d·(n−d−1) → 8930/94 = 95, 26784/93 = 288, 12420/92 = 135.
import Std
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def isPrime (n : Nat) : Bool := n ≥ 2 && (List.range (n - 2)).all (fun i => n % (i + 2) != 0)
def V : List Nat := (List.range 501).filter isPrime
def pairs (L : List Nat) : List (Nat × Nat) := L.flatMap (fun p => (L.filter (fun q => p < q)).map (fun q => (p, q)))
def triples (L : List Nat) : List (Nat × Nat × Nat) := L.flatMap (fun p => (L.filter (fun q => p < q)).flatMap (fun q => (L.filter (fun r => q < r)).map (fun r => (p, q, r))))
def E : List (Nat × Nat) := (pairs V).filter (fun e => e.1 * e.2 ≤ 1000)
def T : List (Nat × Nat × Nat) := (triples V).filter (fun t => t.1 * t.2.1 * t.2.2 ≤ 1000)
-- Karte K−v: alles ohne die Ecke v. Kartensummen über alle v.
def kartenV : Nat := (V.map (fun v => (V.filter (fun w => w != v)).length)).foldl (· + ·) 0
def kartenE : Nat := (V.map (fun v => (E.filter (fun e => e.1 != v && e.2 != v)).length)).foldl (· + ·) 0
def kartenT : Nat := (V.map (fun v => (T.filter (fun t => t.1 != v && t.2.1 != v && t.2.2 != v)).length)).foldl (· + ·) 0
theorem direkt : V.length = 95 ∧ E.length = 288 ∧ T.length = 135 := by decide
theorem kartensummen : kartenV = 8930 ∧ kartenE = 26784 ∧ kartenT = 12420 := by decide +kernel
-- Kelly: Σ_v f_d(K−v) = f_d · (n − d − 1), hier n = 95: d = 0 → ·94, d = 1 → ·93, d = 2 → ·92.
theorem kelly_1000 : kartenV = V.length * (95 - 1) ∧ kartenE = E.length * (95 - 2) ∧ kartenT = T.length * (95 - 3) := by decide +kernel
-- Die normierten Anteile des Karten-Papers: (E, T, V)/(V+E+T) = 288/518, 135/518, 95/518 = 144/259, 135/518, 95/518.
theorem anteile : V.length + E.length + T.length = 518 ∧ 2 * 144 = 288 ∧ 2 * 259 = 518 := by decide
#print axioms direkt
#print axioms kartensummen
#print axioms kelly_1000
