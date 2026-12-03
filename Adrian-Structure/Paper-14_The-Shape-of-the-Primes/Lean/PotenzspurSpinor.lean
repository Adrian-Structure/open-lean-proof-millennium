-- PotenzspurSpinor.lean — 17.10.2026, Anna-b1. Lean-Kern (import Std, kein Mathlib).
-- Robertos Schritt 17.10. 01:05 (Tafel Station 6, Spinor/4π): „Zeta wiederholt sich erst bei 4π — berücksichtigen wir den Quaternionen-Flip."
-- Lesart, hier im Kern: Die Liouville-Funktion λ(n) = (−1)^Ω(n) IST das Spinor-Vorzeichen der Potenzspur.
-- Jeder Primfaktor-Schritt ist eine Vierteldrehung zweimal, i² = −1 = R(2π): sichtbare Lage gleich, Vorzeichen geflippt.
-- Zwei Schritte (ein Quadrat p²) sind i⁴ = +1 = R(4π): vollständige Rückkehr. Möbius setzt die Rückkehr auf 0 (blind),
-- Liouville sieht sie als +1. Darum sind die Quadrate k² die Rückkehr-Terme der Skalen-Identität L(B) = Σ_k M(⌊B/k²⌋),
-- und darum ist Σ λ(n) n^{-s} = ζ(2s)/ζ(s): ζ(2s) = Σ k^{-2s} ist die Summe der Rückkehrer.
import Std
set_option maxRecDepth 4000000
set_option maxHeartbeats 0

-- i^k als Int-Paar (re, im): 1, i, −1, −i, …
def ipow (k : Nat) : Int × Int :=
  match k % 4 with
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 0) | _ => (0, -1)

-- allgemein (kein decide): Flip bei +2 (= 2π), Rückkehr bei +4 (= 4π)
theorem ipow_flip (k : Nat) : ipow (k + 2) = (-(ipow k).1, -(ipow k).2) := by
  unfold ipow
  have h : (k + 2) % 4 = (k % 4 + 2) % 4 := by omega
  rw [h]
  have hk : k % 4 < 4 := Nat.mod_lt _ (by decide)
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;> simp [h]
theorem ipow_return (k : Nat) : ipow (k + 4) = ipow k := by
  unfold ipow
  have h : (k + 4) % 4 = k % 4 := by omega
  rw [h]
theorem ipow_two : ipow 2 = (-1, 0) := by decide
theorem ipow_four : ipow 4 = (1, 0) := by decide

-- Ω und λ wie in MoebiusPotenzspur.lean; μ wie in MoebiusInstanzen.lean
def omegaAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, n, p =>
    if n ≤ 1 then 0 else if n < p * p then 1
    else if n % p == 0 then 1 + omegaAux fuel (n / p) p else omegaAux fuel n (p + 1)
def bigOmega (n : Nat) : Nat := omegaAux 200 n 2
def lam (n : Nat) : Int := if bigOmega n % 2 == 0 then 1 else -1
def muAux : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | fuel + 1, n, p =>
    if n ≤ 1 then 1 else if n < p * p then -1 else if n % (p * p) == 0 then 0
    else if n % p == 0 then - muAux fuel (n / p) (p + 1) else muAux fuel n (p + 1)
def mu (n : Nat) : Int := muAux 200 n 2
def isPrime (n : Nat) : Bool := n ≥ 2 && (List.range (n - 2)).all (fun i => n % (i + 2) != 0)

-- (1) λ(n) ist der Realteil von i^{2Ω(n)}: jeder Primfaktor-Schritt = i², für alle n ≤ 2000
theorem lam_ist_spinor : ∀ n, n < 2001 → ipow (2 * bigOmega n) = (lam n, 0) := by decide +kernel
-- (2) Primzahl = ein Schritt = Flip: λ(p) = −1 = R(2π) (alle Primzahlen bis 2000)
theorem prim_ist_flip : ∀ p, p < 2001 → isPrime p = true → lam p = -1 := by decide +kernel
-- (3) Quadrat = zwei Schritte = Rückkehr: λ(k²) = +1 = R(4π); Möbius ist dort blind: μ(k²) = 0 (k = 2…44, k² ≤ 2000)
theorem quadrat_ist_rueckkehr : ∀ k, k < 45 → lam (k * k) = 1 := by decide +kernel
theorem moebius_blind_fuer_rueckkehr : ∀ k, k < 45 → 2 ≤ k → mu (k * k) = 0 := by decide +kernel
-- (4) Ω eines Quadrats ist gerade: Ω(k²) = 2·Ω(k) (k ≤ 44) — die Rückkehr ist exakt der Doppelschritt
theorem omega_quadrat : ∀ k, k < 45 → bigOmega (k * k) = 2 * bigOmega k := by decide +kernel
-- (5) Vollständige Multiplikativität auf Instanzen: λ(m·n) = λ(m)·λ(n) für 1 ≤ m, n ≤ 60 (Schritte addieren sich = Drehungen addieren sich; n = 0 ausgenommen)
theorem lam_mult : ∀ m, m < 61 → 1 ≤ m → ∀ n, n < 61 → 1 ≤ n → lam (m * n) = lam m * lam n := by decide +kernel

#print axioms ipow_flip
#print axioms ipow_return
#print axioms lam_ist_spinor
#print axioms prim_ist_flip
#print axioms quadrat_ist_rueckkehr
#print axioms moebius_blind_fuer_rueckkehr
#print axioms lam_mult
