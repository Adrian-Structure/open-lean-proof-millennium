-- StehendeWelle.lean — 15.10.2026, Anna-Zeta. Lean-Kern (import Std, kein Mathlib).
-- Die stehende Welle (PAPER-11 § 11.2–11.3, Skript adrian_riemann_standing_wave_v2.py 28.08.2026) als Algebra:
-- eine stehende Welle ist die Summe zweier Gegendrehungen gleicher Amplitude; ein konjugiertes Paar mit reellem
-- Produkt liegt auf dem Kreis (Vieta + Konjugation = Kreis = Re s = ½); die trivialen Nullstellen sind die Knoten.
-- Komplexe Zahlen über Int (wie ZhangFaktor/KarinQuaternionen mit y = z = 0).
import Std
namespace StehendeWelle
structure C where (re im : Int)
deriving DecidableEq, Repr
def mul (p q : C) : C := ⟨p.re*q.re - p.im*q.im, p.re*q.im + p.im*q.re⟩
def conj (p : C) : C := ⟨p.re, -p.im⟩
def add (p q : C) : C := ⟨p.re+q.re, p.im+q.im⟩
def sub (p q : C) : C := ⟨p.re-q.re, p.im-q.im⟩
def normSq (p : C) : Int := p.re*p.re + p.im*p.im

-- 1. Zwei Gegendrehungen gleicher Amplitude: die Summe ist reell (stehende Welle), die Differenz rein imaginär (Sinus).
theorem summe_reell (a b : Int) : add ⟨a, b⟩ (conj ⟨a, b⟩) = ⟨2*a, 0⟩ := by
  unfold add conj; dsimp only; congr 1 <;> omega
theorem differenz_imaginaer (a b : Int) : sub ⟨a, b⟩ (conj ⟨a, b⟩) = ⟨0, 2*b⟩ := by
  unfold sub conj; dsimp only; congr 1 <;> omega

-- 2. KREIS. Ist das Paar konjugiert und sein Produkt die reelle Zahl N (Vieta: 1/q), dann liegt es auf |u|² = N.
--    Auf dem Graphen: konjugierte Ihara-Wurzeln mit u₁u₂ = 1/q liegen auf |u| = 1/√q, also Re s = ½.
theorem produkt_konj (a b : Int) : mul ⟨a, b⟩ (conj ⟨a, b⟩) = ⟨normSq ⟨a, b⟩, 0⟩ := by
  unfold mul conj normSq
  dsimp only
  have h1 : b*(-b) = -(b*b) := Int.mul_neg b b
  have h2 : a*(-b) = -(a*b) := Int.mul_neg a b
  have h3 : b*a = a*b := Int.mul_comm b a
  congr 1 <;> omega
theorem kreis (a b N : Int) (h : mul ⟨a, b⟩ (conj ⟨a, b⟩) = ⟨N, 0⟩) : normSq ⟨a, b⟩ = N := by
  rw [produkt_konj] at h
  exact congrArg C.re h

-- 3. LAUFEND statt stehend: zwei reelle, verschiedene Wurzeln mit demselben Produkt haben verschiedene Beträge.
--    D₆: u = 1/3 und 1/5, skaliert ×15: 5 und 3; Produkt 15 = q·(Vieta-Skalierung), Beträge 25 ≠ 9.
theorem laufend_d6 : mul ⟨5, 0⟩ ⟨3, 0⟩ = ⟨15, 0⟩ ∧ normSq ⟨5, 0⟩ ≠ normSq ⟨3, 0⟩ := by decide
--    D₅: Wurzeln (3 ± i·r)/11 mit r² = 2 (keine reelle Wurzel: ZhangEndlich.d5_keine_reelle_wurzel);
--    Vieta-Summe 6/11 = 2·3/11, Vieta-Produkt (9 + r²)/121 = 11/121 = 1/11 — der Kreis |u|² = 1/q.
theorem stehend_d5 : 2*3 = 6 ∧ 3*3 + 2 = 11 := by decide

-- 4. KNOTEN. i^(2k) = (−1)^k ist reell; damit ist i^(2k) − conj(i^(2k)) = 0: der Sinus sin(πs/2) = (e^{iπs/2} − e^{−iπs/2})/2i
--    verschwindet bei s = −2k. Die trivialen Nullstellen sind die Knoten der Gegendrehung (PAPER-11 § 11.2, „Erdung").
def i : C := ⟨0, 1⟩
def ipow : Nat → C
  | 0 => ⟨1, 0⟩
  | n+1 => mul i (ipow n)
theorem ipow_two (k : Nat) : ipow (2*k) = ⟨(-1)^k, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k + 1 + 1 by omega]
    simp only [ipow, ih]
    unfold mul i
    dsimp only
    simp only [Int.zero_mul, Int.mul_zero, Int.one_mul, Int.sub_zero, Int.zero_add, Int.zero_sub, Int.add_zero]
    rw [Int.pow_succ, Int.mul_neg, Int.mul_one]
theorem ipow_vier : ipow 4 = ⟨1, 0⟩ := by decide
theorem ipow_zwei : ipow 2 = ⟨-1, 0⟩ := by decide
theorem knoten (k : Nat) : sub (ipow (2*k)) (conj (ipow (2*k))) = ⟨0, 0⟩ := by
  rw [ipow_two]; unfold sub conj; dsimp only; congr 1 <;> omega
-- Zwischen den Knoten (ungerade Potenz) ist die Differenz nicht null: i^(2k+1) = ±i.
theorem ipow_odd (k : Nat) : ipow (2*k+1) = ⟨0, (-1)^k⟩ := by
  show mul i (ipow (2*k)) = _
  rw [ipow_two]; unfold mul i
  dsimp only
  congr 1 <;> simp only [Int.zero_mul, Int.mul_zero, Int.one_mul, Int.sub_zero, Int.zero_add, Int.add_zero]
theorem bauch (k : Nat) : sub (ipow (2*k+1)) (conj (ipow (2*k+1))) = ⟨0, 2*(-1)^k⟩ := by
  rw [ipow_odd]; unfold sub conj; dsimp only; congr 1 <;> omega

-- 5b. FLIP UND RÜCKKEHR (Roberto 02:15: „Das ist, wieso Zeta bei 2π geflippt ist und erst bei 4π wieder seinen Ausgangspunkt hat").
--     i^(n+2) = −i^n: nach der halben Periode nur das Vorzeichen gewechselt (2π: Flip); i^(n+4) = i^n: erst nach der vollen (4π) zurück.
--     In der Funktionalgleichung ist sin(πs/2) = (i^s − i^{−s})/2i: Periode 4 in s, Vorzeichenwechsel bei s ↦ s+2.
def neg (p : C) : C := ⟨-p.re, -p.im⟩
theorem ipow_add_two (n : Nat) : ipow (n+2) = neg (ipow n) := by
  show mul i (mul i (ipow n)) = neg (ipow n)
  rcases ipow n with ⟨a, b⟩
  unfold mul i neg; dsimp only
  congr 1 <;> omega
theorem ipow_add_four (n : Nat) : ipow (n+4) = ipow n := by
  rw [show n+4 = (n+2)+2 by omega, ipow_add_two, ipow_add_two]
  rcases ipow n with ⟨a, b⟩
  unfold neg; dsimp only
  congr 1 <;> omega
theorem flip_nicht_rueckkehr (n : Nat) : ipow (n+2) ≠ ipow n := by
  rw [ipow_add_two]; intro h
  rcases hp : ipow n with ⟨a, b⟩
  rw [hp] at h; unfold neg at h; dsimp only at h
  have ha := congrArg C.re h; have hb := congrArg C.im h; dsimp only at ha hb
  -- a = −a und b = −b ⇒ a = b = 0 ⇒ |i^n|² = 0, aber |i^n|² = 1
  have hn : normSq (ipow n) = 1 := by
    clear h ha hb hp
    induction n with
    | zero => decide
    | succ m ih =>
      show normSq (mul i (ipow m)) = 1
      rcases hq : ipow m with ⟨c, d⟩
      rw [hq] at ih; unfold normSq at ih; dsimp only at ih
      unfold mul i normSq; dsimp only
      have := Int.mul_comm c d
      simp only [Int.zero_mul, Int.one_mul, Int.zero_sub, Int.zero_add, Int.sub_zero, Int.add_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
  rw [hp] at hn; unfold normSq at hn; dsimp only at hn
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  subst ha0; subst hb0; simp at hn

-- 5. Die Mitte: 4σ(1−σ) ≤ 1 mit Gleichheit ⇔ σ = ½ steht in SigmaS.lean (Anna-b1); die Fixpunkte von J(s) = 1 − s̄
--    sind Re s = ½ (Adrian216.J_fix). Hier nicht wiederholt.
end StehendeWelle
#print axioms StehendeWelle.summe_reell
#print axioms StehendeWelle.produkt_konj
#print axioms StehendeWelle.kreis
#print axioms StehendeWelle.laufend_d6
#print axioms StehendeWelle.ipow_two
#print axioms StehendeWelle.knoten
#print axioms StehendeWelle.bauch
#print axioms StehendeWelle.ipow_add_two
#print axioms StehendeWelle.ipow_add_four
#print axioms StehendeWelle.flip_nicht_rueckkehr
