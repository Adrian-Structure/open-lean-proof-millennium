-- GestaltNachtraege.lean — 16.10.2026, Anna-Zeta. Lean-Kern (import Std, kein Mathlib).
-- Robertos /goal: „alle Behauptungen im neuen Paper sind in Lean geprüft und entsprechend ausgewiesen."
-- Hier die Behauptungen, die bisher ohne Kernsatz im Text standen.
import Std
set_option maxRecDepth 1000000
namespace Gestalt

-- ---------- 1. Satz 1 (Quadratfenster), allgemein ----------
-- Prim: p ≥ 2 und kein Teiler d mit 2 ≤ d < p.
def Prim (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p

-- (i) Jedes Vielfache k·p mit 1 < k < p hat den Teiler k, also einen Teiler zwischen 2 und p−1:
--     sein kleinster Primfaktor ist kleiner als p.
theorem vielfaches_hat_kleinen_teiler (p k : Nat) (hk : 2 ≤ k) (hkp : k < p) :
    ∃ d, 2 ≤ d ∧ d < p ∧ d ∣ k * p :=
  ⟨k, hk, hkp, Nat.dvd_mul_right k p⟩

-- Hilfssatz: ist p prim und 2 ≤ d < p, so sind d und p teilerfremd (gcd ∈ {1, p}, und gcd ≤ d < p).
theorem coprime_of_lt (p d : Nat) (hp : Prim p) (hd : 2 ≤ d) (hdp : d < p) : Nat.Coprime d p := by
  obtain ⟨hp2, hpn⟩ := hp
  have hg1 : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
  have hg2 : Nat.gcd d p ≤ d := Nat.gcd_le_left p (by omega)
  have hg3 : Nat.gcd d p ∣ d := Nat.gcd_dvd_left d p
  -- gcd ≠ 0, denn d > 0
  have hg0 : Nat.gcd d p ≠ 0 := by
    intro h; rw [Nat.gcd_eq_zero_iff] at h; omega
  -- gcd ist kein Teiler von p zwischen 2 und p−1, also gcd < 2, also gcd = 1
  unfold Nat.Coprime
  by_cases h : Nat.gcd d p = 1
  · exact h
  · exfalso
    have h2 : 2 ≤ Nat.gcd d p := by omega
    exact hpn _ h2 (by omega) hg1

-- (ii) p² hat KEINEN Teiler d mit 2 ≤ d < p: ein solches d wäre teilerfremd zu p, teilte p·p, also p — Widerspruch.
theorem quadrat_ohne_kleinen_teiler (p : Nat) (hp : Prim p) :
    ∀ d, 2 ≤ d → d < p → ¬ d ∣ p * p := by
  intro d hd hdp hdiv
  have hc := coprime_of_lt p d hp hd hdp
  have h1 : d ∣ p := Nat.Coprime.dvd_of_dvd_mul_left hc hdiv
  exact hp.2 d hd hdp h1

-- SATZ 1: Unter allen Zahlen m mit p < m < p², die p als Teiler haben, hat jede einen Teiler zwischen 2 und p−1
--         (kleinster Primfaktor < p); p² selbst hat keinen. p² ist die erste zusammengesetzte Zahl, die p allein gehört.
theorem quadratfenster (p m : Nat) (hp : Prim p) (hpm : p < m) (hmp : m < p * p) (hdiv : p ∣ m) :
    ∃ d, 2 ≤ d ∧ d < p ∧ d ∣ m := by
  obtain ⟨k, hk⟩ := hdiv
  have hp0 : 0 < p := by have := hp.1; omega
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · have : p * k ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
      omega
    · exact h
  have hkp : k < p := by
    rcases Nat.lt_or_ge k p with h | h
    · exact h
    · have : p * p ≤ p * k := Nat.mul_le_mul_left p h
      omega
  exact ⟨k, hk2, hkp, by rw [hk]; exact Nat.dvd_mul_left k p⟩

-- Die Primzahlen 5 und 7 aus dem Text, vom Kern geprüft: 25 bzw. 49 ist das Fenster.
def primB (n : Nat) : Bool := 2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)
theorem fenster_5_7 : primB 5 = true ∧ primB 7 = true ∧
    ((List.range 25).filter (fun m => 5 < m && m % 5 == 0 && ((List.range m).all (fun d => d < 2 || d ≥ 5 || m % d != 0)))) = [] ∧
    ((List.range 25).all (fun d => d < 2 || d ≥ 5 || 25 % d != 0)) = true ∧
    ((List.range 49).all (fun d => d < 2 || d ≥ 7 || 49 % d != 0)) = true := by decide +kernel

-- ---------- 2. Primzahlen in (500, 1000]: 73 fehlende Ecken (§ 4) ----------
theorem primzahlen_500_1000 : ((List.range 1001).filter (fun n => 500 < n && primB n)).length = 73 ∧
    ((List.range 1001).filter primB).length = 168 ∧ ((List.range 501).filter primB).length = 95 := by decide +kernel

-- ---------- 3. Dimension des Komplexes bei B = 1000 (§ 3): 210 ≤ 1000 < 2310 ----------
theorem dimension_drei : 2*3*5*7 = 210 ∧ 210 ≤ 1000 ∧ 2*3*5*7*11 = 2310 ∧ 1000 < 2310 := by decide

-- ---------- 4. Verzogener 24-Zell: zwölf Ecken bewegen sich (§ 6) ----------
abbrev V4 := Int × Int × Int × Int
def z24 : List V4 := [(1,1,0,0),(1,-1,0,0),(-1,1,0,0),(-1,-1,0,0),(1,0,1,0),(1,0,-1,0),(-1,0,1,0),(-1,0,-1,0),(1,0,0,1),(1,0,0,-1),(-1,0,0,1),(-1,0,0,-1),(0,1,1,0),(0,1,-1,0),(0,-1,1,0),(0,-1,-1,0),(0,1,0,1),(0,1,0,-1),(0,-1,0,1),(0,-1,0,-1),(0,0,1,1),(0,0,1,-1),(0,0,-1,1),(0,0,-1,-1)]
-- e₂ ↦ (sin α, cos α, 0, 0): bewegt wird genau, wer eine 2. Koordinate ≠ 0 hat.
theorem bewegte_ecken_12 : (z24.filter (fun v => v.2.1 != 0)).length = 12 := by decide

-- ---------- 5. E₇-Schnitt (§ 5): die 40 Ecken von D₅ sind die E₇-Wurzeln in einem 5-dim. Koordinatenunterraum ----------
-- E₈-Wurzeln (×2, damit ganz): ±2e_i ± 2e_j (112) und (±1)^8 mit gerader Anzahl Minus (128). E₇ = Wurzeln ⟂ r = 2e₇ + 2e₈.
abbrev V8 := List Int
def e8_a : List V8 := (List.range 8).flatMap (fun i => (List.range 8).flatMap (fun j =>
  if i < j then [1,-1].flatMap (fun si => [1,-1].map (fun sj =>
    (List.range 8).map (fun k => if k == i then 2*si else if k == j then 2*sj else 0))) else []))
def signs8 : List V8 := (List.range 256).map (fun b => (List.range 8).map (fun k => if (b / 2^k) % 2 == 0 then 1 else -1))
def e8_b : List V8 := signs8.filter (fun v => (v.filter (· == -1)).length % 2 == 0)
def e8 : List V8 := e8_a ++ e8_b
def dot8 (v w : V8) : Int := (List.zipWith (·*·) v w).foldl (·+·) 0
def r : V8 := [0,0,0,0,0,0,2,2]
def e7 : List V8 := e8.filter (fun v => dot8 v r == 0)
-- Schnitt mit dem Koordinatenunterraum der ersten fünf Achsen
def e7_schnitt5 : List V8 := e7.filter (fun v => v.getD 5 0 == 0 && v.getD 6 0 == 0 && v.getD 7 0 == 0)
def d5_in8 : List V8 := (List.range 5).flatMap (fun i => (List.range 5).flatMap (fun j =>
  if i < j then [1,-1].flatMap (fun si => [1,-1].map (fun sj =>
    (List.range 8).map (fun k => if k == i then 2*si else if k == j then 2*sj else 0))) else []))
theorem e8_240 : e8.length = 240 := by decide +kernel
theorem e7_126 : e7.length = 126 := by decide +kernel
theorem e7_schnitt_40 : e7_schnitt5.length = 40 ∧ e7_schnitt5.all (fun v => d5_in8.contains v) = true ∧
    d5_in8.all (fun v => e7_schnitt5.contains v) = true ∧ d5_in8.length = 40 := by decide +kernel

end Gestalt
#print axioms Gestalt.quadratfenster
#print axioms Gestalt.quadrat_ohne_kleinen_teiler
#print axioms Gestalt.coprime_of_lt
#print axioms Gestalt.fenster_5_7
#print axioms Gestalt.primzahlen_500_1000
#print axioms Gestalt.bewegte_ecken_12
#print axioms Gestalt.e7_126
#print axioms Gestalt.e7_schnitt_40
