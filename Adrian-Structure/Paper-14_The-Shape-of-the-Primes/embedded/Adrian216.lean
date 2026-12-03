-- Adrian216.lean — Lean-4-Kern-Beweise zu Robertos Lean-Plan vom 13.10.2026.
-- Roberto: "Wir beginnen mit dem 216-Satz." Quelle der Saetze: Browser-Claude, Ansatz 50–51 (216-Satz, Quaternion-Schlupf ΔQ,
-- Gram-Determinanten, Involution J(s) = 1 - s̄). Nur `import Std`, kein Mathlib, kein native_decide, kein sorry.
-- Taktiken: decide, omega, simp only, induction, ac_rfl, rfl, rw. Lean 4.34.1, kompiliert mit `lean Adrian216.lean`
-- aus <lokaler Pfad>/lean-adrian-4d (lean-toolchain pinnt die Version). Autorin: Anna (Lean-Agent), 13.10.2026.
--
-- Satz 1 (216-Satz): S(n) = V+E+T des rektifizierten n-Orthoplex = 2n(n-1)(4n^2-12n+11)/3.
--   Ohne Division: S3 n = 3*S(n) = 2n(n-1)(4n^2+11-12n). Behauptung: fuer n >= 3 gilt S3 n = 3*6^(n-1) <=> n = 4.
--   Beweis: n=3 (132 != 108) und n=4 (648 = 3*216) per decide; n >= 5 per Induktion S3(m+5) < 3*6^(m+4),
--   Schritt: S3(n+1) <= 6*S3(n) aus (m+6) <= 2(m+4) und (4m^2+36m+83) <= 3(4m^2+28m+51), Nat.mul_le_mul, ac_rfl, omega.
-- Satz 2 (Quaternion-Schlupf): a+b+c = 1 => 1 - 2(a^2+b^2+c^2) = 2c - 3c^2 - (a-b)^2. Polynomidentitaet, hier ueber Int.
-- Satz 3 (Gram): det[[1,c],[c,1]] = 1 - c^2 und Sarrus det[[1,a,b],[a,1,c],[b,c,1]] = 1 - a^2 - b^2 - c^2 + 2abc ueber Int.
-- Satz 4 (Involution): J(x,y) = (1-x, y) [denn 1 - conj(x+iy) = (1-x) + iy]; skaliert X = 2x: J2(X,y) = (2-X, y).
--   Fixpunkte <=> X = 1, d.h. x = 1/2 (kritische Linie, y beliebig); J2 ∘ J2 = id.
import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 400
namespace Adrian216

-- ---------- Satz 1: der 216-Satz ----------
-- 3*S(n): Nat-Subtraktion ist hier harmlos, denn 4n^2+11 >= 12n fuer alle n (n=1: 15>=12, n=2: 27>=24).
def S3 (n : Nat) : Nat := 2*n*(n-1)*(4*n*n+11-12*n)
def V  (n : Nat) : Nat := 2*n*(n-1)              -- Ecken
def E  (n : Nat) : Nat := 4*n*(n-1)*(n-2)        -- Kanten
def T3 (n : Nat) : Nat := 4*n*(n-1)*(n-2)*(2*n-5) -- 3 * Dreiecke

-- Zahlenchecks per decide (Kernel rechnet).
theorem S3_werte : S3 3 = 132 ∧ S3 4 = 648 ∧ S3 5 = 2040 ∧ 648 = 3 * 6^3 ∧ 132 ≠ 3 * 6^2 := by decide
-- Tabelle n = 3..7: (V, E, T, S) — rektifizierter Orthoplex; n = 4 ist die 24-Zelle (24, 96, 96, 216).
theorem vet_tabelle : (List.range 5).map (fun i => (V (i+3), E (i+3), T3 (i+3) / 3, S3 (i+3) / 3))
    = [(12,24,8,44),(24,96,96,216),(40,240,400,680),(60,480,1120,1660),(84,840,2520,3444)] := by decide
-- 3V + 3E + 3T = S3 fuer n <= 300 (Kernel-Rechnung) ...
theorem vet_bis_300 : (List.range 301).all (fun n => 3*V n + 3*E n + T3 n == S3 n) = true := by decide
-- ... und fuer alle n >= 3 als Polynomidentitaet.
theorem quad3 (m : Nat) : 4*(m+3)*(m+3)+11-12*(m+3) = 4*(m*m)+12*m+11 := by
  have h : 4*(m+3)*(m+3) = 4*(m*m)+24*m+36 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    omega
  omega
theorem keyQ (m : Nat) : (m+1)*(2*m+1) = 2*(m*m)+3*m+1 := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_one, Nat.one_mul]
  omega
theorem vet_identitaet (m : Nat) : 3*V (m+3) + 3*E (m+3) + T3 (m+3) = S3 (m+3) := by
  unfold V E T3 S3
  have e1 : m+3-1 = m+2 := rfl
  have e2 : m+3-2 = m+1 := rfl
  have e3 : 2*(m+3)-5 = 2*m+1 := by omega
  rw [e1, e2, e3, quad3]
  have key : 3 + 6*(m+1) + 2*((m+1)*(2*m+1)) = 4*(m*m)+12*m+11 := by
    rw [keyQ]; omega
  calc 3*(2*(m+3)*(m+2)) + 3*(4*(m+3)*(m+2)*(m+1)) + 4*(m+3)*(m+2)*(m+1)*(2*m+1)
      = 2*(m+3)*(m+2)*3 + 2*(m+3)*(m+2)*(6*(m+1)) + 2*(m+3)*(m+2)*(2*((m+1)*(2*m+1))) := by
        show 3*(2*(m+3)*(m+2)) + 3*(2*2*(m+3)*(m+2)*(m+1)) + 2*2*(m+3)*(m+2)*(m+1)*(2*m+1)
           = 2*(m+3)*(m+2)*3 + 2*(m+3)*(m+2)*(2*3*(m+1)) + 2*(m+3)*(m+2)*(2*((m+1)*(2*m+1)))
        ac_rfl
    _ = 2*(m+3)*(m+2)*(3 + 6*(m+1) + 2*((m+1)*(2*m+1))) := by
        rw [Nat.mul_add (2*(m+3)*(m+2)) (3 + 6*(m+1)) (2*((m+1)*(2*m+1))),
            Nat.mul_add (2*(m+3)*(m+2)) 3 (6*(m+1))]
    _ = 2*(m+3)*(m+2)*(4*(m*m)+12*m+11) := by rw [key]
theorem vet_alle (n : Nat) (h : 3 ≤ n) : 3*V n + 3*E n + T3 n = S3 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n-3, by omega⟩
  exact vet_identitaet m

-- Teilbarkeit: S(n) = S3 n / 3 ist ganzzahlig fuer ALLE n (Restklassen n ≡ 0,1,2 mod 3).
theorem S3_mod3 (n : Nat) : S3 n % 3 = 0 := by
  unfold S3
  have h1 : 2*n*(n-1)*(4*n*n+11-12*n) = (2*n*(n-1)) * (4*(n*n)+11-12*n) := by
    rw [Nat.mul_assoc 4 n n]
  rw [h1, Nat.mul_mod, Nat.mul_mod (2*n) (n-1)]
  have hnn : n*n % 3 = (n%3)*(n%3) % 3 := Nat.mul_mod n n 3
  have hc : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hc with h | h | h
  · have e : 2*n % 3 = 0 := by omega
    rw [e]; simp
  · have e : (n-1) % 3 = 0 := by omega
    rw [e]; simp
  · rw [h] at hnn
    have e : (4*(n*n)+11-12*n) % 3 = 0 := by omega
    rw [e]; simp
theorem S3_mod3_bis_300 : (List.range 301).all (fun n => S3 n % 3 == 0) = true := by decide

-- Verschiebung n = m+5 bzw. m+6, damit die Nat-Subtraktionen verschwinden.
theorem quad5 (m : Nat) : 4*(m+5)*(m+5)+11-12*(m+5) = 4*(m*m)+28*m+51 := by
  have h : 4*(m+5)*(m+5) = 4*(m*m)+40*m+100 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    omega
  omega
theorem quad6 (m : Nat) : 4*(m+6)*(m+6)+11-12*(m+6) = 4*(m*m)+36*m+83 := by
  have h : 4*(m+6)*(m+6) = 4*(m*m)+48*m+144 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    omega
  omega
theorem S3_5 (m : Nat) : S3 (m+5) = 2*(m+5)*(m+4)*(4*(m*m)+28*m+51) := by
  unfold S3; rw [quad5]; rfl
theorem S3_6 (m : Nat) : S3 (m+6) = 2*(m+6)*(m+5)*(4*(m*m)+36*m+83) := by
  unfold S3; rw [quad6]; rfl

-- Schluessel: S3(n+1) <= 6*S3(n) fuer n >= 5. Statt 20n^3-96n^2+139n-69 >= 0 auszumultiplizieren:
-- gemeinsamer Faktor 2(m+5), dann (m+6) <= 2(m+4) und (4m^2+36m+83) <= 3(4m^2+28m+51), Produkt monoton.
theorem schritt (m : Nat) : S3 (m+6) ≤ 6 * S3 (m+5) := by
  rw [S3_6, S3_5]
  have h1 : m+6 ≤ 2*(m+4) := by omega
  have h2 : 4*(m*m)+36*m+83 ≤ 3*(4*(m*m)+28*m+51) := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 := Nat.mul_le_mul_left (2*(m+5)) h3
  have e1 : 2*(m+6)*(m+5)*(4*(m*m)+36*m+83) = 2*(m+5)*((m+6)*(4*(m*m)+36*m+83)) := by ac_rfl
  have e2 : 6*(2*(m+5)*(m+4)*(4*(m*m)+28*m+51)) = 2*(m+5)*(2*(m+4)*(3*(4*(m*m)+28*m+51))) := by
    show 2*3*(2*(m+5)*(m+4)*(4*(m*m)+28*m+51)) = _
    ac_rfl
  rw [e1, e2]; exact h4

-- Induktion: S3(m+5) < 3*6^(m+4). Basis 2040 < 3888; Schritt 3*6^(n) = 6*(3*6^(n-1)) > 6*S3(n) >= S3(n+1).
theorem S3_lt (m : Nat) : S3 (m+5) < 3 * 6^(m+4) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h1 : S3 (k+6) ≤ 6 * S3 (k+5) := schritt k
    have h2 : 3 * 6^(k+5) = 6 * (3 * 6^(k+4)) := by
      rw [Nat.pow_succ]; ac_rfl
    show S3 (k+6) < 3 * 6^(k+5)
    omega

-- DER 216-SATZ: fuer n >= 3 ist S(n) = 6^(n-1) genau dann, wenn n = 4 (S(4) = 216 = 6^3).
theorem satz216 (n : Nat) (hn : 3 ≤ n) : S3 n = 3 * 6^(n-1) ↔ n = 4 := by
  constructor
  · intro h
    have hc : n = 3 ∨ n = 4 ∨ 5 ≤ n := by omega
    rcases hc with h3 | h4 | h5
    · subst h3; exact absurd h (by decide)
    · exact h4
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n-5, by omega⟩
      have := S3_lt m
      have e : m+5-1 = m+4 := rfl
      rw [e] at h
      omega
  · intro h; subst h; decide
-- Gegenprobe per Kernel-Rechnung fuer n = 3..300.
theorem satz216_bis_300 : (List.range 298).all (fun i => (S3 (i+3) == 3 * 6^(i+2)) == (i+3 == 4)) = true := by decide

-- ---------- Satz 2: Quaternion-Schlupf ΔQ ----------
-- Mit 2 multipliziert (keine Halben): 1 - 2(ω1²+ω2²+ω3²) = 2ω3 - 3ω3² - (ω1-ω2)² unter ω1+ω2+ω3 = 1.
-- Polynomidentitaet in jedem kommutativen Ring; hier ueber Int bewiesen (a = 1-b-c einsetzen, ausmultiplizieren, omega).
theorem deltaQ (a b c : Int) (h : a + b + c = 1) :
    1 - 2*(a*a + b*b + c*c) = 2*c - 3*(c*c) - (a-b)*(a-b) := by
  have ha : a = 1 - b - c := by omega
  subst ha
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  have hcb : c*b = b*c := Int.mul_comm c b
  omega

-- ---------- Satz 3: Gram-Determinanten ----------
def det2 (c : Int) : Int := 1*1 - c*c
theorem gram2 (c : Int) : det2 c = 1 - c*c := by
  unfold det2; omega
-- Sarrus fuer [[1,a,b],[a,1,c],[b,c,1]]: Hauptdiagonalen 1*1*1 + a*c*b + b*a*c, Nebendiagonalen b*1*b + 1*c*c + a*a*1.
def det3 (a b c : Int) : Int :=
  1*1*1 + a*c*b + b*a*c - b*1*b - c*c*1 - 1*a*a
theorem gram3 (a b c : Int) : det3 a b c = 1 - a*a - b*b - c*c + 2*(a*b*c) := by
  unfold det3
  have h1 : a*c*b = a*b*c := by ac_rfl
  have h2 : b*a*c = a*b*c := by ac_rfl
  simp only [Int.mul_one, Int.one_mul]
  rw [h1, h2]
  omega

-- ---------- Satz 4: Involution J(s) = 1 - conj(s) ----------
-- Koordinaten: J(x,y) = (1-x, y). Skaliert X = 2x: J2(X,y) = (2-X, y). Fixpunkt <=> X = 1 <=> x = 1/2 (kritische Linie).
def J2 (p : Int × Int) : Int × Int := (2 - p.1, p.2)
theorem J_fix (X y : Int) : J2 (X, y) = (X, y) ↔ X = 1 := by
  unfold J2
  constructor
  · intro h
    have := congrArg Prod.fst h
    simp at this
    omega
  · intro h; subst h; rfl
theorem J_fix_lin (X : Int) : (2 - X = X) ↔ X = 1 := by
  constructor <;> intro h <;> omega
theorem J_invol (X y : Int) : J2 (J2 (X, y)) = (X, y) := by
  unfold J2
  have e : 2 - (2 - X) = X := by omega
  simp only [e]

end Adrian216

#print axioms Adrian216.satz216
#print axioms Adrian216.S3_lt
#print axioms Adrian216.schritt
#print axioms Adrian216.vet_alle
#print axioms Adrian216.S3_mod3
#print axioms Adrian216.S3_werte
#print axioms Adrian216.vet_tabelle
#print axioms Adrian216.vet_bis_300
#print axioms Adrian216.satz216_bis_300
#print axioms Adrian216.deltaQ
#print axioms Adrian216.gram2
#print axioms Adrian216.gram3
#print axioms Adrian216.J_fix
#print axioms Adrian216.J_fix_lin
#print axioms Adrian216.J_invol
