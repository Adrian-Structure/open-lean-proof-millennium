-- KarinQuaternionen.lean — 15.10.2026, Anna. Nur Lean-Kern (import Std, kein Mathlib), Int-Quadrupel wie Quaternion216.lean.
-- Vorbereitung auf KARINs „Reparatur": Normerhaltung, Kreuzterm, 4π. Allgemeine Saetze (alle Int), nicht nur Instanzen.
import Std
set_option maxHeartbeats 0
namespace Quat
structure Q where (w x y z : Int)
deriving DecidableEq, Repr
def mul (p q : Q) : Q :=
  ⟨ p.w*q.w - p.x*q.x - p.y*q.y - p.z*q.z,
    p.w*q.x + p.x*q.w + p.y*q.z - p.z*q.y,
    p.w*q.y - p.x*q.z + p.y*q.w + p.z*q.x,
    p.w*q.z + p.x*q.y - p.y*q.x + p.z*q.w ⟩
def add (p q : Q) : Q := ⟨p.w+q.w, p.x+q.x, p.y+q.y, p.z+q.z⟩
def normSq (q : Q) : Int := q.w*q.w + q.x*q.x + q.y*q.y + q.z*q.z
def real (r : Int) : Q := ⟨r, 0, 0, 0⟩
def pure (a b c : Int) : Q := ⟨0, a, b, c⟩
def conj (p : Q) : Q := ⟨p.w, -p.x, -p.y, -p.z⟩
def neg (p : Q) : Q := ⟨-p.w, -p.x, -p.y, -p.z⟩
def visible (r v : Q) : Q := mul (mul r v) (conj r)
def dot (a b c d e f : Int) : Int := a*d + b*e + c*f

-- 1. NORMERHALTUNG (Eulers Vier-Quadrate-Identitaet): |pq|² = |p|²·|q|², fuer ALLE Quadrupel.
theorem normSq_mul (p q : Q) : normSq (mul p q) = normSq p * normSq q := by
  rcases p with ⟨a,b,c,d⟩; rcases q with ⟨e,f,g,h⟩
  unfold mul normSq
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

-- 2. Die sichtbare Drehung v ↦ r v r̄ skaliert die Norm mit |r|⁴; fuer |r|² = 1 bleibt sie erhalten.
theorem normSq_conj (r : Q) : normSq (conj r) = normSq r := by
  rcases r with ⟨a,b,c,d⟩; unfold conj normSq; simp only [Int.neg_mul_neg]
theorem normSq_visible (r v : Q) : normSq (visible r v) = normSq r * normSq v * normSq r := by
  unfold visible; rw [normSq_mul, normSq_mul, normSq_conj]
theorem normerhaltung (r v : Q) (h : normSq r = 1) : normSq (visible r v) = normSq v := by
  rw [normSq_visible, h]; simp

-- 3. KREUZTERM: Produkt zweier reiner Quaternionen = −Skalarprodukt (Skalarteil) + Kreuzprodukt (Vektorteil).
theorem pure_mul (a b c d e f : Int) :
    mul (pure a b c) (pure d e f) = ⟨-(dot a b c d e f), b*f - c*e, c*d - a*f, a*e - b*d⟩ := by
  unfold mul pure dot; simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero, Int.zero_sub, Int.sub_zero]
  congr 1 <;> omega
-- uv + vu = −2⟨u,v⟩ (rein skalar): der Kreuzterm von (u+v)² = u² + v² + (uv+vu) ist eine reelle Zahl.
theorem kreuzterm_skalar (a b c d e f : Int) :
    add (mul (pure a b c) (pure d e f)) (mul (pure d e f) (pure a b c)) = real (-(2 * dot a b c d e f)) := by
  rw [pure_mul, pure_mul]; unfold add real dot
  simp only [Int.mul_comm]; congr 1 <;> omega
-- Orthogonal (⟨u,v⟩ = 0) ⇒ uv = −vu: der Kreuzterm verschwindet, die Richtungen antikommutieren (wie i, j, k).
theorem orthogonal_antikommutiert (a b c d e f : Int) (h : dot a b c d e f = 0) :
    mul (pure a b c) (pure d e f) = neg (mul (pure d e f) (pure a b c)) := by
  rw [pure_mul, pure_mul]; unfold neg dot at *; simp only [Int.mul_comm] at *; congr 1 <;> omega

-- 4. 4π: q² = −|q|² (Flip), q⁴ = +|q|⁴ (Rueckkehr) — fuer jede reine Quaternion.
theorem pure_square (a b c : Int) : mul (pure a b c) (pure a b c) = real (-(normSq (pure a b c))) := by
  unfold mul pure real normSq
  simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero, Int.zero_sub]
  have h1 : b*c = c*b := Int.mul_comm b c
  have h2 : a*c = c*a := Int.mul_comm a c
  have h3 : a*b = b*a := Int.mul_comm a b
  congr 1 <;> omega
theorem pure_pow4 (a b c : Int) :
    mul (mul (pure a b c) (pure a b c)) (mul (pure a b c) (pure a b c)) = real ((normSq (pure a b c)) * (normSq (pure a b c))) := by
  rw [pure_square]; unfold mul real
  simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero, Int.neg_mul_neg]

-- KARIN Satz 2 (gerichteter Kreuzterm): u = a·i, v = b·j ⇒ uv = ab·k, vu = −ab·k, [u,v] = 2ab·k.
theorem satz2_uv (a b : Int) : mul (pure a 0 0) (pure 0 b 0) = pure 0 0 (a*b) := by
  rw [pure_mul]; unfold pure dot; simp
theorem satz2_vu (a b : Int) : mul (pure 0 b 0) (pure a 0 0) = pure 0 0 (-(a*b)) := by
  rw [pure_mul]; unfold pure dot; simp [Int.mul_comm]
theorem satz2_kommutator (a b : Int) :
    add (mul (pure a 0 0) (pure 0 b 0)) (neg (mul (pure 0 b 0) (pure a 0 0))) = pure 0 0 (2*(a*b)) := by
  rw [satz2_uv, satz2_vu]; unfold add neg pure; simp; omega
-- Mit Robertos Zahlen (×10¹⁵): ω₁ω₂ als exakte ganze Zahl — der k-Anteil ist ω₁ω₂, NICHT ω₃ (KARIN: Gleichsetzung braucht ein weiteres Gesetz).
theorem satz2_adrian : mul (pure 560688568417683 0 0) (pure 0 429261360097788 0) = pure 0 0 (240681937470256266357308385204) := by decide
theorem satz2_adrian_k_ne_omega3 : (240681937470256266357308385204 : Int) ≠ 10050071484529 * 1000000000000000 := by decide

-- KARIN Satz 1/3 Bausteine: q·q̄ = |q|², reelle Zahlen kommutieren mit allem, r v r̄ bleibt rein fuer reines v.
theorem mul_conj_self (q : Q) : mul q (conj q) = real (normSq q) := by
  rcases q with ⟨a,b,c,d⟩; unfold mul conj real normSq
  simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_neg, Int.mul_comm]; congr 1 <;> omega
theorem real_mul_comm (t : Int) (q : Q) : mul (real t) q = mul q (real t) := by
  rcases q with ⟨a,b,c,d⟩; unfold mul real; simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero, Int.zero_add, Int.zero_sub, Int.mul_comm]
theorem visible_pure_bleibt_pure (r : Q) (a b c : Int) : (visible r (pure a b c)).w = 0 := by
  rcases r with ⟨p,x,y,z⟩; unfold visible mul conj pure
  simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero, Int.zero_add, Int.zero_sub, Int.mul_neg, Int.neg_mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.sub_eq_add_neg, Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

-- KARIN Satz 4, erster Teil: X(t,q) = [[t, q],[q̄, −t]] erfuellt X² = (t² + |q|²)·I  (die vier Eintraege einzeln, im Kern).
def X11 (t : Int) (q : Q) : Q := add (mul (real t) (real t)) (mul q (conj q))
def X12 (t : Int) (q : Q) : Q := add (mul (real t) q) (mul q (real (-t)))
def X21 (t : Int) (q : Q) : Q := add (mul (conj q) (real t)) (mul (real (-t)) (conj q))
def X22 (t : Int) (q : Q) : Q := add (mul (conj q) q) (mul (real (-t)) (real (-t)))
theorem satz4_X11 (t : Int) (q : Q) : X11 t q = real (t*t + normSq q) := by
  unfold X11; rw [mul_conj_self]; unfold mul add real; simp
theorem satz4_X12 (t : Int) (q : Q) : X12 t q = real 0 := by
  rcases q with ⟨a,b,c,d⟩; unfold X12 mul add real; simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero, Int.zero_add, Int.zero_sub, Int.mul_neg, Int.neg_mul, Int.mul_comm]; congr 1 <;> omega
theorem satz4_X21 (t : Int) (q : Q) : X21 t q = real 0 := by
  rcases q with ⟨a,b,c,d⟩; unfold X21 mul add real conj; simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero, Int.zero_add, Int.zero_sub, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_comm]; congr 1 <;> omega
theorem satz4_X22 (t : Int) (q : Q) : X22 t q = real (t*t + normSq q) := by
  rcases q with ⟨a,b,c,d⟩; unfold X22 mul add real conj normSq; simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero, Int.zero_add, Int.zero_sub, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_neg, Int.mul_comm]; congr 1 <;> omega
end Quat
#print axioms Quat.normSq_mul
#print axioms Quat.normerhaltung
#print axioms Quat.pure_mul
#print axioms Quat.kreuzterm_skalar
#print axioms Quat.orthogonal_antikommutiert
#print axioms Quat.pure_pow4
#print axioms Quat.satz2_kommutator
#print axioms Quat.satz2_adrian_k_ne_omega3
#print axioms Quat.mul_conj_self
#print axioms Quat.visible_pure_bleibt_pure
#print axioms Quat.satz4_X11
#print axioms Quat.satz4_X12
#print axioms Quat.satz4_X21
#print axioms Quat.satz4_X22
