import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Der normierte Rotor: Flip bei 2π, Rückkehr bei 4π

Der Teil, den der nackte Lean-Kern nicht kann, weil er die Wurzel braucht.
Anna und ihr Team haben alles ohne Division bereits axiomfrei bewiesen
(`Quaternion216.lean`, 16 Sätze).  Hier steht nur das, was ℝ und Mathlib
voraussetzt — und die Axiome werden am Ende ausgewiesen.

Keine Zahlenwerte: alles über beliebigen a, b, c formuliert.  Robertos
Konstanten sind ein Spezialfall und gehören nicht in diese Datei.
-/

open Quaternion

noncomputable section
namespace Adrian

/-- Ein reiner Quaternion `a·i + b·j + c·k`. -/
def pur (a b c : ℝ) : ℍ[ℝ] := ⟨0, a, b, c⟩

/-- `N` ist das Normquadrat eines reinen Quaternions. -/
def nq (a b c : ℝ) : ℝ := a^2 + b^2 + c^2

/-- **Das Quadrat eines reinen Quaternions ist reell und negativ.** -/
theorem pur_sq (a b c : ℝ) :
    pur a b c * pur a b c = -(nq a b c) • (1 : ℍ[ℝ]) := by
  ext <;> simp [pur, nq, Quaternion.ext_iff] <;> ring

/-- Der normierte Rotor. -/
def rot (a b c : ℝ) : ℍ[ℝ] := (Real.sqrt (nq a b c))⁻¹ • pur a b c

/-- **2π: der Rotor quadriert zu −1.** -/
theorem rot_sq (a b c : ℝ) (h : nq a b c ≠ 0) :
    rot a b c * rot a b c = -1 := by
  have hpos : 0 < nq a b c := by
    rcases lt_or_eq_of_le (by simp only [nq]; positivity : (0:ℝ) ≤ nq a b c) with h' | h'
    · exact h'
    · exact absurd h'.symm h
  have hs : Real.sqrt (nq a b c) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : Real.sqrt (nq a b c) * Real.sqrt (nq a b c) = nq a b c :=
    Real.mul_self_sqrt hpos.le
  have : (Real.sqrt (nq a b c))⁻¹ * (Real.sqrt (nq a b c))⁻¹ = (nq a b c)⁻¹ := by
    rw [← mul_inv, hsq]
  simp only [rot, smul_mul_smul_comm, pur_sq, this, smul_smul]
  rw [show (nq a b c)⁻¹ * -(nq a b c) = -1 by field_simp]
  simp

/-- **4π: die vierte Potenz ist +1.** Der Rotor kehrt erst nach zwei vollen
Umdrehungen zurück — das ist der Halbwinkel. -/
theorem rot_pow4 (a b c : ℝ) (h : nq a b c ≠ 0) :
    rot a b c ^ 4 = 1 := by
  have h2 : rot a b c ^ 2 = -1 := by rw [pow_two]; exact rot_sq a b c h
  calc rot a b c ^ 4 = (rot a b c ^ 2) ^ 2 := by
        rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
    _ = (-1 : ℍ[ℝ]) ^ 2 := by rw [h2]
    _ = 1 := neg_one_sq

/-- **Die sichtbare Drehung unterscheidet R und −R nicht.**  Spinor-Zweideutigkeit. -/
theorem visible_sign_invariant (r v : ℍ[ℝ]) :
    (-r) * v * star (-r) = r * v * star r := by
  simp [star_neg]

/-- Zusammengefasst: 2π gibt −1, 4π gibt +1, und sichtbar ist nur die 4π-Stufe. -/
theorem halbwinkel (a b c : ℝ) (h : nq a b c ≠ 0) :
    rot a b c * rot a b c = -1 ∧ rot a b c ^ 4 = 1 :=
  ⟨rot_sq a b c h, rot_pow4 a b c h⟩

end Adrian

#print axioms Adrian.pur_sq
#print axioms Adrian.rot_sq
#print axioms Adrian.rot_pow4
#print axioms Adrian.visible_sign_invariant
#print axioms Adrian.halbwinkel
