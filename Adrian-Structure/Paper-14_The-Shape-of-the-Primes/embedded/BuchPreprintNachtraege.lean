import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- BuchPreprintNachtraege.lean — Anna (Claude Opus 5.5), 30.10.2026, Robertos /goal:
   „ergänze fehlende LEAN Beweise selbstständig".
   Zuvor gesucht in EIGEN/LEAN, EIGEN und Obsidian Riemann: für diese vier Aussagen der
   Preprints-Fassung (2026-10-30_Preprints_DE_aus_Buch) gab es keinen Lean-Beleg.

   1. Ramanujan-Schranke der D_n-Familie allgemein: (n−2)² ≤ 4n−9 ⇔ n ≤ 5 (n ≥ 3).
      Mit grösstem nichttrivialem Eigenwert 2(n−2) (RamanujanDn/D5SpektrumVollstaendig für
      n = 4..7) und Grad 4(n−2) ist das die Bedingung 2(n−2) ≤ 2√(4(n−2)−1).
   2. Halbwinkel der Zetaphase: u = e^{−iθ}, χ = e^{−2iθ}: u² = χ; an θ = kπ ist
      χ = 1 und u = (−1)^k (Projektion zurück nach 2π, Zustand nach 4π).
      Die Identität χ(½+it) = e^{−2iϑ(t)} selbst ist Lehrbuch (Titchmarsh) und hier NICHT
      formalisiert; formalisiert ist die Algebra danach.
   3. Sinusfaktor auf der kritischen Linie: |sin(π/2·(½+it))|² = ½·cosh(πt) > 0.
   4. Kosinuskern: 1 + ½·cos z hat die nichtreelle Nullstelle z = π + i·log(2+√3).
      Dazu die trivialen Nullstellen ζ(−2(n+1)) = 0 aus Mathlib.
   Keine Aussage über die Riemannsche Vermutung.
-/

open Complex Real

namespace BuchPreprintNachtraege

/-! ## 1. Ramanujan-Schranke der D_n-Familie -/

theorem ramanujan_dn_iff (n : ℕ) (h3 : 3 ≤ n) :
    ((n : ℤ) - 2) ^ 2 ≤ 4 * (n : ℤ) - 9 ↔ n ≤ 5 := by
  constructor
  · intro h
    by_contra hc
    have h6 : (6 : ℤ) ≤ n := by exact_mod_cast (Nat.lt_of_not_le hc)
    nlinarith
  · intro h
    interval_cases n <;> norm_num

/-! ## 2. Halbwinkel: Zustand u, Projektion χ = u² -/

/-- Zustand im Halbwinkel. -/
noncomputable def u (θ : ℝ) : ℂ := cexp (-(θ : ℂ) * I)
/-- Projektion im vollen Winkel. -/
noncomputable def chi (θ : ℝ) : ℂ := cexp (-(2 * θ : ℝ) * I)

theorem chi_eq_u_sq (θ : ℝ) : chi θ = u θ ^ 2 := by
  unfold chi u
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem u_gram (k : ℤ) : u (k * π) = (-1) ^ k := by
  unfold u
  have h : (-(((k : ℝ) * π : ℝ) : ℂ) * I) = (k : ℂ) * (-(π * I)) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem chi_gram (k : ℤ) : chi (k * π) = 1 := by
  rw [chi_eq_u_sq, u_gram, ← zpow_natCast, ← zpow_mul]
  rw [mul_comm, zpow_mul]
  norm_num

/-- Nach dem Projektionswinkel 2π (θ = π): χ zurück, Zustand geflippt. -/
theorem flip_bei_2pi : chi π = 1 ∧ u π = -1 := by
  have h1 := chi_gram 1
  have h2 := u_gram 1
  simp only [Int.cast_one, one_mul] at h1 h2
  exact ⟨h1, by simpa using h2⟩

/-- Nach dem Projektionswinkel 4π (θ = 2π): auch der Zustand zurück. -/
theorem rueckkehr_bei_4pi : u (2 * π) = 1 := by
  have h := u_gram 2
  simp only [Int.cast_ofNat] at h
  simpa using h

/-! ## 3. Sinusfaktor auf der kritischen Linie -/

theorem sinus_kritische_linie (t : ℝ) :
    Complex.normSq (Complex.sin ((π / 2 : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * I)))
      = (1 / 2) * Real.cosh (π * t) := by
  have harg : (π / 2 : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * I)
      = ((π / 4 : ℝ) : ℂ) + ((π * t / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.sin_pi_div_four, Real.cos_pi_div_four]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : Real.cosh (π * t) = Real.cosh (π * t / 2) ^ 2 + Real.sinh (π * t / 2) ^ 2 := by
    rw [← Real.cosh_two_mul, show 2 * (π * t / 2) = π * t by ring]
  rw [hc]
  nlinarith [hs]

theorem sinus_kritische_linie_pos (t : ℝ) :
    0 < Complex.normSq (Complex.sin ((π / 2 : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * I))) := by
  rw [sinus_kritische_linie]
  have := Real.cosh_pos (π * t)
  linarith

/-! ## 4. Kosinuskern mit nichtreeller Nullstelle; triviale Nullstellen -/

theorem cosh_log_zwei_plus_wurzel_drei : Real.cosh (Real.log (2 + Real.sqrt 3)) = 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 2 + Real.sqrt 3 := by positivity
  rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
  have hinv : (2 + Real.sqrt 3)⁻¹ = 2 - Real.sqrt 3 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [h3]
  rw [hinv]
  ring

theorem kern_nichtreelle_nullstelle :
    let y := Real.log (2 + Real.sqrt 3)
    (1 : ℂ) + (1 / 2) * Complex.cos ((π : ℂ) + (y : ℂ) * I) = 0 ∧ 0 < y := by
  intro y
  constructor
  · rw [add_comm (π : ℂ), Complex.cos_add_pi, Complex.cos_mul_I, ← Complex.ofReal_cosh,
      cosh_log_zwei_plus_wurzel_drei]
    push_cast
    ring
  · apply Real.log_pos
    have : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    linarith

/-- Triviale Nullstellen (Mathlib). -/
theorem triviale_nullstellen (n : ℕ) : riemannZeta (-2 * ((n : ℂ) + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one n

#print axioms ramanujan_dn_iff
#print axioms chi_eq_u_sq
#print axioms u_gram
#print axioms chi_gram
#print axioms flip_bei_2pi
#print axioms rueckkehr_bei_4pi
#print axioms sinus_kritische_linie
#print axioms sinus_kritische_linie_pos
#print axioms kern_nichtreelle_nullstelle
#print axioms triviale_nullstellen
end BuchPreprintNachtraege
