/-
Schritt7Rueck.lean — Mathlib. Hephaistos, 31.10.2026. Rückrichtung: Schritt 7 (Paare im Streifen) zusammen mit
der Nullstellenfreiheit auf Re s = 1 ergibt Mathlibs `RiemannHypothesis`. Die Nullstellenfreiheit auf Re s = 1
(Hadamard–de la Vallée Poussin) ist in dieser Mathlib-Fassung nur für Re s > 1 vorhanden, deshalb als Hypothese.
Alles andere (Re s ≤ 0: nur triviale Nullstellen) wird hier aus der Funktionalgleichung bewiesen.
-/
import Mathlib
import Adrian.Schritt7Ziel

open Complex Real

namespace Schritt7

/-- Hilfssatz: für Re s ≥ 1, s ≠ 1, ζ(s) ≠ 0 folgt aus ζ(1−s) = 0, dass cos(πs/2) = 0. -/
theorem cos_zero_of_zeta_one_sub_zero {s : ℂ} (h1 : 1 ≤ s.re) (hs1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) (h0 : riemannZeta (1 - s) = 0) : cos ((π : ℂ) * s / 2) = 0 := by
  have hs : ∀ n : ℕ, s ≠ -n := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    linarith
  rw [riemannZeta_one_sub hs hs1] at h0
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have hp : (2 * (π : ℂ)) ^ (-s) ≠ 0 := by
    apply cpow_ne_zero_iff.mpr
    left
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  simp [h2, hp, hG, hz] at h0
  exact h0

/-- cos(πs/2) = 0 ⇒ s = 2k+1 für ein k ∈ ℤ. -/
theorem odd_of_cos_zero {s : ℂ} (h : cos ((π : ℂ) * s / 2) = 0) : ∃ k : ℤ, s = 2 * k + 1 := by
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  refine ⟨k, ?_⟩
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  -- hk : π * s / 2 = (2 * k + 1) * π / 2
  have h2 : (π : ℂ) * s = (π : ℂ) * (2 * k + 1) := by
    linear_combination 2 * hk
  exact mul_left_cancel₀ hπ h2

/-- Für Re ρ ≤ 0 ist jede Nullstelle trivial oder ρ = 0 (ζ(0) = −½ schließt das aus), sofern ζ auf Re s = 1 nicht verschwindet. -/
theorem trivial_of_re_nonpos (hline : ∀ s : ℂ, s.re = 1 → riemannZeta s ≠ 0)
    {ρ : ℂ} (h0 : riemannZeta ρ = 0) (hre : ρ.re ≤ 0) : ∃ n : ℕ, ρ = -2 * (n + 1) := by
  have hρ0 : ρ ≠ 0 := by
    intro h; rw [h, riemannZeta_zero] at h0; norm_num at h0
  set s := 1 - ρ with hsdef
  have h1 : 1 ≤ s.re := by simp [hsdef]; linarith
  have hs1 : s ≠ 1 := by
    intro h; apply hρ0; have := congrArg (fun z => 1 - z) h; simpa [hsdef] using this
  have hz : riemannZeta s ≠ 0 := by
    rcases lt_or_eq_of_le h1 with hlt | heq
    · exact riemannZeta_ne_zero_of_one_lt_re hlt
    · exact hline s heq.symm
  have hcos : cos ((π : ℂ) * s / 2) = 0 := by
    apply cos_zero_of_zeta_one_sub_zero h1 hs1 hz
    simpa [hsdef] using h0
  obtain ⟨k, hk⟩ := odd_of_cos_zero hcos
  -- s = 2k+1 mit Re s ≥ 1 ⇒ k ≥ 0; k = 0 ⇒ s = 1 ausgeschlossen ⇒ k ≥ 1
  have hkre : (1 : ℝ) ≤ 2 * k + 1 := by
    have := h1; rw [hk] at this; simpa using this
  have hk0 : (0 : ℤ) ≤ k := by
    have : (0 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk1 : k ≠ 0 := by
    intro h; apply hs1; rw [hk, h]; simp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := by
    refine ⟨(k - 1).toNat, ?_⟩
    have : 1 ≤ k := by omega
    omega
  refine ⟨m, ?_⟩
  have : ρ = 1 - s := by simp [hsdef]
  rw [this, hk, hm]
  push_cast
  ring

/-- **Rückrichtung:** Schritt 7 und Nullstellenfreiheit auf Re s = 1 ergeben Mathlibs RiemannHypothesis. -/
theorem schritt7_imp_rh (h7 : Schritt7) (hline : ∀ s : ℂ, s.re = 1 → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro ρ h0 htriv hne1
  rcases lt_or_ge 0 ρ.re with hpos | hnonpos
  swap
  · exfalso
    exact htriv (trivial_of_re_nonpos hline h0 hnonpos)
  · rcases lt_or_ge ρ.re 1 with hlt1 | hge1
    · exact (paar_iff_linie ρ).mp (h7 ρ h0 hpos hlt1)
    · exfalso
      rcases lt_or_eq_of_le hge1 with hgt | heq
      · exact riemannZeta_ne_zero_of_one_lt_re hgt h0
      · exact hline ρ heq.symm h0

/-- Zusammen: unter Nullstellenfreiheit auf Re s = 1 ist Schritt 7 ÄQUIVALENT zur Riemannschen Vermutung. -/
theorem schritt7_iff_rh (hline : ∀ s : ℂ, s.re = 1 → riemannZeta s ≠ 0) :
    Schritt7 ↔ RiemannHypothesis :=
  ⟨fun h7 => schritt7_imp_rh h7 hline, rh_imp_schritt7⟩

end Schritt7

#print axioms Schritt7.cos_zero_of_zeta_one_sub_zero
#print axioms Schritt7.odd_of_cos_zero
#print axioms Schritt7.trivial_of_re_nonpos
#print axioms Schritt7.schritt7_imp_rh
#print axioms Schritt7.schritt7_iff_rh

namespace Schritt7
/-- Nachtrag 31.10. (Fund des Theorem-11-Agenten): die Nullstellenfreiheit auf Re s = 1 steht in dieser Mathlib-Fassung
(`riemannZeta_ne_zero_of_one_le_re`). Damit fällt die Hypothese, und Schritt 7 ist unbedingt äquivalent zu RH. -/
theorem hline_mathlib : ∀ s : ℂ, s.re = 1 → riemannZeta s ≠ 0 := fun s hs =>
  riemannZeta_ne_zero_of_one_le_re (le_of_eq hs.symm)

/-- **Schritt 7 ⇔ Riemannsche Vermutung**, ohne Zusatzhypothese. -/
theorem schritt7_iff_rh' : Schritt7 ↔ RiemannHypothesis := schritt7_iff_rh hline_mathlib
end Schritt7

#print axioms Schritt7.hline_mathlib
#print axioms Schritt7.schritt7_iff_rh'
