/-
StehendeWelle.lean — Pruefung von Robertos Skript „adrian_riemann_standing_wave.py" in Lean 4 + Mathlib.
Stand 02.11.2026. Kein sorry, kein admit, keine eigenen Axiome, kein native_decide.

Idee des Skripts: ζ als stehende Welle zweier Kanaele (Euler-Produkt = „Multiplikation",
Dirichlet-Summe = „Addition"); nur bei σ = ½ seien beide orthogonal (Phasendifferenz π/2) und gleich
stark und koennten sich „genau ausloeschen" → alle Nullstellen auf σ = ½.

Abschnitte:
  1  Normierung ω₁+ω₂+ω₃ = 1 (exakt in ℚ) und der Skriptfehler ω₂ := ω₁
  2  Ausloeschung zweier komplexer Zahlen: noetig ist Gegenphase π, nicht π/2
  3  Die zwei Kanaele sind fuer Re s > 1 dieselbe Funktion; im Streifen existieren sie als Reihe nicht
  4  Spiegelung ζ(conj s) = conj ζ(s), paar_iff_linie, Nullstellen-Vierer
  5  Die Kernbehauptung „Ausloeschung nur bei σ = ½" ist aequivalent zu Mathlibs RiemannHypothesis
  6  |ζ(½+it)| ist nicht konstant (insbesondere nicht ≡ 1)
-/
import Mathlib

open Complex Filter Topology
open scoped ComplexConjugate

namespace StehendeWelle

/-! ## 1  Normierung -/

/-- ω₁, ω₂, ω₃ als exakte rationale Zahlen (Dezimalliterale in ℚ sind exakt). -/
def ω₁ : ℚ := 0.560688544293288
def ω₂ : ℚ := 0.429261384222183
def ω₃ : ℚ := 0.010050071484529

/-- BESTAETIGT: die Normierung gilt exakt. -/
theorem normierung_exakt : ω₁ + ω₂ + ω₃ = 1 := by
  unfold ω₁ ω₂ ω₃; norm_num

/-! ## 2  Ausloeschungsmechanik zweier Kanaele a, b : ℂ -/

/-- a + b = 0 genau dann, wenn b = −a. -/
theorem ausloeschung_iff (a b : ℂ) : a + b = 0 ↔ b = -a := by
  constructor
  · intro h; linear_combination h
  · intro h; rw [h]; ring

/-- BESTAETIGT: gleiche Amplitude ist notwendig. -/
theorem ausloeschung_gleiche_amplitude {a b : ℂ} (h : a + b = 0) : ‖a‖ = ‖b‖ := by
  rw [(ausloeschung_iff a b).1 h, norm_neg]

/-- BESTAETIGT: die noetige Phasendifferenz ist π (Gegenphase), nicht π/2:
    b/a = −1 und arg(b/a) = π. -/
theorem ausloeschung_gegenphase {a b : ℂ} (ha : a ≠ 0) (h : a + b = 0) :
    b / a = -1 ∧ Complex.arg (b / a) = Real.pi := by
  have hb : b = -a := (ausloeschung_iff a b).1 h
  have h1 : b / a = -1 := by rw [hb, neg_div, div_self ha]
  exact ⟨h1, by rw [h1, Complex.arg_neg_one]⟩

/-- WIDERLEGT wird „orthogonal und gleich stark loeschen sich aus":
    orthogonale Kanaele (Re(a·conj b) = 0) loeschen sich nur aus, wenn beide null sind. -/
theorem orthogonal_ausloeschung_nur_trivial {a b : ℂ}
    (horth : (a * conj b).re = 0) (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = -a := (ausloeschung_iff a b).1 h
  subst hb
  have h2 : (a * conj a).re = 0 := by
    have : a * conj (-a) = -(a * conj a) := by rw [map_neg]; ring
    rw [this, neg_re] at horth; linarith
  rw [mul_conj'] at h2
  have h3 : ‖a‖ ^ 2 = 0 := by exact_mod_cast h2
  have ha : a = 0 := by
    have : ‖a‖ = 0 := by exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    exact norm_eq_zero.1 this
  exact ⟨ha, by rw [ha, neg_zero]⟩

/-- Zusatz (Pythagoras): orthogonale Kanaele addieren sich in der Leistung,
    ‖a+b‖² = ‖a‖² + ‖b‖² — bei gleicher Staerke r ist ‖a+b‖ = √2·r, nie 0 fuer r ≠ 0. -/
theorem orthogonal_pythagoras {a b : ℂ} (horth : (a * conj b).re = 0) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have e1 : ‖a + b‖ ^ 2 = Complex.normSq (a + b) := by rw [Complex.normSq_eq_norm_sq]
  have e2 : ‖a‖ ^ 2 = Complex.normSq a := by rw [Complex.normSq_eq_norm_sq]
  have e3 : ‖b‖ ^ 2 = Complex.normSq b := by rw [Complex.normSq_eq_norm_sq]
  rw [e1, e2, e3, Complex.normSq_add, horth]; ring

/-! ## 3  Die zwei Kanaele sind dieselbe Funktion -/

/-- „Kanal 1" (Multiplikation): das Euler-Produkt. -/
noncomputable def kanalProdukt (s : ℂ) : ℂ := ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹

/-- „Kanal 2" (Addition): die Dirichlet-Reihe. ACHTUNG: `∑'` ist in Mathlib 0, wenn die Reihe
    nicht konvergiert — ausserhalb von Re s > 1 ist das ein Konventionswert, keine Welle. -/
noncomputable def kanalSumme (s : ℂ) : ℂ := ∑' n : ℕ, 1 / (n : ℂ) ^ s

/-- BESTAETIGT (Mathlib): fuer Re s > 1 ist Kanal 1 = ζ(s). -/
theorem kanalProdukt_eq_zeta {s : ℂ} (hs : 1 < s.re) : kanalProdukt s = riemannZeta s :=
  riemannZeta_eulerProduct_tprod hs

/-- BESTAETIGT (Mathlib): fuer Re s > 1 ist Kanal 2 = ζ(s). -/
theorem kanalSumme_eq_zeta {s : ℂ} (hs : 1 < s.re) : kanalSumme s = riemannZeta s :=
  (zeta_eq_tsum_one_div_nat_cpow hs).symm

/-- Die beiden Kanaele sind fuer Re s > 1 identisch — es gibt keine zwei verschiedenen Wellen. -/
theorem kanaele_gleich {s : ℂ} (hs : 1 < s.re) : kanalProdukt s = kanalSumme s := by
  rw [kanalProdukt_eq_zeta hs, kanalSumme_eq_zeta hs]

/-- Kanal 1 + Kanal 2 = 2·ζ. -/
theorem kanalsumme_eq_zwei_zeta {s : ℂ} (hs : 1 < s.re) :
    kanalProdukt s + kanalSumme s = 2 * riemannZeta s := by
  rw [kanalProdukt_eq_zeta hs, kanalSumme_eq_zeta hs]; ring

/-- Die Summe der Kanaele hat genau die Nullstellen von ζ — sie trennt nichts. -/
theorem kanalsumme_null_iff {s : ℂ} (hs : 1 < s.re) :
    kanalProdukt s + kanalSumme s = 0 ↔ riemannZeta s = 0 := by
  rw [kanalsumme_eq_zwei_zeta hs]; constructor
  · intro h; simpa using h
  · intro h; rw [h, mul_zero]

/-- Und dort loescht sich ueberhaupt nichts aus: fuer Re s > 1 ist Kanal 1 + Kanal 2 ≠ 0. -/
theorem kanalsumme_ne_null {s : ℂ} (hs : 1 < s.re) : kanalProdukt s + kanalSumme s ≠ 0 := by
  rw [Ne, kanalsumme_null_iff hs]
  exact riemannZeta_ne_zero_of_one_lt_re hs

/-- Im kritischen Streifen (Re s ≤ 1) konvergiert die Dirichlet-Reihe nicht: Kanal 2 existiert dort
    als Reihe nicht (Mathlib: `LSeriesSummable_one_iff`). Die Nullstellen von ζ im Streifen sind
    Nullstellen der analytischen Fortsetzung, nicht einer Summe zweier Reihen. -/
theorem kanal2_divergiert_im_streifen {s : ℂ} (hs : s.re ≤ 1) : ¬ LSeriesSummable 1 s := by
  rw [LSeriesSummable_one_iff]; linarith

/-! ## 4  Spiegelung -/

/-- BESTAETIGT (Mathlib, `riemannZeta_conj`): ζ(conj s) = conj ζ(s). -/
theorem zeta_spiegel (s : ℂ) : riemannZeta (conj s) = conj (riemannZeta s) :=
  riemannZeta_conj s

/-- Neu bewiesen: conj ρ = 1 − ρ genau dann, wenn Re ρ = ½. -/
theorem paar_iff_linie (ρ : ℂ) : conj ρ = 1 - ρ ↔ ρ.re = 1 / 2 := by
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this; linarith
  · intro h
    apply Complex.ext <;> norm_num [h]

/-- Nullstellen kommen gespiegelt an der reellen Achse. -/
theorem nullstelle_conj {ρ : ℂ} (h : riemannZeta ρ = 0) : riemannZeta (conj ρ) = 0 := by
  rw [zeta_spiegel, h, map_zero]

/-- Nullstellen im Streifen kommen gespiegelt an σ = ½ (Funktionalgleichung, Mathlib
    `riemannZeta_one_sub`). -/
theorem nullstelle_eins_minus {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (h : riemannZeta ρ = 0) :
    riemannZeta (1 - ρ) = 0 := by
  have hn : ∀ n : ℕ, ρ ≠ -n := by
    intro n hρ; rw [hρ] at h0; simp at h0; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1' : ρ ≠ 1 := by intro hρ; rw [hρ] at h1; simp at h1
  rw [riemannZeta_one_sub hn h1', h, mul_zero]

/-- Die beiden Spiegelbilder 1 − ρ und conj ρ fallen genau auf σ = ½ zusammen. Das ist eine
    Symmetrieaussage ueber Paare, KEIN Ausschluss von Nullstellen abseits der Linie. -/
theorem spiegelbilder_fallen_zusammen_iff (ρ : ℂ) : 1 - ρ = conj ρ ↔ ρ.re = 1 / 2 := by
  rw [eq_comm]; exact paar_iff_linie ρ

/-! ## 5  Die Kernbehauptung IST die Riemannsche Vermutung -/

/-- Kernbehauptung des Skripts, ehrlich als Aussage (nicht als Satz):
    „Im Streifen 0 < σ < 1 ist Ausloeschung (ζ(s) = 0) nur bei σ = ½ moeglich." -/
def Kernbehauptung : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

/-- Hilfssatz: ausserhalb des Streifens, mit Re s ≤ 0, hat ζ nur die trivialen Nullstellen. -/
theorem nullstelle_links_trivial {s : ℂ} (hre : s.re ≤ 0) (h : riemannZeta s = 0) :
    ∃ n : ℕ, s = -2 * (n + 1) := by
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, riemannZeta_zero] at h; norm_num at h
  set w : ℂ := 1 - s with hw
  have hwre : 1 ≤ w.re := by simp [hw]; linarith
  have hwn : ∀ n : ℕ, w ≠ -n := by
    intro n hwn; have := congrArg Complex.re hwn; simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hw1 : w ≠ 1 := by intro h1; apply hs0; linear_combination -h1 + hw
  have hfe := riemannZeta_one_sub hwn hw1
  have hsw : 1 - w = s := by rw [hw]; ring
  rw [hsw, h] at hfe
  have hz : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hwre
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hP : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and]; intro h2
    exact absurd h2 (by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0))
  have hcos : Complex.cos (Real.pi * w / 2) = 0 := by
    by_contra hc
    exact absurd hfe.symm (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hP) hG)
      hc) hz)
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hwk : w = 2 * k + 1 := by
    have : (Real.pi : ℂ) * (w - (2 * k + 1)) = 0 := by linear_combination 2 * hk
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hpi
    · linear_combination h'
  have hsk : s = -2 * (k : ℂ) := by linear_combination hw - hwk
  have hkre : s.re = -2 * (k : ℝ) := by rw [hsk]; simp
  have hkpos : 1 ≤ k := by
    have hk0 : (0 : ℝ) ≤ k := by linarith
    have hk0' : 0 ≤ k := by exact_mod_cast hk0
    rcases hk0'.lt_or_eq with hlt | heq
    · omega
    · exfalso; apply hs0; rw [hsk, ← heq]; simp
  refine ⟨(k - 1).toNat, ?_⟩
  have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have hc : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
    have := congrArg (fun z : ℤ => (z : ℂ)) this
    simpa using this
  rw [hsk, hc]; ring

/-- Die Kernbehauptung ist aequivalent zu Mathlibs `RiemannHypothesis` (beide Richtungen).
    Damit ist sie RH selbst — eine Umformulierung, kein Beweis. -/
theorem kernbehauptung_iff_RH : Kernbehauptung ↔ RiemannHypothesis := by
  constructor
  · intro hK s hz htriv hs1
    rcases lt_or_ge 0 s.re with h0 | h0
    · rcases lt_or_ge s.re 1 with h1 | h1
      · exact hK s h0 h1 hz
      · exact absurd hz (riemannZeta_ne_zero_of_one_le_re h1)
    · exact absurd (nullstelle_links_trivial h0 hz) htriv
  · intro hRH s h0 h1 hz
    refine hRH s hz ?_ ?_
    · rintro ⟨n, rfl⟩
      simp at h0
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rintro rfl; simp at h1

/-! ## 6  |ζ(½+it)| ist nicht konstant -/

/-- Auf der kritischen Linie gilt ζ(s)·ζ(1−s) = |ζ(s)|². -/
theorem linie_produkt {s : ℂ} (hs : s.re = 1 / 2) :
    riemannZeta s * riemannZeta (1 - s) = (‖riemannZeta s‖ : ℂ) ^ 2 := by
  rw [← (paar_iff_linie s).2 hs, zeta_spiegel, mul_conj']

/-- Folgen-Hilfssatz: die Punkte ½ + i/(n+1) liegen auf der Linie und haeufen sich bei ½. -/
theorem linie_haeuft_sich (P : ℂ → Prop) (hP : ∀ s : ℂ, s.re = 1 / 2 → P s) :
    ∃ᶠ z in 𝓝[≠] (1 / 2 : ℂ), P z := by
  let u : ℕ → ℂ := fun n => 1 / 2 + I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hlim : Tendsto u atTop (𝓝 (1 / 2 : ℂ)) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hc : Continuous (fun x : ℝ => (1 / 2 : ℂ) + I * (x : ℂ)) :=
      continuous_const.add (continuous_const.mul continuous_ofReal)
    have := (hc.tendsto 0).comp h0
    simpa [u, Function.comp_def] using this
  have hne : ∀ n, u n ≠ 1 / 2 := by
    intro n h
    have := congrArg Complex.im h
    simp [u] at this
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rcases this with h' | h' <;> first | linarith | (norm_cast at h')
  have hlim' : Tendsto u atTop (𝓝[≠] (1 / 2 : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hne⟩
  refine hlim'.frequently (Eventually.frequently (Eventually.of_forall fun n => hP _ ?_))
  simp [u]

/-- BESTAETIGT (widerlegt die Konstanz): |ζ(½+it)| ist auf der kritischen Linie nicht konstant —
    fuer KEIN c ≥ 0 gilt |ζ(s)| = c fuer alle s mit Re s = ½. Insbesondere nicht c = 1.
    Beweis: sonst waere ζ(z)·ζ(1−z) = c² auf {0,1}ᶜ (Identitaetssatz); bei z = −2 ist die linke
    Seite 0, also c = 0, also ζ ≡ 0 auf der Linie und (Identitaetssatz) ζ(2) = 0 — Widerspruch. -/
theorem betrag_auf_linie_nicht_konstant (c : ℝ) :
    ¬ ∀ s : ℂ, s.re = 1 / 2 → ‖riemannZeta s‖ = c := by
  intro hc
  set U : Set ℂ := ({0, 1} : Set ℂ)ᶜ with hU
  have hUo : IsOpen U := (Set.toFinite _).isClosed.isOpen_compl
  have hUc : IsPreconnected U :=
    ((Set.toFinite ({0, 1} : Set ℂ)).countable.isPathConnected_compl_of_one_lt_rank
      (by simp)).isConnected.isPreconnected
  have hmem : ∀ z : ℂ, z ∈ U ↔ z ≠ 0 ∧ z ≠ 1 := by intro z; simp [hU, not_or]
  have han : AnalyticOnNhd ℂ (fun z => riemannZeta z * riemannZeta (1 - z)) U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    obtain ⟨hz0, hz1⟩ := (hmem z).1 hz
    have h1z : 1 - z ≠ 1 := by intro h; apply hz0; linear_combination -h
    exact ((differentiableAt_riemannZeta hz1).mul
      ((differentiableAt_riemannZeta h1z).comp z
        (differentiableAt_const _ |>.sub differentiableAt_id))).differentiableWithinAt
  have hhalf : (1 / 2 : ℂ) ∈ U := by
    rw [hmem]; constructor <;> norm_num
  have heq := han.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const (v := ((c : ℂ) ^ 2)))
    hUc hhalf (linie_haeuft_sich _ fun s hs => by rw [linie_produkt hs, hc s hs])
  have hm2 : (-2 : ℂ) ∈ U := by rw [hmem]; constructor <;> norm_num
  have hz2 : riemannZeta (-2) = 0 := by
    have := riemannZeta_neg_two_mul_nat_add_one 0
    norm_num at this; exact this
  have hc0 : (c : ℂ) ^ 2 = 0 := by
    have := heq hm2
    simp only at this
    rw [hz2, zero_mul] at this
    exact this.symm
  have hc0' : c = 0 := by
    have : (c : ℂ) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc0
    exact_mod_cast this
  -- ζ verschwindet auf der ganzen Linie, also nach dem Identitaetssatz auf {1}ᶜ
  have hV : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have hhalf' : (1 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have heq2 := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_frequently_eq_zero hV hhalf'
    (linie_haeuft_sich _ fun s hs => by
      have := hc s hs; rw [hc0'] at this; exact norm_eq_zero.1 this)
  have h2 : riemannZeta 2 = 0 := heq2 (by norm_num)
  exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re) h2

/-- Korollar: insbesondere ist |ζ(½+it)| nicht konstant 1. -/
theorem betrag_auf_linie_nicht_eins : ¬ ∀ s : ℂ, s.re = 1 / 2 → ‖riemannZeta s‖ = 1 :=
  betrag_auf_linie_nicht_konstant 1

/-! ## 7  Was von der Arbeitshypothese traegt: Spiegelung σ ↔ 1−σ und die reelle Welle auf σ = ½ -/

/-- 7a BESTAETIGT (Mathlib `completedRiemannZeta_one_sub`): Λ(1 − s) = Λ(s). -/
theorem lambda_spiegel (s : ℂ) : completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

/-- 7a: Die Linie σ = ½ ist die Fixgerade der Abbildung s ↦ 1 − conj s
    (Spiegelung σ ↔ 1−σ bei festem t). -/
theorem fixgerade_iff (s : ℂ) : 1 - conj s = s ↔ s.re = 1 / 2 := by
  rw [← paar_iff_linie]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- Hilfssatz (nicht in Mathlib, hier bewiesen): Γℝ(conj s) = conj Γℝ(s). -/
theorem gammaR_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have hπ : ((Real.pi : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_ne_zero.symm
  have e1 : -conj s / 2 = conj (-s / 2) := by simp [map_div₀, map_neg, map_ofNat]
  have e2 : conj s / 2 = conj (s / 2) := by simp [map_div₀, map_ofNat]
  rw [Gammaℝ, Gammaℝ, e1, e2, Complex.Gamma_conj, Complex.cpow_conj _ _ hπ, Complex.conj_ofReal,
    map_mul]

/-- Hilfssatz: fuer Re s > 0 ist Λ(s) = Γℝ(s)·ζ(s). -/
theorem lambda_eq_gammaR_mul_zeta {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs)]

/-- 7b Hilfssatz (nicht in Mathlib, hier bewiesen): Λ(conj s) = conj Λ(s) fuer ALLE s.
    Fuer Re s > 0 aus Λ = Γℝ·ζ, sonst ueber die Funktionalgleichung. -/
theorem lambda_conj (s : ℂ) : completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have rechts : ∀ w : ℂ, 0 < w.re →
      completedRiemannZeta (conj w) = conj (completedRiemannZeta w) := by
    intro w hw
    have hw' : 0 < (conj w).re := by simpa using hw
    rw [lambda_eq_gammaR_mul_zeta hw', lambda_eq_gammaR_mul_zeta hw, gammaR_conj, zeta_spiegel,
      map_mul]
  rcases lt_or_ge 0 s.re with h | h
  · exact rechts s h
  · have h1 : 0 < (1 - s).re := by simp; linarith
    have e : conj s = 1 - conj (1 - s) := by simp
    rw [e, lambda_spiegel, rechts _ h1, lambda_spiegel]

/-- 7: Die linke Haelfte ist das konjugierte Spiegelbild der rechten:
    Λ(1 − σ + it) = conj Λ(σ + it). „Kanal links" traegt keine neue Information. -/
theorem lambda_links_ist_konjugiert_rechts (s : ℂ) :
    completedRiemannZeta (1 - conj s) = conj (completedRiemannZeta s) := by
  rw [lambda_spiegel, lambda_conj]

/-- 7b BESTAETIGT („stehende Welle", Hardys Z-Prinzip): auf der kritischen Linie ist Λ reell. -/
theorem lambda_reell_auf_linie (t : ℝ) : (completedRiemannZeta (1 / 2 + t * I)).im = 0 := by
  set s : ℂ := 1 / 2 + t * I with hs
  have hre : s.re = 1 / 2 := by simp [hs]
  have h := lambda_links_ist_konjugiert_rechts s
  rw [(fixgerade_iff s).2 hre] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-! ## 8  „ζ ist die einzige Funktion, die addiert UND multipliziert" — woertlich widerlegt -/

open scoped LSeries.notation in
/-- 8a WIDERLEGT (woertlich), Beispiel 1: die L-Funktion des Hauptcharakters mod 2,
    L(s) = (1 − 2^(−s))·ζ(s), hat fuer Re s > 1 eine Dirichlet-Reihe UND ein Euler-Produkt
    mit derselben Koeffizientenfolge a, ist aber ≠ ζ. -/
theorem gegenbeispiel_mod2 :
    ∃ f : ℂ → ℂ, f ≠ riemannZeta ∧ ∃ a : ℕ → ℂ, ∀ s : ℂ, 1 < s.re →
      f s = LSeries a s ∧ ∏' p : Nat.Primes, (1 - a p * (p : ℂ) ^ (-s))⁻¹ = f s := by
  let χ : DirichletCharacter ℂ 2 := 1
  refine ⟨χ.LFunction, ?_, ↗χ, fun s hs => ⟨χ.LFunction_eq_LSeries hs, ?_⟩⟩
  · intro h
    have h2 := congrFun h 2
    have hL : χ.LFunction 2 = (1 - (2 : ℂ) ^ (-(2 : ℂ))) * riemannZeta 2 := by
      have := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 2) (s := 2)
        (by norm_num)
      rw [Nat.Prime.primeFactors Nat.prime_two] at this
      simpa using this
    rw [hL] at h2
    have hz : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    have hp : (2 : ℂ) ^ (-(2 : ℂ)) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and]; intro h0; exact absurd h0 two_ne_zero
    have : (2 : ℂ) ^ (-(2 : ℂ)) * riemannZeta 2 = 0 := by linear_combination -h2
    exact mul_ne_zero hp hz this
  · rw [χ.LSeries_eulerProduct_tprod hs, χ.LFunction_eq_LSeries hs]

open scoped LSeries.notation in
/-- 8a Beispiel 2: jeder Dirichlet-Charakter mod 3 mit χ(2) ≠ 1 (also nichttrivial) liefert eine
    Funktion ≠ ζ — die Koeffizienten einer konvergenten Dirichlet-Reihe sind eindeutig
    (Mathlib `LSeries.eq_of_LSeries_eventually_eq`). -/
theorem LFunction_ne_zeta_mod3 (χ : DirichletCharacter ℂ 3) (hχ : χ 2 ≠ 1) :
    χ.LFunction ≠ riemannZeta := by
  intro h
  have hf : LSeries.abscissaOfAbsConv ↗χ < ⊤ :=
    ((χ.LSeriesSummable_of_one_lt_re (s := 2) (by norm_num)).abscissaOfAbsConv_le).trans_lt
      (by simp)
  have hg : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < ⊤ :=
    ((LSeriesSummable_one_iff (s := 2)).2 (by norm_num)).abscissaOfAbsConv_le.trans_lt (by simp)
  have hev : (fun x : ℝ ↦ LSeries ↗χ x) =ᶠ[atTop] fun x ↦ LSeries 1 x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx' : 1 < ((x : ℂ)).re := by simpa using hx
    rw [← χ.LFunction_eq_LSeries hx', h, LSeries_one_eq_riemannZeta hx']
  have := LSeries.eq_of_LSeries_eventually_eq hf hg hev (n := 2) two_ne_zero
  apply hχ
  simpa using this

/-- Es gibt einen solchen Charakter (Mathlib: genug Einheitswurzeln in ℂ). -/
theorem existiert_charakter_mod3 : ∃ χ : DirichletCharacter ℂ 3, χ 2 ≠ 1 :=
  DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (by decide)

open scoped LSeries.notation in
/-- 8a WIDERLEGT (woertlich), Beispiel 2 komplett: es gibt eine Funktion ≠ ζ mit Dirichlet-Reihe
    und Euler-Produkt auf Re s > 1, die von einem NICHTtrivialen Charakter mod 3 kommt. -/
theorem gegenbeispiel_mod3 :
    ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 ∧ χ.LFunction ≠ riemannZeta ∧ ∀ s : ℂ, 1 < s.re →
      χ.LFunction s = LSeries ↗χ s ∧
      ∏' p : Nat.Primes, (1 - χ p * (p : ℂ) ^ (-s))⁻¹ = χ.LFunction s := by
  obtain ⟨χ, hχ⟩ := existiert_charakter_mod3
  refine ⟨χ, ?_, LFunction_ne_zeta_mod3 χ hχ, fun s hs =>
    ⟨χ.LFunction_eq_LSeries hs, by rw [χ.LSeries_eulerProduct_tprod hs, χ.LFunction_eq_LSeries hs]⟩⟩
  rintro rfl
  apply hχ
  exact MulChar.one_apply (by decide)

/-! ### 8c  i², (−1)², 1¹ — nur die Algebra -/

theorem i_quadrat : I ^ 2 = -1 := I_sq
theorem minus_eins_quadrat : ((-1 : ℂ)) ^ 2 = 1 := by norm_num
theorem i_hoch_vier : I ^ 4 = 1 := I_pow_four
theorem ordnung_i : orderOf I = 4 := by
  have h := orderOf_eq_prime_pow (p := 2) (n := 1) (x := I)
    (by rw [show (2 : ℕ) ^ 1 = 2 by norm_num, I_sq]; norm_num)
    (by rw [show (2 : ℕ) ^ (1 + 1) = 4 by norm_num]; exact I_pow_four)
  simpa using h

end StehendeWelle

/-! ## Achsen-Pruefung -/
#print axioms StehendeWelle.normierung_exakt
#print axioms StehendeWelle.ausloeschung_iff
#print axioms StehendeWelle.ausloeschung_gleiche_amplitude
#print axioms StehendeWelle.ausloeschung_gegenphase
#print axioms StehendeWelle.orthogonal_ausloeschung_nur_trivial
#print axioms StehendeWelle.orthogonal_pythagoras
#print axioms StehendeWelle.kanalProdukt_eq_zeta
#print axioms StehendeWelle.kanalSumme_eq_zeta
#print axioms StehendeWelle.kanaele_gleich
#print axioms StehendeWelle.kanalsumme_eq_zwei_zeta
#print axioms StehendeWelle.kanalsumme_null_iff
#print axioms StehendeWelle.kanalsumme_ne_null
#print axioms StehendeWelle.kanal2_divergiert_im_streifen
#print axioms StehendeWelle.zeta_spiegel
#print axioms StehendeWelle.paar_iff_linie
#print axioms StehendeWelle.nullstelle_conj
#print axioms StehendeWelle.nullstelle_eins_minus
#print axioms StehendeWelle.spiegelbilder_fallen_zusammen_iff
#print axioms StehendeWelle.nullstelle_links_trivial
#print axioms StehendeWelle.kernbehauptung_iff_RH
#print axioms StehendeWelle.linie_produkt
#print axioms StehendeWelle.linie_haeuft_sich
#print axioms StehendeWelle.betrag_auf_linie_nicht_konstant
#print axioms StehendeWelle.betrag_auf_linie_nicht_eins
#print axioms StehendeWelle.lambda_spiegel
#print axioms StehendeWelle.fixgerade_iff
#print axioms StehendeWelle.gammaR_conj
#print axioms StehendeWelle.lambda_eq_gammaR_mul_zeta
#print axioms StehendeWelle.lambda_conj
#print axioms StehendeWelle.lambda_links_ist_konjugiert_rechts
#print axioms StehendeWelle.lambda_reell_auf_linie
#print axioms StehendeWelle.gegenbeispiel_mod2
#print axioms StehendeWelle.LFunction_ne_zeta_mod3
#print axioms StehendeWelle.existiert_charakter_mod3
#print axioms StehendeWelle.gegenbeispiel_mod3
#print axioms StehendeWelle.i_quadrat
#print axioms StehendeWelle.minus_eins_quadrat
#print axioms StehendeWelle.i_hoch_vier
#print axioms StehendeWelle.ordnung_i
