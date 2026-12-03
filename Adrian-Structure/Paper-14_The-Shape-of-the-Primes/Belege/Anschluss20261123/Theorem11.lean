/-
Theorem11.lean — Mathlib (Lean 4.35.0-rc4, Projekt ~/work/adrian-lean). Hephaistos / Lean-Agent, 31.10.2026.
Zweck: Theorem 11 des Papers PAPER-14 (§ 3.14) als Äquivalenz formalisieren:
  „F(s) = ζ(2s)/ζ(s) ist holomorph auf Re s > ½  ⇔  ζ ist nullstellenfrei auf Re s > ½  ⇔  RH".
Hier wird RH NICHT bewiesen; bewiesen werden nur Äquivalenzen zwischen Aussagen (Klasse S, Lehrbuchmathematik).

BEFUND zur Zieldefinition: Mathlibs `riemannZeta 1` ist ein zugewiesener Wert (kein Pol), `riemannZeta_one_ne_zero`.
Der punktweise Quotient F hat deshalb bei s = 1 den Wert ζ(2)/ζ(1)_junk ≠ 0, während lim_{s→1} F(s) = 0.
F ist bei s = 1 unstetig; 1 liegt in {Re s > ½}. Die alte Zielaussage `Theorem11Ziel` (Schritt7Ziel.lean) ist deshalb
FALSCH — unabhängig von RH; siehe `not_theorem11Ziel` unten. Korrigierte Fassungen:
  * `Theorem11Ziel'`      : F holomorph auf der punktierten Halbebene {Re s > ½} \ {1}
  * `Theorem11Fortsetzung`: F' := update F 1 0 (hebbare Singularität, richtiger Wert 0) holomorph auf {Re s > ½}
-/
import Mathlib
import Adrian.Schritt7Ziel
import Adrian.Schritt7Rueck

open Complex Filter Topology Set

namespace Schritt7

/-! ## Grundbegriffe -/

/-- Die offene Halbebene Re s > ½. -/
def H : Set ℂ := {s : ℂ | 1 / 2 < s.re}

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_re

theorem one_mem_H : (1 : ℂ) ∈ H := by
  show (1 : ℝ) / 2 < (1 : ℂ).re
  simp; norm_num

/-- Nullstellenfreiheit von ζ auf Re s > ½ (die „rechte Hälfte" der RH). -/
def Nullstellenfrei : Prop := ∀ ρ : ℂ, 1 / 2 < ρ.re → riemannZeta ρ ≠ 0

/- `Theorem11Ziel' : Prop := DifferentiableOn ℂ F ({s : ℂ | 1 / 2 < s.re} \ {1})` (punktierte Halbebene)
ist in Schritt7Ziel.lean definiert (Koordinator, 31.10.) und wird hier benutzt; H \ {1} ist definitionsgleich. -/

/-- F mit dem richtigen Wert der holomorphen Fortsetzung bei s = 1 (nämlich 0). -/
noncomputable def F' : ℂ → ℂ := Function.update F 1 0

/-- **Theorem 11, Fortsetzungsfassung:** F' holomorph auf der ganzen Halbebene {Re s > ½}. -/
def Theorem11Fortsetzung : Prop := DifferentiableOn ℂ F' H

/-! ## Hilfssätze über ζ(2s) -/

theorem two_mul_ne_one {s : ℂ} (hs : 1 / 2 < s.re) : 2 * s ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem differentiableAt_zeta_two_mul {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => riemannZeta (2 * z)) s :=
  (differentiableAt_riemannZeta (two_mul_ne_one hs)).comp s (differentiableAt_id.const_mul 2)

theorem zeta_two_mul_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : riemannZeta (2 * s) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_lt_re
  simp; linarith

/-- Jede Nullstelle von ζ ist isoliert (Mathlib: `isDiscrete_riemannZetaZeros`). -/
theorem zeta_eventually_ne_zero_of_zero {ρ : ℂ} (h0 : riemannZeta ρ = 0) :
    ∀ᶠ s in 𝓝[≠] ρ, riemannZeta s ≠ 0 := by
  have hd := isDiscrete_iff_nhdsNE.mp isDiscrete_riemannZetaZeros ρ h0
  rw [inf_principal_eq_bot] at hd
  exact hd

/-! ## (⇐) Nullstellenfreiheit ⇒ F holomorph auf der punktierten Halbebene -/

theorem theorem11'_of_nullstellenfrei (h : Nullstellenfrei) : Theorem11Ziel' := by
  intro s hs
  obtain ⟨hsH, hs1⟩ := hs
  have hs1' : s ≠ 1 := hs1
  exact ((differentiableAt_zeta_two_mul hsH).div (differentiableAt_riemannZeta hs1')
    (h s hsH)).differentiableWithinAt

/-! ## (⇒) Kernlemma: ist G bei ρ stetig und stimmt G nahe ρ mit F überein, so ist ζ(ρ) ≠ 0 -/

theorem zeta_ne_zero_of_continuousAt {G : ℂ → ℂ} {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (hG : ContinuousAt G ρ) (hGF : ∀ᶠ s in 𝓝[≠] ρ, G s = F s) : riemannZeta ρ ≠ 0 := by
  intro h0
  have hev := zeta_eventually_ne_zero_of_zero h0
  have hρ1 : ρ ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ h0)
  have hζ : ContinuousAt riemannZeta ρ := (differentiableAt_riemannZeta hρ1).continuousAt
  -- links: G(s)·ζ(s) → G(ρ)·0 = 0
  have h1 : Tendsto (fun s => G s * riemannZeta s) (𝓝[≠] ρ) (𝓝 0) := by
    have := hG.tendsto.mul hζ.tendsto
    rw [h0, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- rechts: G(s)·ζ(s) = ζ(2s) → ζ(2ρ)
  have h2 : Tendsto (fun s => G s * riemannZeta s) (𝓝[≠] ρ) (𝓝 (riemannZeta (2 * ρ))) := by
    have hc : Tendsto (fun s : ℂ => riemannZeta (2 * s)) (𝓝[≠] ρ) (𝓝 (riemannZeta (2 * ρ))) :=
      (differentiableAt_zeta_two_mul hρ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [hGF, hev] with s hs hs'
    rw [hs]
    unfold F
    rw [div_mul_cancel₀ _ hs']
  exact zeta_two_mul_ne_zero hρ (tendsto_nhds_unique h1 h2).symm

theorem nullstellenfrei_of_theorem11' (h : Theorem11Ziel') : Nullstellenfrei := by
  intro ρ hρ h0
  have hρ1 : ρ ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ h0)
  have hnhds : H \ {1} ∈ 𝓝 ρ := (isOpen_H.sdiff isClosed_singleton).mem_nhds ⟨hρ, hρ1⟩
  have hG : ContinuousAt F ρ := (h.differentiableAt hnhds).continuousAt
  exact zeta_ne_zero_of_continuousAt hρ hG (Eventually.of_forall fun _ => rfl) h0

/-- **Theorem 11 (punktierte Fassung) ⇔ Nullstellenfreiheit auf Re s > ½.** -/
theorem theorem11'_iff_nullstellenfrei : Theorem11Ziel' ↔ Nullstellenfrei :=
  ⟨nullstellenfrei_of_theorem11', theorem11'_of_nullstellenfrei⟩

/-! ## Die Fortsetzungsfassung: hebbare Singularität bei s = 1 -/

/-- F(s) → 0 für s → 1 (Pol von ζ im Nenner, `riemannZeta_residue_one`). -/
theorem tendsto_F_one : Tendsto F (𝓝[≠] 1) (𝓝 0) := by
  have hA : Tendsto (fun s : ℂ => riemannZeta (2 * s)) (𝓝[≠] 1) (𝓝 (riemannZeta (2 * 1))) :=
    (differentiableAt_zeta_two_mul (show (1 / 2 : ℝ) < (1 : ℂ).re from one_mem_H)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_id.sub continuous_const).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hprod := (hA.mul hB).div riemannZeta_residue_one one_ne_zero
  rw [mul_zero, zero_div] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  simp only [Pi.div_apply]
  unfold F
  rw [mul_comm (s - 1) (riemannZeta s), mul_div_mul_right _ _ hs1]

theorem continuousAt_F'_one : ContinuousAt F' 1 := by
  unfold F'
  rw [continuousAt_update_same]
  exact tendsto_F_one

theorem F'_eq_F {s : ℂ} (hs : s ≠ 1) : F' s = F s := Function.update_of_ne hs _ _

/-- Die Fortsetzungsfassung ist äquivalent zur punktierten Fassung (Riemannscher Hebbarkeitssatz). -/
theorem theorem11_fortsetzung_iff_theorem11' : Theorem11Fortsetzung ↔ Theorem11Ziel' := by
  show DifferentiableOn ℂ F' H ↔ DifferentiableOn ℂ F (H \ {1})
  rw [← differentiableOn_compl_singleton_and_continuousAt_iff (isOpen_H.mem_nhds one_mem_H)]
  have hcongr : DifferentiableOn ℂ F' (H \ {1}) ↔ DifferentiableOn ℂ F (H \ {1}) :=
    differentiableOn_congr fun s hs => F'_eq_F hs.2
  rw [hcongr]
  exact ⟨fun h => h.1, fun h => ⟨h, continuousAt_F'_one⟩⟩

theorem theorem11_fortsetzung_iff_nullstellenfrei : Theorem11Fortsetzung ↔ Nullstellenfrei :=
  theorem11_fortsetzung_iff_theorem11'.trans theorem11'_iff_nullstellenfrei

/-! ## Der Defekt der alten Definition: `Theorem11Ziel` ist falsch (Junk-Wert bei s = 1) -/

theorem not_theorem11Ziel : ¬ Theorem11Ziel := by
  intro h
  have hc : ContinuousAt F 1 := (h.differentiableAt (isOpen_H.mem_nhds one_mem_H)).continuousAt
  have h1 : Tendsto F (𝓝[≠] 1) (𝓝 (F 1)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have hF1 : F 1 = 0 := tendsto_nhds_unique h1 tendsto_F_one
  exact div_ne_zero (zeta_two_mul_ne_zero (show (1 / 2 : ℝ) < (1 : ℂ).re from one_mem_H)) riemannZeta_one_ne_zero hF1

/-! ## Anschluss an RH und Schritt 7 -/

-- `hline_mathlib` kommt seit 31.10. 15:20 aus Schritt7Rueck.lean (unbedingt), hier nicht erneut deklariert.

/-- Nullstellenfreiheit auf Re s > ½ ⇔ Mathlibs `RiemannHypothesis` (über die Funktionalgleichung). -/
theorem nullstellenfrei_iff_rh : Nullstellenfrei ↔ RiemannHypothesis := by
  constructor
  · intro h ρ h0 htriv hne1
    by_contra hre
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · rcases le_or_gt ρ.re 0 with hle | hpos
      · exact htriv (trivial_of_re_nonpos hline_mathlib h0 hle)
      · have h1 := zeta_zero_one_sub h0 hpos (by linarith)
        exact h (1 - ρ) (by simp; linarith) h1
    · exact h ρ hgt h0
  · intro h ρ hρ h0
    rcases lt_or_ge ρ.re 1 with hlt | hge
    · have := h ρ h0 ?_ (fun h1 => riemannZeta_one_ne_zero (h1 ▸ h0))
      · linarith
      · rintro ⟨n, hn⟩
        have := congrArg Complex.re hn
        simp at this
        linarith
    · exact riemannZeta_ne_zero_of_one_le_re hge h0

/-- **Theorem 11 (punktiert) ⇔ RH.** -/
theorem theorem11'_iff_rh : Theorem11Ziel' ↔ RiemannHypothesis :=
  theorem11'_iff_nullstellenfrei.trans nullstellenfrei_iff_rh

/-- **Theorem 11 (Fortsetzung) ⇔ RH.** -/
theorem theorem11_fortsetzung_iff_rh : Theorem11Fortsetzung ↔ RiemannHypothesis :=
  theorem11_fortsetzung_iff_nullstellenfrei.trans nullstellenfrei_iff_rh

/-- **Theorem 11 (punktiert) ⇔ Schritt 7**, mit der Hypothese `hline` wie in Schritt7Rueck.lean. -/
theorem theorem11'_iff_schritt7 (hline : ∀ s : ℂ, s.re = 1 → riemannZeta s ≠ 0) :
    Theorem11Ziel' ↔ Schritt7 :=
  theorem11'_iff_rh.trans (schritt7_iff_rh hline).symm

/-- **Theorem 11 (punktiert) ⇔ Schritt 7**, ohne Zusatzhypothese (hline aus Mathlib). -/
theorem theorem11'_iff_schritt7' : Theorem11Ziel' ↔ Schritt7 :=
  theorem11'_iff_schritt7 hline_mathlib

/-- **Theorem 11 (Fortsetzung) ⇔ Schritt 7**, ohne Zusatzhypothese. -/
theorem theorem11_fortsetzung_iff_schritt7 : Theorem11Fortsetzung ↔ Schritt7 :=
  theorem11_fortsetzung_iff_theorem11'.trans theorem11'_iff_schritt7'

end Schritt7

#print axioms Schritt7.isOpen_H
#print axioms Schritt7.one_mem_H
#print axioms Schritt7.two_mul_ne_one
#print axioms Schritt7.differentiableAt_zeta_two_mul
#print axioms Schritt7.zeta_two_mul_ne_zero
#print axioms Schritt7.zeta_eventually_ne_zero_of_zero
#print axioms Schritt7.theorem11'_of_nullstellenfrei
#print axioms Schritt7.zeta_ne_zero_of_continuousAt
#print axioms Schritt7.nullstellenfrei_of_theorem11'
#print axioms Schritt7.theorem11'_iff_nullstellenfrei
#print axioms Schritt7.tendsto_F_one
#print axioms Schritt7.continuousAt_F'_one
#print axioms Schritt7.F'_eq_F
#print axioms Schritt7.theorem11_fortsetzung_iff_theorem11'
#print axioms Schritt7.theorem11_fortsetzung_iff_nullstellenfrei
#print axioms Schritt7.not_theorem11Ziel
#print axioms Schritt7.hline_mathlib
#print axioms Schritt7.nullstellenfrei_iff_rh
#print axioms Schritt7.theorem11'_iff_rh
#print axioms Schritt7.theorem11_fortsetzung_iff_rh
#print axioms Schritt7.theorem11'_iff_schritt7
#print axioms Schritt7.theorem11'_iff_schritt7'
#print axioms Schritt7.theorem11_fortsetzung_iff_schritt7
