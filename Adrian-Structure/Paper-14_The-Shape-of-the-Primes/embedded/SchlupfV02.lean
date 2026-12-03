import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- V02 — Rekonstruktion aus mehreren Lampen (Anna, 29.10.2026).
   Gleiche Definitionen wie SchlupfV01 (KARIN), wörtlich übernommen:
   x = eine Querkoordinate, k = vierte Koordinate (K),
   l = Querkoordinate der Lampe, d = K der Lampe, s = K des Schirms.
   Seitliche Lampenfassung (Foto 28.10. 23:40 / 29.10. 22:35):
   alle Lampen teilen d und s und unterscheiden sich nur quer.
   Idealisiertes Körpermodell, keine Gleitkomma-Verifikation des Viewers.
   Keine Aussage über ω₃, kein Ω-Zeitgesetz, keine Quaternionendynamik.
-/
namespace AdrianProjectionV02
variable {F : Type*} [Field F]
def factor (k d s : F) : F := (s-d)/(k-d)
def shadow (x k l d s : F) : F := l + factor k d s * (x-l)

/-- Der Schatten ist affin in der Lampenposition. -/
theorem shadow_affine_in_lamp (x k l d s : F) :
    shadow x k l d s = factor k d s * x + (1 - factor k d s) * l := by
  unfold shadow; ring

/-- Zwei Lampen messen den Vergrößerungsfaktor (die verlorene Tiefe). -/
theorem factor_from_two_lamps (x k l₁ l₂ d s : F) (hl : l₁-l₂ ≠ 0) :
    1 - factor k d s =
      (shadow x k l₁ d s - shadow x k l₂ d s)/(l₁-l₂) := by
  rw [eq_div_iff hl]; unfold shadow; ring

theorem factor_ne_zero (k d s : F) (h : k-d ≠ 0) (hs : s-d ≠ 0) :
    factor k d s ≠ 0 := div_ne_zero hs h

/-- Aus dem Faktor folgt die Tiefe k zurück. -/
theorem depth_from_factor (k d s : F) (hs : s-d ≠ 0) :
    k = d + (s-d)/factor k d s := by
  unfold factor; field_simp; ring

/-- Aus Faktor und einem Schatten folgt die Querkoordinate zurück. -/
theorem coord_from_shadow (x k l d s : F) (h : k-d ≠ 0) (hs : s-d ≠ 0) :
    x = l + (shadow x k l d s - l)/factor k d s := by
  have hf := factor_ne_zero k d s h hs
  unfold shadow; field_simp; ring

/-- Die dritte Lampe ist eine Gegenprobe: ihr Schatten ist aus zwei
    anderen Schatten vorhergesagt. -/
theorem third_lamp_prediction (x k l₁ l₂ l₃ d s : F) (hl : l₁-l₂ ≠ 0) :
    shadow x k l₃ d s = shadow x k l₁ d s +
      (shadow x k l₁ d s - shadow x k l₂ d s)/(l₁-l₂)*(l₃-l₁) := by
  rw [← factor_from_two_lamps x k l₁ l₂ d s hl]; unfold shadow; ring

/-- Zwei Lampen mit verschiedener Querposition: gleiche Schatten
    erzwingen gleiche Punkte. Gegenstück zu V01.ray_overlap,
    wo EINE Lampe verschiedene Punkte zusammenfallen lässt. -/
theorem two_lamps_unique (x k x' k' l₁ l₂ d s : F)
    (h : k-d ≠ 0) (h' : k'-d ≠ 0) (hs : s-d ≠ 0) (hl : l₁-l₂ ≠ 0)
    (e₁ : shadow x k l₁ d s = shadow x' k' l₁ d s)
    (e₂ : shadow x k l₂ d s = shadow x' k' l₂ d s) :
    k = k' ∧ x = x' := by
  have h1 := factor_from_two_lamps x k l₁ l₂ d s hl
  have h2 := factor_from_two_lamps x' k' l₁ l₂ d s hl
  rw [e₁, e₂] at h1
  have ha : factor k d s = factor k' d s := by linear_combination h2 - h1
  have hk : k = k' := by
    have hq := ha
    unfold factor at hq
    rw [div_eq_div_iff h h'] at hq
    have := mul_left_cancel₀ hs hq
    linear_combination -this
  subst hk
  refine ⟨rfl, ?_⟩
  have hf := factor_ne_zero k d s h hs
  unfold shadow at e₁
  have := mul_left_cancel₀ hf (by linear_combination e₁ :
    factor k d s * (x-l₁) = factor k d s * (x'-l₁))
  linear_combination this

/-- 4D: Lampe R = (c,0,0,d), Lampe I = (0,c,0,d), gemeinsamer Schirm s.
    Die sechs Schattenkoordinaten dieser zwei Lampen bestimmen den
    4D-Punkt (xR, xI, xJ, k) eindeutig. Lampe J bleibt Gegenprobe. -/
theorem four_d_two_lamps_unique (xR xI xJ k xR' xI' xJ' k' c d s : F)
    (h : k-d ≠ 0) (h' : k'-d ≠ 0) (hs : s-d ≠ 0) (hc : c ≠ 0)
    (rR : shadow xR k c d s = shadow xR' k' c d s)
    (rI : shadow xI k 0 d s = shadow xI' k' 0 d s)
    (rJ : shadow xJ k 0 d s = shadow xJ' k' 0 d s)
    (iR : shadow xR k 0 d s = shadow xR' k' 0 d s)
    (iI : shadow xI k c d s = shadow xI' k' c d s) :
    xR = xR' ∧ xI = xI' ∧ xJ = xJ' ∧ k = k' := by
  have hc0 : c - 0 ≠ 0 := by simpa using hc
  obtain ⟨hk, hR⟩ := two_lamps_unique xR k xR' k' c 0 d s h h' hs hc0 rR iR
  subst hk
  obtain ⟨-, hI⟩ := two_lamps_unique xI k xI' k c 0 d s h h hs hc0 iI rI
  refine ⟨hR, hI, ?_, rfl⟩
  rw [coord_from_shadow xJ k 0 d s h hs, coord_from_shadow xJ' k 0 d s h hs, rJ]

#print axioms shadow_affine_in_lamp
#print axioms factor_from_two_lamps
#print axioms depth_from_factor
#print axioms coord_from_shadow
#print axioms third_lamp_prediction
#print axioms two_lamps_unique
#print axioms four_d_two_lamps_unique
end AdrianProjectionV02
