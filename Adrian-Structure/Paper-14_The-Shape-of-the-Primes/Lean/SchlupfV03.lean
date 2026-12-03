import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/- V03 — die Projektion als Abbildung des ganzen 4D-Raums (Anna, 30.10.2026).
   Punkte P : Fin 4 → F, Koordinaten 0,1,2 = R,I,J, Koordinate 3 = K.
   Lampe L, Schirm K = s. Der Schatten ist der Punkt auf der Geraden
   von L durch P mit K = s:  proj L s P = L + a·(P − L), a = (s−L₃)/(P₃−L₃).
   Koordinatenweise genau die Formel aus V01/V02 (Satz proj_coord).
   Idealisiertes Körpermodell. Keine Aussage über ω₃, Ω-Zeitgesetz,
   Quaternionendynamik oder die orthogonale Viewer-Fassung.
-/
namespace AdrianProjectionV03
variable {F : Type*} [Field F]
def factor (k d s : F) : F := (s-d)/(k-d)
def shadow (x k l d s : F) : F := l + factor k d s * (x-l)

/-- Zentralprojektion von Lampe L auf den Schirm K = s. -/
def proj (L : Fin 4 → F) (s : F) (P : Fin 4 → F) : Fin 4 → F :=
  L + factor (P 3) (L 3) s • (P - L)

/-- Jede Koordinate ist die V01/V02-Schattenformel. -/
theorem proj_coord (L P : Fin 4 → F) (s : F) (j : Fin 4) :
    proj L s P j = shadow (P j) (P 3) (L j) (L 3) s := by
  simp [proj, shadow, smul_eq_mul]

/-- Der Schatten liegt auf dem Schirm. -/
theorem proj_on_screen (L P : Fin 4 → F) (s : F) (h : P 3 - L 3 ≠ 0) :
    proj L s P 3 = s := by
  rw [proj_coord]; unfold shadow factor; field_simp; ring

/-- Der Schatten liegt auf dem Lichtstrahl: er ist ein Punkt der
    Mathlib-Geraden lineMap L P. -/
theorem proj_eq_lineMap (L P : Fin 4 → F) (s : F) :
    proj L s P = AffineMap.lineMap L P (factor (P 3) (L 3) s) := by
  rw [AffineMap.lineMap_apply_module]
  funext j; simp [proj, smul_eq_mul]; ring

/-- Alle Punkte desselben Strahls (außer der Lampe) werfen denselben
    Schatten: die Tiefe entlang des Strahls ist verloren. -/
theorem proj_ray_invariant (L P : Fin 4 → F) (s t : F)
    (ht : t ≠ 0) (h : P 3 - L 3 ≠ 0) :
    proj L s (AffineMap.lineMap L P t) = proj L s P := by
  funext j
  rw [proj_coord, proj_coord, AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold shadow factor
  have hk : (1 - t) * L 3 + t * P 3 - L 3 = t * (P 3 - L 3) := by ring
  rw [hk]
  field_simp
  ring

/-- Zwei Lampen auf gleicher Höhe d, die sich in einer Querrichtung j
    unterscheiden: gleiche Schatten unter beiden Lampen erzwingen
    denselben 4D-Punkt. (V02 four_d_two_lamps_unique, jetzt für
    beliebige Lampenlagen und als Abbildung.) -/
theorem two_lamps_injective (L₁ L₂ P P' : Fin 4 → F) (s : F) (j : Fin 4)
    (hd : L₁ 3 = L₂ 3) (hj : L₁ j - L₂ j ≠ 0)
    (h : P 3 - L₁ 3 ≠ 0) (h' : P' 3 - L₁ 3 ≠ 0) (hs : s - L₁ 3 ≠ 0)
    (e₁ : proj L₁ s P = proj L₁ s P') (e₂ : proj L₂ s P = proj L₂ s P') :
    P = P' := by
  -- Schritt 1: der Faktor ist gleich (aus Koordinate j beider Lampen)
  have c₁ := congrFun e₁ j
  have c₂ := congrFun e₂ j
  rw [proj_coord, proj_coord] at c₁ c₂
  rw [← hd] at c₂
  have ha : factor (P 3) (L₁ 3) s = factor (P' 3) (L₁ 3) s := by
    unfold shadow at c₁ c₂
    have hdiff : (1 - factor (P 3) (L₁ 3) s) * (L₁ j - L₂ j) =
        (1 - factor (P' 3) (L₁ 3) s) * (L₁ j - L₂ j) := by
      linear_combination c₁ - c₂
    have := mul_right_cancel₀ hj hdiff
    linear_combination -this
  -- Schritt 2: daraus die Tiefe
  have hk : P 3 = P' 3 := by
    have hq := ha
    unfold factor at hq
    rw [div_eq_div_iff h h'] at hq
    have := mul_left_cancel₀ hs hq
    linear_combination -this
  -- Schritt 3: jede Koordinate aus dem Schatten der Lampe L₁
  have hf : factor (P 3) (L₁ 3) s ≠ 0 := div_ne_zero hs h
  funext i
  have ci := congrFun e₁ i
  rw [proj_coord, proj_coord, ← hk] at ci
  unfold shadow at ci
  have := mul_left_cancel₀ hf (by linear_combination ci :
    factor (P 3) (L₁ 3) s * (P i - L₁ i) = factor (P 3) (L₁ 3) s * (P' i - L₁ i))
  linear_combination this

#print axioms proj_coord
#print axioms proj_on_screen
#print axioms proj_eq_lineMap
#print axioms proj_ray_invariant
#print axioms two_lamps_injective
end AdrianProjectionV03
