import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Exact algebra of the saved viewer BEFORE orthogonal lamps.
   x = one transverse coordinate, k = fourth coordinate;
   l = transverse lamp coordinate, d = lamp K, s = screen K.
   Applies to each R/I/J coordinate. No claim identifying this with omega3,
   no original Omega dynamics, no physical-light or reconstruction theorem.
   A field model of the ideal formula, not a floating-point verification.
-/
namespace AdrianProjectionV01
variable {F : Type*} [Field F]
def factor (k d s : F) : F := (s-d)/(k-d)
def shadow (x k l d s : F) : F := l + factor k d s * (x-l)

/-- Screen coordinate really lies on the screen, away from the pole. -/
theorem hits_screen (k d s : F) (h : k-d ≠ 0) :
    shadow k k d d s = s := by
  unfold shadow factor
  field_simp
  <;> ring

/-- Exact displacement between shadow and original transverse coordinate. -/
theorem displacement (x k l d s : F) (h : k-d ≠ 0) :
    shadow x k l d s - x = (s-k)/(k-d)*(x-l) := by
  unfold shadow factor
  field_simp
  <;> ring

/-- Same object and screen, two laterally displaced lamps: exact disparity. -/
theorem lamp_disparity (x k l₁ l₂ d s : F) (h : k-d ≠ 0) :
    shadow x k l₁ d s - shadow x k l₂ d s =
      (k-s)/(k-d)*(l₁-l₂) := by
  unfold shadow factor
  field_simp
  <;> ring

/-- Depth change changes the magnification; no time law is assumed. -/
theorem depth_change (k₁ k₂ d s : F) (h₁ : k₁-d ≠ 0) (h₂ : k₂-d ≠ 0) :
    factor k₁ d s - factor k₂ d s =
      (s-d)*(k₂-k₁)/((k₁-d)*(k₂-d)) := by
  unfold factor
  field_simp
  <;> ring

/-- Moving the screen is an additional independent source of motion. -/
theorem screen_change (x k l d s₁ s₂ : F) (h : k-d ≠ 0) :
    shadow x k l d s₁ - shadow x k l d s₂ =
      (s₁-s₂)/(k-d)*(x-l) := by
  unfold shadow factor
  field_simp
  <;> ring

/-- Points at different depths on a source ray have the same shadow.
    They remain different 4D points when k₁ ≠ k₂. -/
theorem ray_overlap (a k₁ k₂ l d s : F)
    (h₁ : k₁-d ≠ 0) (h₂ : k₂-d ≠ 0) :
    shadow (l+a*(k₁-d)) k₁ l d s =
    shadow (l+a*(k₂-d)) k₂ l d s := by
  unfold shadow factor
  field_simp
  <;> ring

#print axioms hits_screen
#print axioms displacement
#print axioms lamp_disparity
#print axioms depth_change
#print axioms screen_change
#print axioms ray_overlap
end AdrianProjectionV01
