module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Upg277

/-- Graph node C3-UPG(iv), affine gauge arithmetic
(619–622): simultaneous tame composition bounds
remain affine when the high field and chart inputs have affine caps.
All coefficients precede the high size. -/
theorem c3Upg_gauge_numeric_affine {b B E u v h k P Uf Ug Hf Hg : ℝ}
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hE : 0 ≤ E) (hP : 0 ≤ P)
    (hUf : Uf ≤ u*(1+P)) (hUg : Ug ≤ v*(1+P))
    (hHf : Hf ≤ h*(1+P)) (hHg : Hg ≤ k*(1+P)) :
    b+Uf+Ug+B*(B+Uf)*E+(B+Ug)*E+Hf+Hg ≤
      (b+u+v+B*(B+u)*E+(B+v)*E+h+k)*(1+P) := by
  have hconst : b ≤ b*(1+P) := by nlinarith
  have hlow : B ≤ B*(1+P) := by nlinarith
  calc _ ≤ b*(1+P)+u*(1+P)+v*(1+P)+
        B*((B+u)*(1+P))*E+((B+v)*(1+P))*E+h*(1+P)+k*(1+P) := by
          gcongr <;> linarith
       _ = _ := by ring

end CriticalCollapse.Upg277
