module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Upg277

/-- Graph node C3-UPG(iv), complete far-edge affine arithmetic
(619–622): all physical edge contributions form
one affine expression in the original Y3 norm and the three old
tracked sizes. No product of two high quantities occurs. -/
theorem c3Upg_far_numeric_affine (M ell q H C eta : ℝ)
    (hM : 0 ≤ M) (hell : 0 ≤ ell) (hq : 0 ≤ q) (hH : 0 ≤ H)
    (hC : 0 ≤ C) (hη : 0 < eta) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ Y P W T : ℝ, 0 ≤ Y → 0 ≤ P → 0 ≤ W → 0 ≤ T →
      1+((24*C/eta+8*q*ell*P)+(24*C/eta+8*ell*W)+(24*C/eta+16*ell*T)+
        8*q*P+8*W+16*T+Y/8+(4*M^2+2*ell*M^2+2*ell*M*Y)+H*Y+
        (6*ell*M^2+(6*ell*M+6*ell^2*M+2*ell^2*M*H)*Y)) ≤ A*(1+Y+P+W+T) := by
  let a := 1+72*C/eta+4*M^2+8*ell*M^2
  let b := (1/8:ℝ)+2*ell*M+H+(6*ell*M+6*ell^2*M+2*ell^2*M*H)
  let p := 8*q*ell+8*q
  let w := 8*ell+8
  let t := 16*ell+16
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨a+b+p+w+t,by positivity,?_⟩
  intro Y P W T hY hP hW hT
  let E := 1+Y+P+W+T
  have hE : 1 ≤ E := by dsimp [E]; linarith
  have hYE : Y ≤ E := by dsimp [E]; linarith
  have hPE : P ≤ E := by dsimp [E]; linarith
  have hWE : W ≤ E := by dsimp [E]; linarith
  have hTE : T ≤ E := by dsimp [E]; linarith
  calc
    _ = a+b*Y+p*P+w*W+t*T := by dsimp [a,b,p,w,t]; ring
    _ ≤ a*E+b*E+p*E+w*E+t*E := by
      gcongr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hE ha
    _ = _ := by ring

end CriticalCollapse.Upg277
