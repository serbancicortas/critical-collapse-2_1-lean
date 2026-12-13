module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.GtChain176

/-- Graph node C3-HOL: numerical closure of the
two successive geometry transports. The coefficients precede both edge
Hölder sizes and depend only on the coefficient/sup controls and length. -/
theorem c3Hol_chain_constants (B K P ell : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hP : 0 ≤ P) (hell : 0 ≤ ell) :
    ∃ CW > 0, ∃ CR > 0, ∀ Ep Eg : ℝ, 0 ≤ Ep → 0 ≤ Eg →
      let Z := P*(1+ell*Ep)
      let W := ell*Eg+ell*(B*Z+(K*B+B)*ell)+(B*K+B)*ell
      W ≤ CW*(1+Ep+Eg) ∧
      ell*Eg+ell*(B*W+(K*B+B)*ell)+(B*K+B)*ell ≤ CR*(1+Ep+Eg) := by
  let D := ell^2*(K*B+B)+(B*K+B)*ell
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let a := ell^2*B*P
  let b := ell
  let c := ell*B*P+D
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := hell
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let CW := 1+a+b+c
  let CR := 1+ell+ell*B*CW+D
  have hCW : 0 < CW := by dsimp [CW]; positivity
  have hCR : 0 < CR := by dsimp [CR]; positivity
  refine ⟨CW,hCW,CR,hCR,?_⟩
  intro Ep Eg hEp hEg
  dsimp only
  let T := 1+Ep+Eg
  have hT : 1 ≤ T := by dsimp [T]; linarith
  have hT0 : 0 ≤ T := by linarith
  have hEpT : Ep ≤ T := by dsimp [T]; linarith
  have hEgT : Eg ≤ T := by dsimp [T]; linarith
  have hW : ell*Eg+ell*(B*(P*(1+ell*Ep))+(K*B+B)*ell)+(B*K+B)*ell ≤ CW*T := by
    calc _ = a*Ep+b*Eg+c := by dsimp [a,b,c,D]; ring
         _ ≤ a*T+b*T+c*T := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hEpT ha)
           (mul_le_mul_of_nonneg_left hEgT hb)) (le_mul_of_one_le_right hc hT)
         _ ≤ CW*T := by dsimp [CW]; nlinarith
  refine ⟨hW,?_⟩
  have hWm := mul_le_mul_of_nonneg_left hW (mul_nonneg hell hB)
  have hEgm := mul_le_mul_of_nonneg_left hEgT hell
  have hDm := le_mul_of_one_le_right hD hT
  dsimp only [CR]
  nlinarith

end CriticalCollapse.GtChain176
