module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

/-!
# CTX-NEAR, level two: real-form absorption and bookkeeping

Source: L.726-744 (CTX-NEAR, level 2, proof steps 2-3). This file contains the purely arithmetic part of
the level-two near-triangle estimate: the absorption of the `ℓ^{1-β}·T^cn` term of CTX-GC(c)
through CTX-MT2(a),(b) (L.744) and the collection of all terms of CTX-GC(a),(b) into an affine
bound in `1 + 𝒯₂(τ-ε) + top₂(B_far)`. The ENNReal assembly uses CTX-GC, CTX-MT2 and CTX-L1.
-/

namespace CriticalCollapse.Near250

open scoped ENNReal

/-- Arithmetic helper: `ofReal C * (1 + ofReal x + ofReal y) = ofReal (C*(1+x+y))`. -/
theorem ofReal_mul_one_add_add {C x y : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal C * (1 + ENNReal.ofReal x + ENNReal.ofReal y) =
      ENNReal.ofReal (C*(1+x+y)) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (by linarith) hy,
    ENNReal.ofReal_add (by norm_num) hx, ENNReal.ofReal_one]

/-- Arithmetic helper: `ofReal C * (1 + ofReal x + ofReal y + ofReal z) = ofReal (C*(1+x+y+z))`. -/
theorem ofReal_mul_one_add_add_add {C x y z : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    ENNReal.ofReal C * (1 + ENNReal.ofReal x + ENNReal.ofReal y + ENNReal.ofReal z) =
      ENNReal.ofReal (C*(1+x+y+z)) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (by linarith) hz,
    ENNReal.ofReal_add (by linarith) hy, ENNReal.ofReal_add (by norm_num) hx, ENNReal.ofReal_one]

/-- Arithmetic helper with five summands. -/
theorem ofReal_mul_one_add5 {C x y z w : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    ENNReal.ofReal C * (1 + ENNReal.ofReal x + ENNReal.ofReal y + ENNReal.ofReal z +
      ENNReal.ofReal w) = ENNReal.ofReal (C*(1+x+y+z+w)) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (by linarith) hw,
    ENNReal.ofReal_add (by linarith) hz, ENNReal.ofReal_add (by linarith) hy,
    ENNReal.ofReal_add (by norm_num) hx, ENNReal.ofReal_one]

/-- CTX-NEAR, level 2, absorption and bookkeeping in real form: from CTX-GC(c) (`hc2`), CTX-MT2(a) (`hMa`), CTX-MT2(b) (`hMb`), the absorption
threshold `hθ` (`C ℓ^{1-β}·4(1+C_A)C_𝒜 ≤ 1/2`, written with `A₂ = 2(1+C_A)C_𝒜`) and the segment
estimate (`hseg`), the model top-two bound after CTX-GC(a),(b) is affine in `w`. Here
`p = ℓ^{1-β}`, `yc = ‖d^cn‖_𝒴`, `Scn = 𝒮^cn`, `tc = T^cn`, `z2 = Z₂^cn`, `w = 1 + 𝒯₂(τ-ε) +
top₂(B_far)`, and `y, s3, h3` are the three segment quantities. -/
theorem ctxNear_levelTwo_arith {C C₀ C₁ A₂ k p y s3 h3 tc z2 yc Scn w : ℝ}
    (hC : 0 < C) (_hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hA₂ : 0 < A₂) (hk0 : 0 ≤ k) (hp : 0 ≤ p)
    (hy0 : 0 ≤ y) (hs30 : 0 ≤ s3) (hh30 : 0 ≤ h3) (_htc0 : 0 ≤ tc) (_hz20 : 0 ≤ z2)
    (_hyc0 : 0 ≤ yc) (hScn0 : 0 ≤ Scn) (hz2Scn : z2 ≤ Scn) (hw1 : 1 ≤ w)
    (hseg : y + s3 + h3 ≤ C₀*w)
    (hc2 : yc ≤ C*(1+y+s3) + C*(p*tc))
    (hMa : Scn ≤ A₂*yc + 1)
    (hMb : tc ≤ 2*Scn + 30*k^5)
    (hθ : A₂*C*p*2 ≤ 1/2) :
    C*(1+tc+z2+C*(1+s3+h3+tc+C₁*(1+tc+z2))+C*(1+s3+h3+tc+C₁*(1+tc+z2))) ≤
      C*(1 + (2*(2*A₂*C + 15*k^5 + 2) + 30*k^5) + (2*A₂*C + 15*k^5 + 2) +
        2*C*(3 + (2*(2*A₂*C + 15*k^5 + 2) + 30*k^5) +
          C₁*(1 + (2*(2*A₂*C + 15*k^5 + 2) + 30*k^5) + (2*A₂*C + 15*k^5 + 2))))*(1+C₀)*w := by
  set B₁ := 2*A₂*C + 15*k^5 + 2 with hB₁
  set B₂ := 2*B₁ + 30*k^5 with hB₂
  set B₃ := C*(1 + B₂ + B₁ + 2*C*(3 + B₂ + C₁*(1+B₂+B₁))) with hB₃
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hB₂0 : 0 ≤ B₂ := by positivity
  have hB₃0 : 0 ≤ B₃ := by positivity
  have hθ0 : 0 ≤ A₂*C*p := by positivity
  have hScnB : Scn ≤ 2*A₂*C*(1+y+s3) + 15*k^5 + 2 := by
    have h1 : Scn ≤ A₂*(C*(1+y+s3) + C*(p*tc)) + 1 := by
      calc Scn ≤ A₂*yc + 1 := hMa
        _ ≤ A₂*(C*(1+y+s3) + C*(p*tc)) + 1 := by gcongr
    have h2 : A₂*C*p*tc ≤ A₂*C*p*(2*Scn + 30*k^5) := mul_le_mul_of_nonneg_left hMb hθ0
    have h3 : A₂*C*p*2*Scn ≤ (1/2)*Scn := mul_le_mul_of_nonneg_right hθ hScn0
    have h4 : A₂*C*p*2*k^5 ≤ (1/2)*k^5 := mul_le_mul_of_nonneg_right hθ (by positivity)
    nlinarith [h1, h2, h3, h4]
  set E := 1 + y + s3 + h3 with hE
  have hE1 : 1 ≤ E := by rw [hE]; linarith
  have hEw : E ≤ (1+C₀)*w := by rw [hE]; nlinarith [hseg, hw1]
  have hk5 : 0 ≤ (E-1)*k^5 := mul_nonneg (sub_nonneg.2 hE1) (pow_nonneg hk0 5)
  have hScnE : Scn ≤ B₁*E := by
    rw [hB₁]
    have : 2*A₂*C*(1+y+s3) ≤ 2*A₂*C*E := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hE]; linarith
    nlinarith [hScnB, this, hE1, hk5]
  have htcE : tc ≤ B₂*E := by
    rw [hB₂]
    nlinarith [hMb, hScnE, hE1, hk5]
  have hz2E : z2 ≤ B₁*E := hz2Scn.trans hScnE
  have hs3E : s3 ≤ E := by rw [hE]; linarith
  have hh3E : h3 ≤ E := by rw [hE]; linarith
  have hP3E : C*(1+s3+h3+tc+C₁*(1+tc+z2)) ≤ C*(3 + B₂ + C₁*(1+B₂+B₁))*E := by
    calc C*(1+s3+h3+tc+C₁*(1+tc+z2))
        ≤ C*(E+E+E+B₂*E+C₁*(E+B₂*E+B₁*E)) := by gcongr
      _ = C*(3 + B₂ + C₁*(1+B₂+B₁))*E := by ring
  have h1 : C*(1+tc+z2+C*(1+s3+h3+tc+C₁*(1+tc+z2))+C*(1+s3+h3+tc+C₁*(1+tc+z2))) ≤
      C*(E + B₂*E + B₁*E + C*(3 + B₂ + C₁*(1+B₂+B₁))*E + C*(3 + B₂ + C₁*(1+B₂+B₁))*E) := by
    gcongr
  have h2 : C*(E + B₂*E + B₁*E + C*(3 + B₂ + C₁*(1+B₂+B₁))*E +
      C*(3 + B₂ + C₁*(1+B₂+B₁))*E) = B₃*E := by
    rw [hB₃]; ring
  calc C*(1+tc+z2+C*(1+s3+h3+tc+C₁*(1+tc+z2))+C*(1+s3+h3+tc+C₁*(1+tc+z2))) ≤ B₃*E := by
        rw [← h2]; exact h1
    _ ≤ B₃*((1+C₀)*w) := mul_le_mul_of_nonneg_left hEw hB₃0
    _ = B₃*(1+C₀)*w := by ring

end CriticalCollapse.Near250
