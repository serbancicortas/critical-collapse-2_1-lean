module

public import CriticalCollapse.Proofs.NonColl.RealPreliminaryComparisons
public import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Rrx294 RrChainA Rii153 RiiX2 NCData

/-- Graph node RR-64-B1 (RR64B-CLOSE §3, preliminary geometry).
The leading denominator for the approximate gamma has a relative remainder
of order (U^{2-\alpha_\varepsilon}), with a single cutoff and coefficient
for the entire perturbed range. -/
theorem rr64b1_uniformGammaModel {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ {c eps uIn : ℝ},
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) → eps ∈ Icc (0:ℝ) (1/16) → uIn ∈ Ico (-U) 0 →
      let d := cEps c eps
      ∀ p ∈ regionII d Λ uIn,
        ∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC d) ∧ |e| ≤ 1/2 ∧
          CriticalCollapse.gammaA d Λ p =
            ((4:ℝ)^(2*d^2-1/2)*|p.2|^(d^2)*|p.1|^(-d^2) +
              |Λ|/(4*(d^2+2))*|p.1|^2)⁻¹*(1+e) := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let C := 2*(n:ℝ)+2
  have hC : 0 < C := by dsimp [C]; positivity
  let s := min 1 (min (n:ℝ)⁻¹ (1/(2*C)))
  have hs : 0 < s := lt_min one_pos (lt_min (inv_pos.mpr hn₀) (by positivity))
  let U := s^(n:ℝ)
  have hU : 0 < U := Real.rpow_pos_of_pos hs _
  have hU₁ : U ≤ 1 := Real.rpow_le_one hs.le (min_le_left _ _) hn₀.le
  refine ⟨U,hU,C,hC,?_⟩
  intro c eps uIn hc he hu d p hp
  let q := d^2
  let β := 2-alphaC d
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1 he.2
  have hq₀ : (3/4:ℝ) < q := hShift.2.2.2.1
  have hq₁ : q < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hgap : (2*(n:ℝ))⁻¹ ≤ 1-q := by
    have hEq : 1-c^2 = (2*(n:ℝ))⁻¹ := by rw [hc]; field_simp; ring
    linarith only [hEq,hShift.2.2.2.2.1]
  have hβeq : β = (1-q)*(q+2) := by dsimp [β,q,alphaC]; ring
  have hβ : (n:ℝ)⁻¹ ≤ β := by
    calc
      (n:ℝ)⁻¹ = 2*(2*(n:ℝ))⁻¹ := by field_simp
      _ ≤ 2*(1-q) := mul_le_mul_of_nonneg_left hgap (by norm_num)
      _ ≤ β := by rw [hβeq]; nlinarith only [mul_nonneg (sub_nonneg.mpr hq₁.le) (show 0 ≤ q by linarith)]
  have hβ₀ : 0 < β := (inv_pos.mpr hn₀).trans_le hβ
  have hβInv : β⁻¹ ≤ n := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hn₀) hβ
  have hX : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hXU : |p.1| ≤ U := by rw [abs_of_neg hp.2.1]; linarith only [hp.1,hu.1]
  have hsmall : |p.1|^β ≤ s := calc
    _ ≤ |p.1|^((n:ℝ)⁻¹) := Real.rpow_le_rpow_of_exponent_ge hX (hXU.trans hU₁) hβ
    _ ≤ U^((n:ℝ)⁻¹) := Real.rpow_le_rpow hX.le hXU (inv_nonneg.mpr hn₀.le)
    _ = s := by dsimp [U]; rw [← Real.rpow_mul hs.le,mul_inv_cancel₀ hn₀.ne',Real.rpow_one]
  have hsmallβ : |p.1|^β ≤ β :=
    hsmall.trans ((min_le_right _ _).trans ((min_le_left _ _).trans hβ))
  have hsmallC : C*|p.1|^β ≤ 1/2 := calc
    _ ≤ C*(1/(2*C)) := mul_le_mul_of_nonneg_left
      (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))) hC.le
    _ = _ := by field_simp
  have hcurve : p.1 ≤ curveU |Λ| q p.2 := by
    have heq : vCurve d Λ p.1 = XiOde.paperCurve Λ d p.1 := by
      rw [Riid288.vCurve_eq (show 0 < d^2 by exact (by norm_num : (0:ℝ)<3/4).trans hq₀)]
      simp only [XiOde.paperCurve, XiOde.sourceCurve, Riid288.curveK, zC, abs_of_neg hp.2.1]
      ring
    exact (Rii153.paperCurve_le_iff hΛ hp.2.1 hp.2.2.2).1
      (by rw [← heq]; exact hp.2.2.1)
  have hId : 2-regionAlpha q = β := rfl
  have hError := approxGammaAEstimate_pointwise (abs_pos.mpr hΛ.ne)
    (show 0 < q by linarith) hq₁ hp.2.2.2 hcurve (by rwa [hId])
  rw [hId] at hError
  let B := gammaLeadingDenom |Λ| q p.1 p.2
  let e := Rii153.gammaA |Λ| q p * B - 1
  have hError' : |e| ≤ (2/β+3/(q+2))*|p.1|^β := hError
  have hCoef : 2/β+3/(q+2) ≤ C := by
    have h2 : 3/(q+2) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    dsimp only [C]
    rw [div_eq_mul_inv 2 β]
    linarith only [hβInv,h2]
  have hE : |e| ≤ C*|p.1|^β :=
    hError'.trans (mul_le_mul_of_nonneg_right hCoef (by positivity))
  refine ⟨e,hE,hE.trans hsmallC,?_⟩
  have hY : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
  have hB : 0 < B := by dsimp [B,gammaLeadingDenom]; positivity
  have hBEq : (4:ℝ)^(2*d^2-1/2)*|p.2|^(d^2)*|p.1|^(-d^2) +
      |Λ|/(4*(d^2+2))*|p.1|^2 = B := by
    dsimp [B,q,gammaLeadingDenom]
    rw [Real.rpow_neg (abs_nonneg p.1)]
    ring
  rw [hBEq,Mixed204.gammaA_eq_rii hΛ.ne (show 0 < d^2 from (by norm_num : (0:ℝ)<3/4).trans hq₀)
    hp.2.2.2]
  dsimp only [e]
  field_simp
  ring

end CriticalCollapse.RrChainC
