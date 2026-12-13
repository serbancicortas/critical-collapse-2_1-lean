module

public import CriticalCollapse.Proofs.NonColl.RealWeightedBulk
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set NonColl RiiX2 Rii283 NCData Rrx294

/-- RR-64-B1 (RR-64-B §3.3): bound the coefficient of the four scalar
bulk terms uniformly on the closed range of perturbed real indices.
The curve coefficient is bounded before the cone and bootstrap point. -/
private theorem scalarBulkCoefficient {n : ℕ} (hn : 4 ≤ n)
    {c Λ K₀ L : ℝ} (hq : (3/4 : ℝ) ≤ c^2)
    (hqMax : c^2 ≤ 1-1/(2*(n : ℝ))) (hΛ : Λ < 0)
    (hK₀ : Riid288.curveK c Λ ≤ K₀) :
    let m := 1 / (2 * (1-c^2))
    let α := alphaC c
    let β := 2-α
    let K := Riid288.curveK c Λ ^ (1-c^2)
    (L+1)^2 *
      (K^m/(m*((c^2+1)/2)) + (K + K^(2*m-1)/((2*m-1)*α))/2 +
        (1+K/β)/2 + (1+K)/2) ≤
      (L+1)^2 * ((max 1 K₀)^((2:ℝ)*n)*2 + (max 1 K₀)*(n+1)+1) := by
  intro m α β K
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq0 : 0 < c^2 := by linarith only [hq]
  have hq1 : c^2 < 1 := hqMax.trans_lt (sub_lt_self _ (by positivity))
  have hden : 0 < 2*(1-c^2) := by linarith only [hq1]
  have hm : 2 ≤ m := by
    dsimp [m]
    rw [le_div_iff₀ hden]
    linarith only [hq]
  have hmn : m ≤ n := by
    dsimp [m]
    apply (div_le_iff₀ hden).2
    have h := (div_le_iff₀ (show 0 < 2*(n:ℝ) by positivity)).1
      (show 1/(2*(n:ℝ)) ≤ 1-c^2 by linarith only [hqMax])
    linarith only [h]
  have hα : 1 ≤ α := by
    dsimp [α,alphaC]
    nlinarith only [hq,sq_nonneg (c^2-3/4)]
  have hβ : 1/(n:ℝ) ≤ β := by
    have h := (div_le_iff₀ (show 0 < 2*(n:ℝ) by positivity)).1
      (show 1/(2*(n:ℝ)) ≤ 1-c^2 by linarith only [hqMax])
    apply (div_le_iff₀ hn0).2
    dsimp [β,α,alphaC]
    nlinarith only [h,mul_nonneg (mul_nonneg hn0.le hq0.le) (sub_nonneg.mpr hq1.le)]
  have hb : 0 < β := (one_div_pos.mpr hn0).trans_le hβ
  let M := max 1 K₀
  have hM : 1 ≤ M := le_max_left _ _
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hKpos := Riid288.curveK_pos c hΛ
  have hK : 0 < K := Real.rpow_pos_of_pos hKpos _
  have hKM : K ≤ M := by
    dsimp [K]
    calc
      _ ≤ M^(1-c^2) := Real.rpow_le_rpow hKpos.le (hK₀.trans (le_max_right _ _)) (by linarith)
      _ ≤ M^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by linarith only [hq0])
      _ = M := Real.rpow_one _
  have hpows {e : ℝ} (he : 0 ≤ e) (hen : e ≤ 2*(n:ℝ)) : K^e ≤ M^(2*(n:ℝ)) :=
    (Real.rpow_le_rpow hK.le hKM he).trans (Real.rpow_le_rpow_of_exponent_le hM hen)
  have hfirst : K^m/(m*((c^2+1)/2)) ≤ M^(2*(n:ℝ)) := by
    have hD : 1 ≤ m*((c^2+1)/2) := by nlinarith only [hm,hq0,mul_nonneg (sub_nonneg.mpr hm) hq0.le]
    exact (div_le_self (by positivity) hD).trans (hpows (by linarith only [hm]) (by linarith only [hmn,hn0]))
  have hsecond : K^(2*m-1)/((2*m-1)*α) ≤ M^(2*(n:ℝ)) := by
    have hD : 1 ≤ (2*m-1)*α := by
      nlinarith only [hm,hα,mul_nonneg (show 0 ≤ 2*m-1 by linarith only [hm]) (sub_nonneg.mpr hα)]
    exact (div_le_self (by positivity) hD).trans (hpows (by linarith only [hm]) (by linarith only [hmn]))
  have hthird : K/β ≤ M*n := by
    have hInv : β⁻¹ ≤ n := by
      simpa only [one_div,inv_inv] using inv_anti₀ (one_div_pos.mpr hn0) hβ
    rw [div_eq_mul_inv]
    exact mul_le_mul hKM hInv (inv_nonneg.mpr hb.le) hMp.le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [hfirst,hsecond,hthird,hKM,Real.rpow_nonneg hMp.le (2*(n:ℝ)),mul_nonneg hMp.le hn0.le]

/-- RR-64-B1 (RR-64-B §3.3 and arXiv v1 L.1657–1664): the scalar-product
term in the integrated Xi error on the real outgoing triangle.
The normalization of A1 and A2 is the bootstrap normalization.
The coefficient uses only the integer index, the curve coefficient
bound, and the coefficient of the leading scalar derivatives. -/
theorem rr64b1_realIndexScalarBulk {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn u v δ₁ δ₂ L K₀ : ℝ}
    (hq : (3/4 : ℝ) ≤ c^2) (hqMax : c^2 ≤ 1-1/(2*(n : ℝ)))
    (hΛ : Λ < 0) (hp : (u,v) ∈ regionII c Λ uIn) (hL : 0 ≤ L)
    (hK₀ : Riid288.curveK c Λ ≤ K₀) {fU fV eU eV : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1-c^2))
    let a := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let b := fun W => uCurve c Λ (inverseVChart m W)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..b V, ∫ W in a t..V, F (t,W)
    let β := 2-alphaC c
    ContinuousOn fU S → ContinuousOn fV S → ContinuousOn eU S → ContinuousOn eV S →
    (∀ p ∈ S, |fU p-eU p| ≤ L*|p.1|^(-(1:ℝ)) ∧
      |fV p-eV p| ≤ L*(|p.1|^(-(1/2:ℝ))*|p.2|^(m-1))) →
    ((∫ W in a u..V, eV (u,W)^2) + B (fun p => |p.1|⁻¹*eV p^2) ≤ |u|^δ₁) →
    (∀ W ∈ Icc (a u) V, (∫ t in u..b W, |t|^(c^2)*eU (t,W)^2) ≤ |u|^δ₂) →
    B (fun p => |fU p*fV p|) ≤
      ((L+1)^2 * ((max 1 K₀)^((2:ℝ)*n)*2 + (max 1 K₀)*(n+1)+1)) *
      (|u|^((c^2+1)/2) + |u|^(1+δ₂/2) +
        |u|^((δ₁+β)/2) + |u|^((δ₁+δ₂+1-c^2+β)/2)) := by
  intro m a V b S B β hfU hfV heU heV hleading hA1 hA2
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq1 : c^2 < 1 := hqMax.trans_lt (sub_lt_self _ (by positivity))
  exact (l94Audit_realJChartProduct hq hq1 hΛ hp hL
      hfU hfV heU heV hleading hA1 hA2).trans
    (mul_le_mul_of_nonneg_right (scalarBulkCoefficient hn hq hqMax hΛ hK₀) (by positivity))


/-- RR-64-B1 (RR-64-B §3.3): one coefficient serves the chart
scalar-product estimate for every perturbed parameter in RR-P. The
coefficient is selected before both cone and epsilon. -/
theorem rr64b1_perturbedScalarBulk {n : ℕ} (hn : 4 ≤ n)
    {Λ L : ℝ} (hΛ : Λ < 0) (hL : 0 ≤ L) :
    ∃ C > 0, ∀ c eps : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) → eps ∈ Ioc (0:ℝ) (1/16) →
      let d := cEps c eps
      ∀ {uIn u v δ₁ δ₂ : ℝ}, (u,v) ∈ regionII d Λ uIn →
      ∀ {fU fV eU eV : ℝ × ℝ → ℝ},
          let m := 1 / (2 * (1-d^2))
          let a := fun t => l94VChart m (vCurve d Λ t)
          let V := l94VChart m v
          let b := fun W => uCurve d Λ (inverseVChart m W)
          let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect d Λ uIn u v
          let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..b V, ∫ W in a t..V, F (t,W)
          let β := 2-alphaC d
          ContinuousOn fU S → ContinuousOn fV S → ContinuousOn eU S → ContinuousOn eV S →
          (∀ p ∈ S, |fU p-eU p| ≤ L*|p.1|^(-(1:ℝ)) ∧
            |fV p-eV p| ≤ L*(|p.1|^(-(1/2:ℝ))*|p.2|^(m-1))) →
          ((∫ W in a u..V, eV (u,W)^2) + B (fun p => |p.1|⁻¹*eV p^2) ≤ |u|^δ₁) →
          (∀ W ∈ Icc (a u) V, (∫ t in u..b W, |t|^(d^2)*eU (t,W)^2) ≤ |u|^δ₂) →
          B (fun p => |fU p*fV p|) ≤
            C *
            (|u|^((d^2+1)/2) + |u|^(1+δ₂/2) +
              |u|^((δ₁+β)/2) + |u|^((δ₁+δ₂+1-d^2+β)/2)) := by
  obtain ⟨_,_,K₀,_,hcurve⟩ := rrP_uniformCurveCoefficient hn hΛ
  let C := (L+1)^2 * ((max 1 K₀)^((2:ℝ)*n)*2 + (max 1 K₀)*(n+1)+1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro c eps hc he d uIn u v δ₁ δ₂ hp fU fV eU eV
  obtain ⟨p,hpbox,himg⟩ := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc he.1.le he.2
  have hq : d^2 ∈ Icc (3/4:ℝ) (1-1/(2*(n:ℝ))) := by
    have hEq : p.1 = d^2 := congrArg Prod.fst himg
    exact hEq ▸ hpbox.1
  have hK₀ : Riid288.curveK d Λ ≤ K₀ := (hcurve c eps hc he.1.le he.2).2
  exact rr64b1_realIndexScalarBulk hn hq.1 hq.2 hΛ hp hL hK₀

end CriticalCollapse.RrChainD
