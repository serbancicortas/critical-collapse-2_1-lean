module

public import CriticalCollapse.Proofs.Rii283.PreliminaryComparisons

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull Rii283

/-- Graph node RR-64-B1 (B1-C0), RR-64-B §3.2. The physical
zeroth-order comparisons under the weak A3/A4 bootstrap are
uniform over the real exponent interval used by the perturbed strip.
The hypothesis on the exponent gap is fixed before the cone and fields. -/
theorem rr64B1_preliminaryRealComparisons {Λ β₀ : ℝ} (hΛ : Λ < 0)
    (hβ₀ : 0 < β₀) :
    ∃ U > 0, ∃ gl > 0, ∃ gh > 0, ∃ dl > 0, ∃ dh > 0,
      ∀ c : ℝ, 3/4 ≤ c^2 → β₀ ≤ 2-alphaC c →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω r : ℝ × ℝ → ℝ,
      ∀ p ∈ regionII c Λ uIn,
      let q := c^2
      let W := (|p.2|^q*|p.1|^(-q)+|p.1|^(2:ℝ))⁻¹
      let T := 1+|p.1|^(q+2)*|p.2|^(-q)
      let P := |p.1|^q*|p.2|^(-q)
      let γ := Ω p/partialV D r p
      |γ-gammaA c Λ p| ≤ |p.1|^((2-alphaC c)/2)*W →
      |partialV D r p-dvRA c Λ p| ≤ |p.1|^((2-alphaC c)/2)*T →
      (gl*W ≤ γ ∧ γ ≤ gh*W) ∧
      (dl*T ≤ partialV D r p ∧ partialV D r p ≤ dh*T) ∧
      Ω p = γ*partialV D r p ∧ gl*dl*P ≤ Ω p ∧ Ω p ≤ gh*dh*P := by
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  let lo := min (1:ℝ) (|Λ|/384)
  let hi := max (16:ℝ) |Λ|
  have hlo : 0 < lo := lt_min zero_lt_one (by positivity)
  have hhi : 0 < hi := lt_max_of_lt_left (by norm_num)
  let δ := min (1/(4*hi)) (min (1/2:ℝ) lo/2)
  have hδ : 0 < δ := lt_min (by positivity) (half_pos (lt_min (by norm_num) hlo))
  let B := 2/β₀+3
  have hB : 0 < B := by dsimp [B]; positivity
  let σ := min β₀ (1/(2*B))
  have hσ : 0 < σ := lt_min hβ₀ (by positivity)
  let U := min (δ^(2/β₀)) (min (σ^(1/β₀)) 1)
  have hU : 0 < U := lt_min (Real.rpow_pos_of_pos hδ _) (lt_min (Real.rpow_pos_of_pos hσ _) zero_lt_one)
  refine ⟨U,hU,1/(4*hi),by positivity,3/(2*lo)+δ,by positivity,
    min (1/2:ℝ) lo/2,by exact half_pos (lt_min (by norm_num) hlo),hi+δ,add_pos hhi hδ,?_⟩
  intro c hc hβ uIn huIn D Ω r p hp q W T P γ hA3 hA4
  have hq : 0 < q := by linarith only [hc]
  let β := 2-alphaC c
  have hβpos := hβ₀.trans_le hβ
  have hq1 : q < 1 := by
    by_contra! h
    change 0 < 2-q*(q+1) at hβpos
    nlinarith only [hβpos,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ q+2 by positivity)]
  have hX : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hY : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
  have hXU : |p.1| ≤ U := by rw [abs_of_neg hp.2.1]; linarith only [hp.1,huIn.1]
  have hX1 : |p.1| ≤ 1 := hXU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs : |p.1|^(β/2) ≤ δ := by
    have hpδ := hXU.trans (min_le_left (δ^(2/β₀)) _)
    calc
      _ ≤ |p.1|^(β₀/2) := Real.rpow_le_rpow_of_exponent_ge hX hX1 (by dsimp [β]; linarith only [hβ])
      _ ≤ (δ^(2/β₀))^(β₀/2) := Real.rpow_le_rpow hX.le hpδ (by positivity)
      _ = δ := by rw [← Real.rpow_mul hδ.le,show 2/β₀*(β₀/2) = 1 by field_simp,Real.rpow_one]
  have hsmall : |p.1|^β ≤ σ := by
    calc
      _ ≤ |p.1|^β₀ := Real.rpow_le_rpow_of_exponent_ge hX hX1 hβ
      _ ≤ (σ^(1/β₀))^β₀ :=
        Real.rpow_le_rpow hX.le (hXU.trans ((min_le_right _ _).trans (min_le_left _ _))) hβ₀.le
      _ = σ := by rw [one_div,Real.rpow_inv_rpow hσ.le hβ₀.ne']
  have hpCurve : p.1 ≤ RiiX2.curveU |Λ| q p.2 := by
    have hCurve : vCurve c Λ p.1 = XiOde.paperCurve Λ c p.1 := by
      rw [Riid288.vCurve_eq hq]
      simp only [XiOde.paperCurve,XiOde.sourceCurve,Riid288.curveK,zC,abs_of_neg hp.2.1]
      ring
    exact (Rii153.paperCurve_le_iff hΛ hp.2.1 hp.2.2.2).1 (by rw [← hCurve]; exact hp.2.2.1)
  let a := (4:ℝ)^(2*q-1/2)
  let b := |Λ|/(4*(q+2))
  let k := (1/2:ℝ)*(4:ℝ)^(-2*q-1/2)*(|Λ|/(q+2))
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have haLo : lo ≤ a := (min_le_left _ _).trans (by
    dsimp [a]
    exact Real.one_le_rpow (by norm_num) (by change 3/4 ≤ q at hc; linarith only [hc]))
  have haHi : a ≤ hi := by
    have H : a ≤ (4:ℝ)^(2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hq1])
    exact (H.trans_eq (by norm_num)).trans (le_max_left _ _)
  have hbLo : lo ≤ b := (min_le_right _ _).trans (by
    apply div_le_div_of_nonneg_left hL.le (by positivity)
    linarith only [hq1])
  have hbHi : b ≤ hi := (div_le_self hL.le (by linarith only [hq.le])).trans (le_max_right _ _)
  have hkLo : lo ≤ k := by
    have hPower : (1:ℝ)/64 ≤ (4:ℝ)^(-2*q-1/2) := by
      calc
        _ = (4:ℝ)^(-3:ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hq1])
    have hFrac : |Λ|/3 ≤ |Λ|/(q+2) := div_le_div_of_nonneg_left hL.le
      (by positivity) (by linarith only [hq1])
    have hProd := mul_le_mul hPower hFrac (by positivity : 0 ≤ |Λ|/3) (Real.rpow_nonneg (by norm_num) _)
    exact (min_le_right _ _).trans (by dsimp [k]; linarith only [hProd])
  have hkHi : k ≤ hi := by
    have hPow : (4:ℝ)^(-2*q-1/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by norm_num) (by linarith only [hq.le])
    have hFrac : |Λ|/(q+2) ≤ |Λ| := div_le_self hL.le (by linarith only [hq.le])
    have hProd := mul_le_mul hPow hFrac (by positivity : 0 ≤ |Λ|/(q+2)) zero_le_one
    exact (show k ≤ |Λ| by dsimp [k]; linarith only [hProd,hL]).trans (le_max_right _ _)
  let S := |p.2|^q*|p.1|^(-q)
  let Z := |p.1|^(2:ℝ)
  let z := |p.1|^(q+2)*|p.2|^(-q)
  let bmodel := Rii153.gammaLeadingDenom |Λ| q p.1 p.2
  let e := Rii153.gammaA |Λ| q (p.1,p.2)*bmodel-1
  have hErr : |e| ≤ 1/2 := by
    have hσβ : σ ≤ β := (min_le_left _ _).trans hβ
    have hpt := Rii153.approxGammaAEstimate_pointwise hL hq hq1 hp.2.2.2 hpCurve
      (show |p.1|^β ≤ β from hsmall.trans hσβ)
    have hbound : 2/β+3/(q+2) ≤ B := by
      dsimp [B]
      exact add_le_add (div_le_div_of_nonneg_left (by norm_num) hβ₀ hβ)
        (div_le_self (by norm_num) (by linarith only [hq.le]))
    have hσB : B*σ ≤ 1/2 := by
      have H := mul_le_mul_of_nonneg_left (min_le_right β₀ (1/(2*B))) hB.le
      rwa [show B*(1/(2*B)) = 1/2 by field_simp] at H
    exact hpt.trans ((mul_le_mul hbound hsmall (by positivity) hB.le).trans hσB)
  have hModel : bmodel = a*S+b*Z := by
    dsimp [bmodel,Rii153.gammaLeadingDenom,a,S,b,Z]
    rw [Real.rpow_neg (abs_nonneg p.1),Real.rpow_two]
    simp only [div_eq_mul_inv,mul_assoc]
  have hG : gammaA c Λ p = (a*S+b*Z)⁻¹*(1+e) := by
    rw [Mixed204.gammaA_eq_rii hΛ.ne hq hp.2.2.2]
    dsimp only [e]
    rw [hModel]
    have hDenom : 0 < a*S+b*Z := by dsimp [S,Z]; positivity
    field_simp
    ring
  have hD : dvRA c Λ p = 1/2+k*z := by dsimp [dvRA,k,z,q]; ring
  have hGpar : δ ≤ 1/(4*max a b) := (min_le_left _ _).trans
    (one_div_le_one_div_of_le (by positivity) (by linarith only [max_le haHi hbHi]))
  have hDpar : δ ≤ min (1/2) k/2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_min_left _ hkLo) (by norm_num))
  have hS : 0 < S := by dsimp [S]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hW : 0 < W := by change 0 < (S+Z)⁻¹; positivity
  have hT : 0 < T := by change 0 < 1+z; positivity
  obtain ⟨hgb,hdb,_,hΩ⟩ := preliminaryBoundsII_perturbation hS hZ hz ha hb hk hErr hG
    (hs.trans hGpar) (hs.trans hDpar) hA3 (hD ▸ hA4)
  have hgb' : 1/(4*hi)*W ≤ γ ∧ γ ≤ (3/(2*lo)+δ)*W := by
    refine ⟨?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (by linarith only [max_le haHi hbHi])) hW.le).trans hgb.1
    · exact hgb.2.trans (mul_le_mul_of_nonneg_right (add_le_add
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by linarith only [le_min haLo hbLo])) hs) hW.le)
  have hdb' : min (1/2) lo/2*T ≤ partialV D r p ∧ partialV D r p ≤ (hi+δ)*T :=
    ⟨(mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (min_le_min_left _ hkLo) (by norm_num)) hT.le).trans hdb.1,
      hdb.2.trans (mul_le_mul_of_nonneg_right (add_le_add
        (max_le (by linarith only [le_max_left (16:ℝ) |Λ|]) hkHi) hs) hT.le)⟩
  exact ⟨hgb',hdb',hΩ, preliminaryBoundsII_lapse_comparison hW hT (by positivity)
    (half_pos (lt_min (by norm_num) hlo)) (preliminary_weight_product hX hY) hΩ hgb' hdb'⟩

end CriticalCollapse.RrChainB
