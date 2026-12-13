module

public import CriticalCollapse.Proofs.RiiOwnerB.FinalMixedBound
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarThirdWave
public import CriticalCollapse.Proofs.RiiOwnerB.SourceTransport
public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingSecondChart
public import CriticalCollapse.Proofs.RiiOwnerB.CurveHigherPower

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1802–1804):
the analytic pointwise assembly on the frozen source region. It consumes
coefficient bounds and derives both target weights; source predecessor
instantiation and uniform witness selection are handled separately. -/
theorem finalScalar_region_pointwise {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0) (hu1 : uIn ∈ Ico (-1:ℝ) 0)
    {C0 P0 B C2 D2 T Ymax : ℝ}
    (hC0 : 0 < C0) (hP0 : 0 < P0) (hB : 0 < B) (hC2 : 0 < C2)
    (hD2 : 0 < D2) (hT : 0 < T) (hYmax : 0 < Ymax)
    {O R Φ : ℝ × ℝ → ℝ}
    (hchart : IsDoubleNullSolution 3 Λ (regionIIV n c Λ uIn) O R Φ)
    (hradAll : ∀ p ∈ regionIIV n c Λ uIn, 0 < R p)
    {p : ℝ × ℝ} (hp : p ∈ regionIIV n c Λ uIn)
    (HY : |p.2| ≤ Ymax)
    (hrad : |p.1|/4 ≤ R p)
    (hrv : |partialV (regionIIV n c Λ uIn) R p| ≤ C0*(|p.1|^(c^2+2)+|p.2|^(2*(n:ℝ)-1)))
    (hruError : |partialU (regionIIV n c Λ uIn) R p+1/2| ≤ C0*|p.1|^(2:ℕ))
    (hruv : |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) R) p| ≤ C0*|p.1|^(c^2+1))
    (hpuError : |partialU (regionIIV n c Λ uIn) Φ p-c/(|p.1|)| ≤ P0*|p.1|^(1-alphaC c))
    (hpv : |partialV (regionIIV n c Λ uIn) Φ p| ≤ B*(|p.2|^((n:ℝ)-1)*|p.1|^(-(1/2):ℝ)+|p.1|^(c^2+1)))
    (hpuv : |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ) p| ≤ B*(|p.2|^((n:ℝ)-1)*|p.1|^(-(3/2):ℝ)+|p.1|^(c^2)))
    (hrvv : |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) R) p| ≤ C2*
      (|p.1|^(2*c^2+3)+|p.1|^(c^2+2)*(|p.2|^((n:ℝ)-1)*|uCurve c Λ (-|p.2|^(2*n))|^(-(1/2):ℝ))+|p.2|^(2*(n:ℝ)-2)))
    (hI : |∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1,
      partialV (regionIIV n c Λ uIn) (fun q => (1/(2*Real.sqrt (R q)))*partialV (regionIIV n c Λ uIn) R q*partialU (regionIIV n c Λ uIn) Φ q) (t,p.2)| ≤
      D2*(|p.1|^(2*c^2+5/2)+|p.2|^(2*(n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1:ℝ)))
    (hinterp : |p.1|^(c^2)*(|p.2|^((n:ℝ)-1)*|uCurve c Λ (-|p.2|^(2*n))|^(-(1/2):ℝ)) ≤
      D2*(|p.1|^(-(3/2):ℝ)*|p.2|^((n:ℝ)-2)+|p.1|^(2*c^2+1)))
    (htrace : |partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (R q)*partialV (regionIIV n c Λ uIn) Φ q)
      (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ T*|p.2|^((n:ℝ)-2)) :
    let K := Real.sqrt (Riid288.curveK c Λ)
    let S := T+D2*(1+K)+C0*B*(1+Ymax+K^2+K*Ymax)
    let M := 2*(3*C0*B*(1+Ymax+K^2+K*Ymax)+C0*B*(1+Ymax)+(C0+1)*(2*S)+C2*(1+P0)*(1+D2+K))
    |Real.sqrt (R p)*partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ) p| ≤ S*(|p.2|^((n:ℝ)-2)+|p.1|^(2*c^2+5/2)) ∧
    |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ)) p| ≤
      M*(|p.1|^(-(3/2):ℝ)*|p.2|^((n:ℝ)-2)+|p.1|^(2*c^2+1)) := by
  intro K S M
  let P := regionIIV n c Λ uIn
  have hK : 0 < K := Real.sqrt_pos.mpr (Riid288.curveK_pos c hΛ)
  have hS : 0 < S := by dsimp [S]; positivity
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  have hchart2 : IsDoubleNullSolution 2 Λ P O R Φ :=
    ⟨by norm_num,hchart.2.1,hchart.2.2.1.of_le (by norm_num),hchart.2.2.2.1.of_le (by norm_num),
      hchart.2.2.2.2.1.of_le (by norm_num),hchart.2.2.2.2.2⟩
  have hg := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
  have hx : 0 < |p.1| := abs_pos.mpr hg.2.1.ne
  have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg hg.2.1]; linarith [hu1.1,hg.1]
  have hy : 0 < |p.2| := abs_pos.mpr hg.2.2.2.ne
  have hh := regionIIV_horizontal hn hc hΛ hp
  have ht := hh.2 _ ⟨hh.1,le_rfl⟩
  have ha := ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn _).1 ht).2.1
  have hm : 0 < |uCurve c Λ (-|p.2|^(2*n))| := abs_pos.mpr ha.ne
  have hmX : |uCurve c Λ (-|p.2|^(2*n))| ≤ |p.1| := by rw [abs_of_neg ha,abs_of_neg hg.2.1]; linarith [hh.1]
  have Hcurve := matching_curve_power hn hc hΛ hp
  have HK := (curve_sqrt_power_control hy hm (hmX.trans hx1) (Riid288.curveK_pos c hΛ) (sq_nonneg c) Hcurve).1
  have Hsecond := finalScalar_second_bound hx hy hm hmX hx1 (sq_nonneg c) hK.le hYmax.le HY HK
    hrad hC0.le hB.le hrv hpv htrace hI hD2.le
    (regionII_scalarSecond_integral hn hc hΛ O R Φ hchart hradAll hp) (weightedSecond_scalar_expansion hchart2 hp (hradAll p hp))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hqhi : c^2 < 1 := by
    rw [hc]
    exact (div_lt_one (by positivity : 0 < 2*(n:ℝ))).2 (by linarith only [hnR])
  have hcn : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith only [hqhi],by nlinarith only [hqhi]⟩
  have hpu := duPhi_bound_of_asymptotic hx hx1 hcn (by linarith [hβ.1]) hP0.le hpuError
  have hru : |partialU P R p| ≤ C0+1 := by
    have Hpow : |p.1|^2 ≤ 1 := by nlinarith only [hx1,hx.le,sq_nonneg (|p.1|-1)]
    have H := (abs_sub (partialU P R p+1/2) (1/2:ℝ)).trans (add_le_add hruError le_rfl)
    norm_num at H
    rw [sq_abs] at Hpow
    nlinarith only [H,mul_le_mul_of_nonneg_left Hpow hC0.le]
  have Hmixed := finalScalar_mixed_bound hx hy hm hmX hx1 (sq_nonneg c) hK.le hYmax.le HY HK hrad
    hC0.le hB.le (by positivity : 0 ≤ 1+P0) hC2.le hS.le hru hrv hruv
    hrvv hpu hpv hpuv Hsecond hinterp
    (scalarThird_differentiated_wave hchart (regionIIV_calculus hn hc hΛ).2 hp)
  exact ⟨Hsecond,by simpa only [mul_comm (|p.2|^((n:ℝ)-2))] using Hmixed⟩

end CriticalCollapse.RiiOwnerB
