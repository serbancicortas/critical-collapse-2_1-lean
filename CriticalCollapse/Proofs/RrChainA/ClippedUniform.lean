module

public import CriticalCollapse.Proofs.RrChainA.ClippedAbsorption
public import CriticalCollapse.Proofs.Ria279.ClippedUniformConstantsSeven

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Ri211 Riabc272 Ria279

/-- R63B-3, RR-63B-STEPS L144–160: after the radius and cone-flux
coefficients have been fixed, one uniform cutoff works for all three
bootstrap improvements on the compact parameter box. -/
theorem r63b3_clippedUniform {n : ℕ} {Λ C F : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∃ Q > 0, ∃ U > 0, U ≤ 1 ∧
      ∀ d K : ℝ, (d,K) ∈ campaignParameters n Λ →
        16*C*K^(-d) ≤ Q ∧ 48*C ≤ Q ∧ 8*C ≤ Q ∧
        32*((C/d)*K^(-d)+1+2*gammaLogConstant K) ≤ Q ∧
        (∀ x : ℝ, 0 < x → x ≤ U →
          let β := (2-d*(d+1))/2
          x^β ≤ 1/4 ∧ C*(K^(-d)*x^(2-d*(d+1))) ≤ 1/64 ∧ Q*x^β ≤ 1/2) ∧
        ∀ x y r : ℝ, 0 < y → y ≤ x → x ≤ U → 0 ≤ r → r ≤ x → K*x^(d+2) ≤ y →
          let δ := (1-d)*(3+2*d)/2
          F*(r*x^(2*δ)) + Q*(r*x^(δ+2-d*(d+1)) +
            r^2*x^(δ/2)*(x/y)^(d-1/2) + r*x^(1+δ/2)*Real.sqrt (Real.log (x/y))) ≤
            (1/2)*r*x^δ := by
  obtain ⟨QE,hQE,HE⟩ := r63b3srcClipped_coefficients7 hn hΛ C hC
  let S := campaignParameters n Λ
  obtain ⟨hS,HS⟩ := riaBc_campaign_compact (by omega : 2 ≤ n) hΛ
  let P := fun p : ℝ × ℝ => 32*((C/p.1)*p.2^(-p.1)+1+2*gammaLogConstant p.2)
  have hKpow : ContinuousOn (fun p : ℝ × ℝ => p.2^(-p.1)) S :=
    continuousOn_snd.rpow continuousOn_fst.neg (fun p hp => Or.inl (HS hp).2.2.ne')
  have hPc : ContinuousOn P S := by
    intro p hp
    have hd : 0 < p.1 := by linarith only [(HS hp).1]
    have hK := (HS hp).2.2
    have hpw := hKpow p hp
    dsimp only [P,gammaLogConstant]
    fun_prop (disch := positivity)
  have hBound : ∃ QG > 0, ∀ p ∈ S, P p ≤ QG := by
    by_cases hne : S.Nonempty
    · obtain ⟨p,hp,hmax⟩ := hS.exists_isMaxOn hne hPc
      exact ⟨1+|P p|,by positivity,fun q hq => (hmax hq).trans (by linarith [le_abs_self (P p)])⟩
    · exact ⟨1,one_pos,fun p hp => (hne ⟨p,hp⟩).elim⟩
  obtain ⟨QG,hQG,HG⟩ := hBound
  let Q := max QE QG
  have hQ : 0 < Q := hQE.trans_le (le_max_left _ _)
  let W := fun p : ℝ × ℝ => 64*(C*p.2^(-p.1)+Q+1)
  let β := fun p : ℝ × ℝ => (2-p.1*(p.1+1))/2
  have hW : ContinuousOn W S := by
    exact continuousOn_const.mul (((continuousOn_const.mul hKpow).add continuousOn_const).add continuousOn_const)
  have hWp (p : ℝ × ℝ) (hp : p ∈ S) : 0 < W p := by
    have h := (HS hp).2.2
    dsimp only [W]
    positivity
  have hβ : ContinuousOn β S := by dsimp only [β]; fun_prop
  have hβp (p : ℝ × ℝ) (hp : p ∈ S) : 0 < β p := by
    have hh := HS hp
    dsimp only [β]
    nlinarith only [mul_pos (sub_pos.mpr hh.2.1) (show 0 < p.1+2 by linarith only [hh.1])]
  obtain ⟨U0,hU0,hU01,H0⟩ := r63b3srcClipped_powerCutoff8 hS hW hβ hWp hβp
  obtain ⟨U1,hU1,_,H1⟩ := r63b3_clippedA1Absorption hn hΛ hQ hF
  refine ⟨Q,hQ,min U0 U1,lt_min hU0 hU1,(min_le_left _ _).trans hU01,?_⟩
  intro d K hpar
  obtain ⟨hI,hII,hL⟩ := HE (d,K) hpar
  have hE : QE ≤ Q := le_max_left _ _
  refine ⟨hI.trans hE,hII.trans hE,hL.trans hE,(HG _ hpar).trans (le_max_right _ _),?_,?_⟩
  · intro x hx hxU b
    have hx0 := hxU.trans (min_le_left _ _)
    have hc := H0 (d,K) hpar x hx.le hx0
    have hK := (HS hpar).2.2
    have hw : 0 ≤ C*K^(-d) := mul_nonneg hC (Real.rpow_nonneg hK.le _)
    have hβ0 : 0 < b := hβp (d,K) hpar
    have hb : 2-d*(d+1) = 2*b := by dsimp only [b]; ring
    have hx1 := hx0.trans hU01
    have hpow : x^(2-d*(d+1)) ≤ x^b :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [hb,hβ0])
    have hp : 0 ≤ x^b := Real.rpow_nonneg hx.le _
    have h1 := mul_nonneg hw hp
    have h2 := mul_nonneg hQ.le hp
    change 64*(C*K^(-d)+Q+1)*x^b ≤ 1 at hc
    have h3 := mul_le_mul_of_nonneg_left hpow hw
    exact ⟨by nlinarith only [hc,h1,h2],
      by nlinarith only [hc,h2,hp,h3],by nlinarith only [hc,h1,hp]⟩
  · intro x y r hy hyx hxU hr hrx hcurve
    exact H1 d K x y r hpar hy hyx (hxU.trans (min_le_right _ _)) hr hrx hcurve

end CriticalCollapse.RrChainA
