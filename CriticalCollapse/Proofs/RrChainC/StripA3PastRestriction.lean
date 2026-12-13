module

public import CriticalCollapse.Proofs.RrChainC.StripActualA3PastImprovement
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.RrChainC.StripA3SourceCutoff
public import CriticalCollapse.Proofs.RrChainC.StripScalarSourceCutoff

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.7–2.10): the localized
A3 improvement uses the actual ambient solution partials on its closed
characteristic rectangle, including either collapsed data edge. The
source cutoff and A4 remainder tolerance precede every local scale. -/
theorem strip2B_A3PastRestriction {n : ℕ} (hn : 4 ≤ n)
    {eta Λ K C C0 C1 C2 M1 M2 M3 delta : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (hΛ : Λ ≤ 0)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hdelta : 0 < delta) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := (n : ℝ)-1
    let rho := (6*x-x^2)/4
    let z := rho-eta
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ {T U W V b : ℝ}, 0 < T → T ≤ U → U ≤ U0 →
      0 < W → V ∈ Icc (-W) 0 → 0 ≤ b → W ≤ K*T^rho →
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {gEnd : ℝ → ℝ},
        let Q := Icc (-U) (-T) ×ˢ Icc (-W) V
        let gamma := fun p => Ω p/partialV D r p
        let ga := stripGammaA Λ b (-T) gEnd
        let e := fun p => Real.log (gamma p/ga p)
        IsDoubleNullSolution 2 Λ D Ω r φ → Q ⊆ D →
        ContDiffOn ℝ 1 (stripPsi (-T) (-W) φ) D →
        (∀ p ∈ Q, 0 < partialV D r p) →
        (∀ v ∈ Icc (-W) V, 0 < gEnd v) →
        (∀ v ∈ Icc (-W) V, gamma (-T,v) = gEnd v) →
        (∀ t ∈ Icc (-W) V,
          (∫ s in -U..-T, |s|^a*(partialU D (stripPsi (-T) (-W) φ) (s,t))^2) ≤ M2*U^d2) →
        ((∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*
          (partialV D (stripPsi (-T) (-W) φ) (s,t))^2) ≤ M1*U^d1) →
        (∀ s ∈ Icc (-U) (-T), |partialU D φ (s,-W)| ≤ C1*|s|^(-1 : ℝ)) →
        (∀ v ∈ Icc (-W) V, |partialV D φ (-T,v)| ≤
          C2*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
        (∀ p ∈ Q, gamma p ≤ C*|p.1|^(-2 : ℝ) ∧ ga p ≤ C*|p.1|^(-2 : ℝ) ∧
          |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧ |Ω p| ≤ C*|p.1|^a ∧
          |e p| ≤ 1 ∧ |e p| ≤ M3*|p.1|^z) →
        (∀ s ∈ Icc (-U) (-T), |e (s,-W)| ≤ C0*|s|^rho) →
        |e (-U,V)| ≤ (C0+(|Λ| *C/4)*C0/rho)*U^rho+delta*U^z := by
  intro x a q rho z d1 d2
  obtain ⟨U0,hU0,hU01,H⟩ := strip2B_actualA3PastImprovement (M3 := M3) hn heta heta1 hΛ hK hC hC0 hC1 hC2
    hM1 hM2 hdelta
  have HZ := strip2B_A3SourcePowers hn heta heta1
  change 0 < rho ∧ 0 < z ∧ z < rho ∧ z < a+1 ∧ z < 2*z ∧ z < rho+a+1 ∧
    z < (d1+d2+rho+1-a)/2 ∧ z < d2/2+1 ∧ z < d1/2+rho/4 ∧ z < (a+1)/2 at HZ
  have hrho := HZ.1
  refine ⟨U0,hU0,hU01,?_⟩
  intro T U W V b hT hTU hU hW hV hb hwidth D Ω r φ gEnd Q gamma ga e
    hsol hQD hψ hrV hGp hdata hA hD hN hOut hsource hdatum
  have hUp := hT.trans_le hTU
  have hcoef : 0 ≤ (|Λ| *C/4)*C0/rho := by positivity
  rcases hV.1.eq_or_lt with rfl | hV'
  · have hd := hdatum (-U) ⟨le_rfl,neg_le_neg hTU⟩
    rw [abs_neg,abs_of_pos hUp] at hd
    exact hd.trans (by
      have hpow := Real.rpow_nonneg hUp.le rho
      have hrem : 0 ≤ delta*U^z := by positivity
      nlinarith only [mul_nonneg hcoef hpow,hrem])
  rcases hTU.eq_or_lt with rfl | hTU'
  · have hzero : e (-T,V) = 0 := by
      dsimp [e,ga]
      rw [hdata V ⟨hV'.le,le_rfl⟩,
        (approximateSolutionStrip_geometricData (Λ := Λ) (a := b)
          (rVEnd := fun _ => 1) (neg_neg_of_pos hT) (hGp V ⟨hV'.le,le_rfl⟩)).1,
        div_self (hGp V ⟨hV'.le,le_rfl⟩).ne',Real.log_one]
    rw [hzero,abs_zero]
    positivity
  have hQ : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Icc (neg_lt_neg hTU')).prod (uniqueDiffOn_Icc hV')
  have hsQ := Model2.isDoubleNullSolution_mono hsol hQD hQ
  have hdu {j : ℝ × ℝ → ℝ} (hj : DifferentiableOn ℝ j D) (p : ℝ × ℝ) (hp : p ∈ Q) :
      partialU Q j p = partialU D j p := Model2.partialU_subset hQD hQ hp (hj p (hQD hp))
  have hdv {j : ℝ × ℝ → ℝ} (hj : DifferentiableOn ℝ j D) (p : ℝ × ℝ) (hp : p ∈ Q) :
      partialV Q j p = partialV D j p := Model2.partialV_subset hQD hQ hp (hj p (hQD hp))
  have hφ := hsol.2.2.2.2.1.differentiableOn (by norm_num)
  have hr := hsol.2.2.2.1.differentiableOn (by norm_num)
  have hψ' := hψ.differentiableOn (by norm_num)
  have hgamma (p : ℝ × ℝ) (hp : p ∈ Q) : Ω p/partialV Q r p = gamma p := by
    dsimp only [gamma]
    rw [hdv hr p hp]
  have hF (t : ℝ) (ht : t ∈ Icc (-W) V) :
      (∫ s in -U..-T, |s|^a*(partialU Q (stripPsi (-T) (-W) φ) (s,t))^2) =
        ∫ s in -U..-T, |s|^a*(partialU D (stripPsi (-T) (-W) φ) (s,t))^2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (neg_le_neg hTU'.le)] at hs
    change |s|^a*(partialU Q (stripPsi (-T) (-W) φ) (s,t))^2 =
      |s|^a*(partialU D (stripPsi (-T) (-W) φ) (s,t))^2
    rw [hdu hψ' (s,t) (show (s,t) ∈ Q from ⟨hs,ht⟩)]
  have hG :
      (∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*
        (partialV Q (stripPsi (-T) (-W) φ) (s,t))^2) =
        ∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*
          (partialV D (stripPsi (-T) (-W) φ) (s,t))^2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (neg_le_neg hTU'.le)] at hs
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hV'.le] at ht
    change |s|^(-1 : ℝ)*(partialV Q (stripPsi (-T) (-W) φ) (s,t))^2 =
      |s|^(-1 : ℝ)*(partialV D (stripPsi (-T) (-W) φ) (s,t))^2
    rw [hdv hψ' (s,t) (show (s,t) ∈ Q from ⟨hs,ht⟩)]
  have hlocal := H hT hTU' hU hW ⟨hV',hV.2⟩ hb hwidth hsQ
    (fun p hp => by rw [hdv hr p hp]; exact hrV p hp) hGp
    (fun v hv => by
      change Ω (-T,v)/partialV Q r (-T,v) = gEnd v
      rw [hgamma (-T,v) (show (-T,v) ∈ Q from ⟨⟨neg_le_neg hTU'.le,le_rfl⟩,hv⟩)]
      exact hdata v hv)
    (fun t ht => (hF t ht).trans_le (hA t ht)) (hG.trans_le hD)
    (fun s hs => by
      rw [hdu hφ (s,-W) (show (s,-W) ∈ Q from ⟨hs,⟨le_rfl,hV'.le⟩⟩)]
      exact hN s hs)
    (fun v hv => by
      rw [hdv hφ (-T,v) (show (-T,v) ∈ Q from ⟨⟨neg_le_neg hTU'.le,le_rfl⟩,hv⟩)]
      exact hOut v hv)
    (fun p hp => by
      change Ω p/partialV Q r p ≤ C*|p.1|^(-2 : ℝ) ∧ ga p ≤ C*|p.1|^(-2 : ℝ) ∧
        |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧ |Ω p| ≤ C*|p.1|^a ∧
        |Real.log ((Ω p/partialV Q r p)/ga p)| ≤ 1 ∧
        |Real.log ((Ω p/partialV Q r p)/ga p)| ≤ M3*|p.1|^z
      rw [hgamma p hp]
      exact hsource p hp)
    (fun s hs => by
      change |Real.log ((Ω (s,-W)/partialV Q r (s,-W))/ga (s,-W))| ≤ _
      rw [hgamma (s,-W) (show (s,-W) ∈ Q from ⟨hs,⟨le_rfl,hV'.le⟩⟩)]
      exact hdatum s hs)
  change |Real.log ((Ω (-U,V)/partialV Q r (-U,V))/ga (-U,V))| ≤ _ at hlocal
  rw [hgamma (-U,V) (show (-U,V) ∈ Q from ⟨⟨le_rfl,neg_le_neg hTU'.le⟩,⟨hV'.le,le_rfl⟩⟩)] at hlocal
  exact hlocal

end CriticalCollapse.RrChainC
