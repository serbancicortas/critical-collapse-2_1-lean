module

public import CriticalCollapse.Proofs.RrChainC.StripActualA3PastBound
public import CriticalCollapse.Proofs.RrChainC.StripA3SourceCutoff
public import CriticalCollapse.Proofs.RrChainC.StripScalarSourceCutoff

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.7–2.8): the actual A3
bound absorbs every forcing row except the two parts of the leading
incoming datum. Their coefficient is independent of M1, M2 and M3.
The remainder tolerance is fixed before the small-scale cutoff, so
it may be chosen to control the downstream A4 remainder. -/
theorem strip2B_actualA3PastImprovement {n : ℕ} (hn : 4 ≤ n)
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
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ {T U W V b : ℝ}, 0 < T → T < U → U ≤ U0 →
      0 < W → V ∈ Ioc (-W) 0 → 0 ≤ b → W ≤ K*T^rho →
      ∀ {Ω r φ : ℝ × ℝ → ℝ} {gEnd : ℝ → ℝ},
        let D := Icc (-U) (-T) ×ˢ Icc (-W) V
        let gamma := fun p => Ω p/partialV D r p
        let ga := stripGammaA Λ b (-T) gEnd
        let e := fun p => Real.log (gamma p/ga p)
        IsDoubleNullSolution 2 Λ D Ω r φ →
        (∀ p ∈ D, 0 < partialV D r p) →
        (∀ v ∈ Icc (-W) V, 0 < gEnd v) →
        (∀ v ∈ Icc (-W) V, gamma (-T,v) = gEnd v) →
        (∀ t ∈ Icc (-W) V,
          (∫ s in -U..-T, |s|^a*(partialU D (stripPsi (-T) (-W) φ) (s,t))^2) ≤ M2*U^d2) →
        ((∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*
          (partialV D (stripPsi (-T) (-W) φ) (s,t))^2) ≤ M1*U^d1) →
        (∀ s ∈ Icc (-U) (-T), |partialU D φ (s,-W)| ≤ C1*|s|^(-1 : ℝ)) →
        (∀ v ∈ Icc (-W) V, |partialV D φ (-T,v)| ≤
          C2*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
        (∀ p ∈ D, gamma p ≤ C*|p.1|^(-2 : ℝ) ∧ ga p ≤ C*|p.1|^(-2 : ℝ) ∧
          |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧ |Ω p| ≤ C*|p.1|^a ∧
          |e p| ≤ 1 ∧ |e p| ≤ M3*|p.1|^z) →
        (∀ s ∈ Icc (-U) (-T), |e (s,-W)| ≤ C0*|s|^rho) →
        |e (-U,V)| ≤ (C0+(|Λ| *C/4)*C0/rho)*U^rho+delta*U^z := by
  intro x a q rho z d1 d2
  have HP := strip2B_scalarSourcePowers hn heta heta1
  change 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ q ∧ 0 ≤ rho ∧ rho ≤ a+1 ∧ 0 ≤ a+3-2*rho ∧
    0 ≤ rho+a-1 ∧ rho*(q+1) = (a+2)/2 ∧
    d1 < 2*a+2-rho ∧ d1 < 3*a+3-rho ∧ d1 < d2+a+3-rho ∧
    d1 < d1+2*a+2 ∧ d2 < (d1+d2+rho+a-1)/2 at HP
  rcases HP with ⟨_,ha1,hq,_,_,_,_,hbalance,_,_,_,_,_⟩
  have ha : 0 < a := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hx : (n : ℝ)⁻¹ ≤ 1/4 := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hnR
    dsimp [a,x]
    linarith
  have HZ := strip2B_A3SourcePowers hn heta heta1
  change 0 < rho ∧ 0 < z ∧ z < rho ∧ z < a+1 ∧ z < 2*z ∧ z < rho+a+1 ∧
    z < (d1+d2+rho+1-a)/2 ∧ z < d2/2+1 ∧ z < d1/2+rho/4 ∧ z < (a+1)/2 at HZ
  rcases HZ with ⟨hrho,hz,_,_,_,_,_,_,_,_⟩
  let H := C1+C2*(K+K^(q+1))/2
  let coeff : Fin 8 → ℝ :=
    ![0,|Λ| *C^2/(a+1),(|Λ| *C/4)*M3^2/z,(|Λ|/2)*C*K/(a+1),Real.sqrt (K*M1*M2),
      Real.sqrt ((2*C2^2)*M2/a*(K^2+K^(2*q+2))),Real.sqrt (H^2*(2*K/rho)*M1),
      2*H*C2*(K+K^(q+1))]
  obtain ⟨U0,hU0,hU01,HU0⟩ := strip2B_A3SourceCutoff hn heta heta1 coeff hdelta
  refine ⟨U0,hU0,hU01,?_⟩
  intro T U W V b hT hTU hU hW hV hb hwidth Ω r φ gEnd D gamma ga e
    hsol hrV hGp hdata hA hD hN hOut hsource hdatum
  have hUp := hT.trans_le hTU.le
  have hcut := HU0 U ⟨hUp.le,hU⟩ hUp
  have hbound := strip2B_actualA3PastBound hV hT hTU (hU.trans hU01) hW hΛ ha ha1 hb hq
    hrho hz hK hC hC0 hC1 hC2 hM1 hM2 hbalance hwidth hsol hrV hGp hdata
    hA hD hN hOut hsource hdatum
  change coeff 0*U^rho + coeff 1*U^(a+1) + coeff 2*U^(2*z) + coeff 3*U^(rho+a+1) +
    coeff 4*U^((d1+d2+rho+1-a)/2) + coeff 5*U^(d2/2+1) +
    coeff 6*U^(d1/2+rho/4) + coeff 7*U^((a+1)/2) ≤ delta*U^z at hcut
  simp only [coeff,H,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,zero_mul,zero_add] at hcut
  change |e (-U,V)| ≤ _ at hbound
  linarith only [hbound,hcut]

end CriticalCollapse.RrChainC
