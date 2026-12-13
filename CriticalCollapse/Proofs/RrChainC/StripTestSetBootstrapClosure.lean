module

public import CriticalCollapse.Proofs.RrChainC.ZeroOrderPastTestSet
public import CriticalCollapse.Proofs.RrChainC.StripScalarBootstrapTestSet
public import CriticalCollapse.Proofs.RrChainC.StripGeometricBootstrapTestSet

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.3–2.10, analytic BS2):
choose the zeroth-order coefficient first, then the M-independent A4
coefficient and a common bootstrap constant, and finally one cone cutoff.
All four bootstrap inequalities improve on every available backward-past
test set inside the ambient solution domain. Zeroth-order bounds and the radius lower bound are
proved internally from the two logarithmic bootstrap errors and incoming
radius data. No unique derivatives or solution are assumed on the test set.
Full source-data and chart suppliers and the mixed existence
application are still required for the graph node. -/
theorem strip2B_testSetBootstrapClosure {n : ℕ} (hn : 4 ≤ n)
    {eta Λ K A B C0 CI CO : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (hΛ : Λ ≤ 0)
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hC0 : 0 ≤ C0) (hCI : 0 ≤ CI) (hCO : 0 ≤ CO) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := (n : ℝ)-1
    let rho := (6*x-x^2)/4
    let z := rho-eta
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    ∃ C ≥ (1 : ℝ), ∃ M > 0, ∃ U0 > 0, U0 ≤ 1 ∧
      ∀ {T uIn W b : ℝ}, 0 < T → -U0 ≤ uIn → 0 < W → W ≤ 1 → 0 ≤ b →
      W ≤ K*T^rho → W^(2*q+2) ≤ B*T^(a+2) →
      ∀ {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {gEnd rVEnd : ℝ → ℝ},
        let ψ := stripPsi (-T) (-W) φ
        let f := partialU D ψ
        let g := partialV D ψ
        let gamma := fun p => Ω p/partialV D r p
        let ga := stripGammaA Λ b (-T) gEnd
        let va := stripDvRA Λ b (-T) gEnd rVEnd
        let e := fun p => Real.log (gamma p/ga p)
        let ev := fun p => Real.log (partialV D r p/va p)
        IsDoubleNullSolution 2 Λ D Ω r φ → S ⊆ D → S ⊆ strip2 uIn (-T) (-W) →
        (∀ p ∈ S, Icc p.1 (-T) ×ˢ Icc (-W) p.2 ⊆ S) →
        ContDiffOn ℝ 1 ψ D →
        S ⊆ closure (interior D) →
        (∀ p ∈ S, 0 < partialV D r p) →
        (∀ v ∈ Icc (-W) 0, 0 < gEnd v ∧ 0 < rVEnd v) →
        (∀ v, (-T,v) ∈ S → gamma (-T,v) = gEnd v ∧ partialV D r (-T,v) = rVEnd v) →
        (∀ s, (s,-W) ∈ S → |partialU D φ (s,-W)| ≤ CI*|s|^(-1 : ℝ)) →
        (∀ v, (-T,v) ∈ S → |partialV D φ (-T,v)| ≤ CO*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
        (∀ p ∈ S,
          (|p.1|^(a+2)+|p.2|^(2*q+1))/A ≤ va p ∧ va p ≤ A*(|p.1|^(a+2)+|p.2|^(2*q+1)) ∧
          |p.1|^a/(A*(|p.1|^(a+2)+|p.2|^(2*q+1))) ≤ ga p ∧
          ga p ≤ A*|p.1|^a/(|p.1|^(a+2)+|p.2|^(2*q+1))) →
        (∀ s, (s,-W) ∈ S → |r (s,-W)-|s|/2| ≤ A*|s|^(a+2) ∧
          |partialU D r (s,-W)+1/2| ≤ A*|s|^2) →
        (∀ s, (s,-W) ∈ S → |e (s,-W)| ≤ C0*|s|^rho) →
        (∀ p ∈ S,
          ((∫ t in -W..p.2, g (p.1,t)^2) +
            (∫ s in p.1..-T, ∫ t in -W..p.2, |s|⁻¹ * g (s,t)^2) ≤ M*|p.1|^d1) ∧
          ((∫ s in p.1..-T, |s|^a*f (s,p.2)^2) ≤ M*|p.1|^d2) ∧
          |e p| ≤ M*|p.1|^z ∧ |ev p| ≤ M*|p.1|^z) →
        ∀ p ∈ S,
          ((∫ t in -W..p.2, g (p.1,t)^2) +
            (∫ s in p.1..-T, ∫ t in -W..p.2, |s|⁻¹ * g (s,t)^2) ≤ (M/2)*|p.1|^d1) ∧
          ((∫ s in p.1..-T, |s|^a*f (s,p.2)^2) ≤ (M/2)*|p.1|^d2) ∧
          |e p| ≤ (M/2)*|p.1|^z ∧ |ev p| ≤ (M/2)*|p.1|^z ∧
          |p.1|/4 ≤ r p ∧ |Ω p| ≤ C*|p.1|^a := by
  intro x a q rho z d1 d2
  have HP := strip2B_scalarSourcePowers hn heta heta1
  change 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ q ∧ 0 ≤ rho ∧ rho ≤ a+1 ∧ 0 ≤ a+3-2*rho ∧
    0 ≤ rho+a-1 ∧ rho*(q+1) = (a+2)/2 ∧
    d1 < 2*a+2-rho ∧ d1 < 3*a+3-rho ∧ d1 < d2+a+3-rho ∧
    d1 < d1+2*a+2 ∧ d2 < (d1+d2+rho+a-1)/2 at HP
  have HZ := strip2B_A3SourcePowers hn heta heta1
  change 0 < rho ∧ 0 < z ∧ z < rho ∧ z < a+1 ∧ z < 2*z ∧ z < rho+a+1 ∧
    z < (d1+d2+rho+1-a)/2 ∧ z < d2/2+1 ∧ z < d1/2+rho/4 ∧ z < (a+1)/2 at HZ
  obtain ⟨C,hC,UZ,hUZ,hUZ1,Hcoeff⟩ := strip2Z0_pastTestSet (Λ := Λ) HP.1 HP.2.1
    (show 0 ≤ 2*q+1 by linarith [HP.2.2.1]) hA hB
  have hC0' : 0 ≤ C := zero_le_one.trans hC
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let L := C0+(|Λ| *C/4)*C0/rho
  let B4 := (|Λ|/2)*(2*C^2/(a+1)+C*L/rho)+1
  obtain ⟨R,hR,HG⟩ := strip2B_geometricBootstrapTestSet hn heta heta1 hΛ hK0 hC0' hC0 hCI hCO
  let M := 2*(|B4|+1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hB4M : B4 ≤ M/2 := by dsimp [M]; linarith [le_abs_self B4]
  obtain ⟨UG,hUG,hUG1,Hgeom⟩ := HG hM.le hM.le hM
  obtain ⟨US,hUS,hUS1,Hscalar⟩ := strip2B_scalarBootstrapTestSet (Λ := Λ) hn heta heta1
    hK hC0' hCI hCO hM hM
  obtain ⟨UL,hUL,hUL1,Hlog⟩ := strip2B_uniformRemainders (fun _ : Unit => M)
    (fun _ => z) (fun _ => HZ.2.1) (by norm_num : (0 : ℝ) < 1/2)
  let U0 := min UZ (min UG (min US UL))
  have hU0 : 0 < U0 := lt_min hUZ (lt_min hUG (lt_min hUS hUL))
  have hUZ' : U0 ≤ UZ := min_le_left _ _
  have hUG' : U0 ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have hUS' : U0 ≤ US := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUL' : U0 ≤ UL := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨C,hC,M,hM,U0,hU0,hUZ'.trans hUZ1,?_⟩
  intro T uIn W b hT huIn hW hW1 hb hwidth hWP D S Ω r φ gEnd rVEnd ψ f g gamma ga va e ev
    hsol hSD hS hpast hψ hcl hrV hGp hdata hN hOut happrox hdatum hEdatum hboot
  have hhalf (p : ℝ × ℝ) (hp : p ∈ S) : |e p| ≤ 1/2 ∧ |ev p| ≤ 1/2 := by
    have hs := hS hp
    have hp0 := hs.2.1.trans_lt (neg_neg_of_pos hT)
    have hU : |p.1| ≤ UL := by rw [abs_of_neg hp0]; linarith only [huIn,hs.1,hUL']
    have hh := Hlog |p.1| ⟨abs_nonneg _,hU⟩ ()
    exact ⟨(hboot p hp).2.2.1.trans hh,(hboot p hp).2.2.2.trans hh⟩
  have hc := Hcoeff hT (by linarith only [huIn,hUZ']) hW hW1
    (by simpa only [show 2*q+1+1 = 2*q+2 by ring] using hWP) hsol hSD hS hpast hcl hrV happrox hhalf hdatum
  have hb12 := fun p hp => And.intro (hboot p hp).1 (hboot p hp).2.1
  have hs := Hscalar hT (by linarith only [huIn,hUS']) hW hwidth hsol hSD hS hpast hψ hN hOut
    (fun p hp => by
      obtain ⟨_,hv,_,_,_,_,hr,herr,hu,_,_⟩ := hc p hp
      rw [abs_of_pos (hrV p hp)]
      exact ⟨hr,herr,hu,hv⟩) hb12
  have hg := Hgeom hT (by linarith only [huIn,hUG']) hW hb hwidth hsol hSD hS hpast hψ hrV hGp hdata hN hOut
    (fun p hp => by
      obtain ⟨_,_,_,_,_,ho,_,herr,_,hgamma,hga⟩ := hc p hp
      exact ⟨hgamma,hga,herr,ho,(hhalf p hp).1,(hboot p hp).2.2.1⟩)
    hEdatum hb12
  intro p hp
  refine ⟨(hs p hp).1,(hs p hp).2,(hg p hp).2.1,?_,(hc p hp).2.2.2.2.2.2.1,(hc p hp).2.2.2.2.2.1⟩
  exact (hg p hp).2.2.trans (mul_le_mul_of_nonneg_right hB4M (by positivity))

end CriticalCollapse.RrChainC
