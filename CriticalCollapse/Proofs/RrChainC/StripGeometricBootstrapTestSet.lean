module

public import CriticalCollapse.Proofs.RrChainC.StripA3BootstrapTestSet
public import CriticalCollapse.Proofs.RrChainC.StripA4Past

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.7–2.10): choose the A3
remainder before the bootstrap constants, then improve A3 and derive
A4 on every incoming segment of a backward-past test set in the ambient solution domain.
The A4 coefficient is independent of all bootstrap constants. Both
bounds use the same actual ambient partials and include both edges;
no derivative of the test set is introduced.
Source data, Z0 coefficients and the continuation application remain
separate obligations of the complete graph node. -/
theorem strip2B_geometricBootstrapTestSet {n : ℕ} (hn : 4 ≤ n)
    {eta Λ K C C0 CI CO : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (hΛ : Λ ≤ 0)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hCI : 0 ≤ CI) (hCO : 0 ≤ CO) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := (n : ℝ)-1
    let rho := (6*x-x^2)/4
    let z := rho-eta
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    let L := C0+(|Λ| *C/4)*C0/rho
    let B4 := (|Λ|/2)*(2*C^2/(a+1)+C*L/rho)+1
    ∃ R > 0, ∀ {M1 M2 M3 : ℝ}, 0 ≤ M1 → 0 ≤ M2 → 0 < M3 →
      ∃ U0 > 0, U0 ≤ 1 ∧ ∀ {T uIn W b : ℝ},
        0 < T → -U0 ≤ uIn → 0 < W → 0 ≤ b → W ≤ K*T^rho →
        ∀ {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {gEnd rVEnd : ℝ → ℝ},
          let ψ := stripPsi (-T) (-W) φ
          let f := partialU D ψ
          let g := partialV D ψ
          let gamma := fun p => Ω p/partialV D r p
          let ga := stripGammaA Λ b (-T) gEnd
          let e := fun p => Real.log (gamma p/ga p)
          IsDoubleNullSolution 2 Λ D Ω r φ → S ⊆ D → S ⊆ strip2 uIn (-T) (-W) →
          (∀ p ∈ S, Icc p.1 (-T) ×ˢ Icc (-W) p.2 ⊆ S) →
          ContDiffOn ℝ 1 ψ D →
          (∀ p ∈ S, 0 < partialV D r p) →
          (∀ v ∈ Icc (-W) 0, 0 < gEnd v ∧ 0 < rVEnd v) →
          (∀ v, (-T,v) ∈ S → gamma (-T,v) = gEnd v ∧ partialV D r (-T,v) = rVEnd v) →
          (∀ s, (s,-W) ∈ S → |partialU D φ (s,-W)| ≤ CI*|s|^(-1 : ℝ)) →
          (∀ v, (-T,v) ∈ S → |partialV D φ (-T,v)| ≤ CO*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
          (∀ p ∈ S, gamma p ≤ C*|p.1|^(-2 : ℝ) ∧ ga p ≤ C*|p.1|^(-2 : ℝ) ∧
            |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧ |Ω p| ≤ C*|p.1|^a ∧
            |e p| ≤ 1/2 ∧ |e p| ≤ M3*|p.1|^z) →
          (∀ s, (s,-W) ∈ S → |e (s,-W)| ≤ C0*|s|^rho) →
          (∀ p ∈ S,
            ((∫ t in -W..p.2, g (p.1,t)^2) +
              (∫ s in p.1..-T, ∫ t in -W..p.2, |s|⁻¹ * g (s,t)^2) ≤ M1*|p.1|^d1) ∧
            ((∫ s in p.1..-T, |s|^a*f (s,p.2)^2) ≤ M2*|p.1|^d2)) →
          ∀ p ∈ S,
            |e p| ≤ L*|p.1|^rho+R*|p.1|^z ∧ |e p| ≤ (M3/2)*|p.1|^z ∧
            |Real.log (partialV D r p / stripDvRA Λ b (-T) gEnd rVEnd p)| ≤ B4*|p.1|^z := by
  intro x a q rho z d1 d2 L B4
  have HP := strip2B_scalarSourcePowers hn heta heta1
  change 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ q ∧ 0 ≤ rho ∧ rho ≤ a+1 ∧ 0 ≤ a+3-2*rho ∧
    0 ≤ rho+a-1 ∧ rho*(q+1) = (a+2)/2 ∧
    d1 < 2*a+2-rho ∧ d1 < 3*a+3-rho ∧ d1 < d2+a+3-rho ∧
    d1 < d1+2*a+2 ∧ d2 < (d1+d2+rho+a-1)/2 at HP
  have HZ := strip2B_A3SourcePowers hn heta heta1
  change 0 < rho ∧ 0 < z ∧ z < rho ∧ z < a+1 ∧ z < 2*z ∧ z < rho+a+1 ∧
    z < (d1+d2+rho+1-a)/2 ∧ z < d2/2+1 ∧ z < d1/2+rho/4 ∧ z < (a+1)/2 at HZ
  have hrho : 0 < rho := HZ.1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨R,hR,H4⟩ := strip2B_A4PastImprovement hΛ HP.1 HZ.2.1 HZ.2.2.1.le HZ.2.2.2.1.le
    hC hL (show (0 : ℝ) < 1 by norm_num)
  refine ⟨R,hR,?_⟩
  intro M1 M2 M3 hM1 hM2 hM3
  obtain ⟨U0,hU0,hU01,H3⟩ := strip2B_A3BootstrapTestSet hn heta heta1 hΛ hK hC hC0 hCI hCO hM1 hM2 hM3 hR
  refine ⟨U0,hU0,hU01,?_⟩
  intro T uIn W b hT huIn hW hb hwidth D S Ω r φ gEnd rVEnd ψ f g gamma ga e
    hsol hSD hS hpast hψ hrV hGp hdata hN hOut hsource hdatum hboot
  have h3 := H3 hT huIn hW hb hwidth hsol hSD hS hpast hψ hrV
    (fun v hv => (hGp v hv).1) (fun v hv => (hdata v hv).1) hN hOut
    (fun p hp => by
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hsource p hp
      exact ⟨h1,h2,h3,h4,by linarith,h6⟩) hdatum hboot
  intro p hp
  have hsp := hS hp
  have ht := neg_neg_of_pos hT
  have hu1 : -1 ≤ p.1 := by linarith [hsp.1]
  have hmap (s : ℝ) (hs : s ∈ Icc p.1 (-T)) : (s,p.2) ∈ D :=
    hSD (hpast p hp ⟨hs,⟨hsp.2.2.1,le_rfl⟩⟩)
  have htest (s : ℝ) (hs : s ∈ Icc p.1 (-T)) : (s,p.2) ∈ S :=
    hpast p hp ⟨hs,⟨hsp.2.2.1,le_rfl⟩⟩
  have hout : (-T,p.2) ∈ S := htest (-T) ⟨hsp.2.1,le_rfl⟩
  have h4 := H4 hsol hb hu1 hsp.2.1 ht hmap
    (fun s hs => hrV (s,p.2) (htest s hs)) (hGp p.2 hsp.2.2).1 (hGp p.2 hsp.2.2).2
    (hdata p.2 hout).2 (fun s hs => by
      obtain ⟨_,hga,hr,_,he,_⟩ := hsource (s,p.2) (htest s hs)
      exact ⟨he,hga,hr,(h3 (s,p.2) (htest s hs)).1⟩)
  exact ⟨(h3 p hp).1,(h3 p hp).2,h4⟩

end CriticalCollapse.RrChainC
