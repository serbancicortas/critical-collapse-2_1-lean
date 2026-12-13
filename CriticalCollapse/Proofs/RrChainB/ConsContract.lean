module

public import CriticalCollapse.Proofs.RrChainB.ConsSourceScalar
public import CriticalCollapse.Proofs.RrChainB.ConsSourceNull
public import CriticalCollapse.Proofs.RrChainB.ConsSourceGammabar
public import CriticalCollapse.Proofs.RrChainB.ConsSourceGamma

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 Elem

/-- RR-63-DC2-CONS: the four order-two consumers on the paired
physical Bondi images, with one source-uniform constant. -/
theorem rr63Dc2Cons_sourceContract {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ U > 0, ∃ e > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radius
      let chartE := Gt36.bondiMap S.radiusEps
      let B := chart '' S.domain
      let BE := chartE '' D
      let inv := Function.invFunOn chart S.domain
      let invE := Function.invFunOn chartE D
      let ph := fun q => S.phi (inv q)
      let phe := fun q => S.phiEps (invE q)
      let gb := fun q => -2*partialU S.domain S.radius (inv q)
      let gbe := fun q => -2*partialU D S.radiusEps (invE q)
      let g := fun q => S.OmegaSq (inv q)/partialV S.domain S.radius (inv q)
      let ge := fun q => S.OmegaEpsSq (invE q)/partialV D S.radiusEps (invE q)
      let N := fun q => BondiConv2.bondiN B (gb q) ph q
      let NE := fun q => BondiConv2.bondiN BE (gbe q) phe q
      ∀ p ∈ D,
        |partialV BE (partialV BE phe) (chartE p)-(1-eps)*partialV B (partialV B ph) (chart p)| ≤
          C*eps*S.radius p/|p.2| *|p.1/p.2|^(c^2+1/2+4*theta) ∧
        |partialV BE NE (chartE p)-(1-eps)*partialV B N (chart p)| ≤
          C*eps*|p.1/p.2|^(c^2+1/2+4*theta) ∧
        |partialV BE (partialV BE gbe) (chartE p)-partialV B (partialV B gb) (chart p)| ≤
          C*eps*|p.1/p.2|^(c^2+1+4*theta) ∧
        |partialV BE (partialV BE ge) (chartE p)-partialV B (partialV B g) (chart p)| ≤
          C*eps*theta⁻¹^3/|p.2|^2*|p.1/p.2|^(c^2+4*theta) := by
  intro theta
  have ht : 0 < theta := div_pos heta.1 (by positivity)
  obtain ⟨C1,hC1,U1,hU1,e1,he1,H1⟩ := rr63Dc2Cons_sourceScalarSecond hn hL heta
  obtain ⟨C2,hC2,U2,hU2,e2,he2,H2⟩ := rr63Dc2Cons_sourceRadialNull hn hL heta
  obtain ⟨C3,hC3,U3,hU3,e3,he3,H3⟩ := rr63Dc2Cons_sourceGammabarSecond hn hL heta
  obtain ⟨C4,hC4,U4,hU4,e4,he4,H4⟩ := rr63Dc2Cons_sourceGammaSecond hn hL heta
  let C := C1+C2+C3+C4
  let U := min U1 (min U2 (min U3 U4))
  let e := min e1 (min e2 (min e3 e4))
  refine ⟨C,by dsimp [C]; positivity,U,lt_min hU1 (lt_min hU2 (lt_min hU3 hU4)),
    e,lt_min he1 (lt_min he2 (lt_min he3 he4)),?_⟩
  intro c hc uIn hu eps he S hd hdE hcB hcE D chart chartE B BE inv invE ph phe gb gbe g ge N NE p hp
  obtain ⟨hU1',hU2',hU3',hU4'⟩ : U ≤ U1 ∧ U ≤ U2 ∧ U ≤ U3 ∧ U ≤ U4 := by simp [U,min_le_iff]
  obtain ⟨he1',he2',he3',he4'⟩ : e ≤ e1 ∧ e ≤ e2 ∧ e ≤ e3 ∧ e ≤ e4 := by simp [e,min_le_iff]
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have e₁ := H1 c hc uIn (liftU hU1') eps (liftE he1') S hd hdE hcB hcE p hp
  have e₂ := H2 c hc uIn (liftU hU2') eps (liftE he2') S hd hdE hcB hcE p hp
  have e₃ := H3 c hc uIn (liftU hU3') eps (liftE he3') S hd hdE hcB hcE p hp
  have e₄ := H4 c hc uIn (liftU hU4') eps (liftE he4') S hd hdE hcB hcE p hp
  have h1 : C1 ≤ C := by dsimp [C]; linarith only [hC2,hC3,hC4]
  have h2 : C2 ≤ C := by dsimp [C]; linarith only [hC1,hC3,hC4]
  have h3 : C3 ≤ C := by dsimp [C]; linarith only [hC1,hC2,hC4]
  have h4 : C4 ≤ C := by dsimp [C]; linarith only [hC1,hC2,hC3]
  have grow {a b w : ℝ} (ha : 0 < a) (hab : a ≤ C) (h : |b| ≤ a*w) : |b| ≤ C*w := by
    have hw : 0 ≤ w := by
      by_contra! hw
      exact (lt_irrefl 0) ((abs_nonneg b).trans_lt (h.trans_lt (mul_neg_of_pos_of_neg ha hw)))
    exact h.trans (mul_le_mul_of_nonneg_right hab hw)
  refine ⟨?_,?_,?_,?_⟩
  · exact (grow (w := eps*S.radius p/|p.2| *|p.1/p.2|^(c^2+1/2+4*theta))
      hC1 h1 (e₁.trans_eq (by ring))).trans_eq (by ring)
  · exact (grow (w := eps*|p.1/p.2|^(c^2+1/2+4*theta))
      hC2 h2 (e₂.trans_eq (by ring))).trans_eq (by ring)
  · exact (grow (w := eps*|p.1/p.2|^(c^2+1+4*theta))
      hC3 h3 (e₃.trans_eq (by ring))).trans_eq (by ring)
  · exact (grow (w := eps*theta⁻¹^3/|p.2|^2*|p.1/p.2|^(c^2+4*theta))
      hC4 h4 (e₄.trans_eq (by ring))).trans_eq (by ring)

end CriticalCollapse.RrChainB
