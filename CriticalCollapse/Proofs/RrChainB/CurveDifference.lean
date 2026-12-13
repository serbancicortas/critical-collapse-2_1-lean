module

public import CriticalCollapse.Proofs.RrChainB.CurveCutoff
public import CriticalCollapse.Proofs.RrChainB.FSourcePaired
public import CriticalCollapse.Proofs.RrChainB.DC2Contract

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem Rrx294

/-- RR-64-A (D): the whole double-null and Bondi difference package
restricted to the closed matching curve, with all constants before the
source indices. The graph's reviewed second gamma loss is retained. -/
theorem rr64A_sourceCurveDifferences {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let K₀ := curveCoeffEps (Real.sqrt d) L 0
    let uA := ((2:ℝ)^(33/20:ℝ)*K₀)^(-4/7:ℝ)
    ∃ CC > 0, ∃ CB > 0, ∃ CD > 0, ∃ CE > 0, ∃ CE2 > 0, ∃ CF > 0, ∃ CG > 0,
    ∃ U > 0, ∃ e > 0, ∀ c : ℝ, c^2 = d →
      ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      ∀ u ∈ Icc uIn (uEps eps),
      let p := (u,vCurveEps c L eps u)
      p ∈ S.domainEps ∧
      (let D := S.domainEps
       let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
       let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
       let df := scalarDifference S.phi S.phiEps eps
       let dr := radiusDifference S.radius S.radiusEps
       let dl := logarithmicGammaDifference g ge eps
       let alpha := c^2*(c^2+1)
       (deltaEnergy D df (uEps eps) p ≤ CC*eps^2*S.radius p*|p.1|^(2-alpha+alpha*(1-c^2)/c^2-4*theta) ∧
         |dl p| ≤ CC*eps*|p.1|^(2-alpha-4*theta) ∧
         |partialV D dr p| ≤ CC*eps*(S.radius p)^2*|p.1/p.2|^(c^2+theta) ∧
         |partialU D dr p| ≤ CC*eps*S.radius p*|p.1| ∧
         |dr p| ≤ CC*eps*(S.radius p)^2*|p.1|)) ∧
      (let D := S.domainEps
       let f := scalarDifference S.phi S.phiEps eps
       let dr := radiusDifference S.radius S.radiusEps
       let g := fun q => S.OmegaSq q/partialV D S.radius q
       let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
       let dl := logarithmicGammaDifference g ge eps
       let a := relativeGamma g ge
       let b := relativeRadiusV D S.radius S.radiusEps
       let k := relativeRadius S.radius S.radiusEps
       let P := radiusDifferenceProduct D S.radius S.radiusEps g ge
       let alpha := c^2*(c^2+1)
       let δ := 1+alpha/(2*c^2)-alpha
       (|f p| ≤ CB*eps*S.radius p*|p.1|^(δ-2*theta) ∧
         |partialU D f p| ≤ CB*eps*|p.1|^(δ-4*theta) ∧
         |partialV D f p| ≤ CB*eps*(|p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta +
           |p.1|^(δ-4*theta)) ∧
         |partialU D (partialV D dr) p| ≤ CB*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+theta) ∧
         |partialV D (partialV D dr) p| ≤ CB*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+1+theta) ∧
         |partialV D dl p| ≤ CB*eps/|p.2| ∧
         (partialU D (partialV D (partialV D dr)) p -
           (L/2)*g p*S.radius p*(1+a p)*(1+k p)*partialV D (partialV D dr) p =
           (L/2)*(partialV D (fun q => S.OmegaSq q*S.radius q) p*P p+
             S.OmegaSq p*S.radius p*((1+b p)*(1+k p)*partialV D a p-
               (1+a p)*(1+k p)*b p*partialV D (partialV D S.radius) p/partialV D S.radius p+
               (1+a p)*(1+b p)*partialV D k p))) ∧
         |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps p| ≤
           CB*eps*theta⁻¹*(S.radius p)^2*(|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)))) ∧
      (let D := S.domainEps
       let f := scalarDifference S.phi S.phiEps eps
       let dr := radiusDifference S.radius S.radiusEps
       (|partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p| ≤
           CD*eps*theta⁻¹*S.radius p/|p.2| *|p.1/p.2|^(c^2+theta) ∧
         |partialV D (partialV D f) p| ≤
           CD*eps*theta⁻¹^2*S.radius p*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
         |partialU D (partialV D (partialV D f)) p| ≤
           CD*eps*theta⁻¹^2*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
         |partialU D (partialV D f) p| ≤
           CD*eps*theta⁻¹*S.radius p*|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) ∧
         |partialU D (partialV D (partialV D dr)) p| ≤ CD*eps*theta⁻¹*|p.1/p.2|^(c^2+1+theta) ∧
         |partialU D (partialU D dr) p| ≤ CD*eps*theta⁻¹*|p.1|)) ∧
      (let D := S.domainEps
       let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
       let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
       (|ge p-g p| ≤ CE*eps*|p.1/p.2|^(c^2+4*theta) ∧
         |partialV D (fun q => ge q-g q) p| ≤
           CE*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+4*theta))) ∧
      (let D := S.domainEps
       let g := fun q => S.OmegaSq q/partialV D S.radius q
       let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
       (|partialV D (partialV D (fun q => ge q-g q)) p| ≤
           CE2*eps*theta⁻¹^3/|p.2|^2*|p.1/p.2|^(c^2+4*theta))) ∧
      (let D := S.domainEps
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
       ((∀ i : ℕ, i ≤ 2 →
           |((partialV BE)^[i] ge) (chartE p)-((partialV B)^[i] g) (chart p)| ≤
             CF*(eps*|p.2|^(-(i : ℝ))*|p.1/p.2|^(c^2+4*theta))) ∧
         |gbe (chartE p)-gb (chart p)| ≤ CF*(eps*S.radius p*|p.1|^(1-4*theta)) ∧
         (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
           |((partialV BE)^[j] gbe) (chartE p)-((partialV B)^[j] gb) (chart p)| ≤
             CF*(eps*(S.radius p)^(2-j)*|p.1/p.2|^(c^2+(j : ℝ)-1+4*theta))) ∧
         (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
           |((partialV BE)^[j] phe) (chartE p)-(1-eps)*((partialV B)^[j] ph) (chart p)| ≤
             CF*(eps*S.radius p*|p.2|^(1-(j : ℝ))*|p.1/p.2|^(c^2+1/2+4*theta))) ∧
         |NE (chartE p)-(1-eps)*N (chart p)| ≤
           CF*(eps*|p.1|^(1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)-4*theta)) ∧
         |partialV BE NE (chartE p)-(1-eps)*partialV B N (chart p)| ≤
           CF*(eps*|p.1/p.2|^(c^2+1/2+4*theta)))) ∧
      (let D := S.domainEps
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
       (|partialV BE (partialV BE phe) (chartE p)-(1-eps)*partialV B (partialV B ph) (chart p)| ≤
           CG*eps*S.radius p/|p.2| *|p.1/p.2|^(c^2+1/2+4*theta) ∧
         |partialV BE NE (chartE p)-(1-eps)*partialV B N (chart p)| ≤
           CG*eps*|p.1/p.2|^(c^2+1/2+4*theta) ∧
         |partialV BE (partialV BE gbe) (chartE p)-partialV B (partialV B gb) (chart p)| ≤
           CG*eps*|p.1/p.2|^(c^2+1+4*theta) ∧
         |partialV BE (partialV BE ge) (chartE p)-partialV B (partialV B g) (chart p)| ≤
           CG*eps*theta⁻¹^3/|p.2|^2*|p.1/p.2|^(c^2+4*theta))) := by
  intro theta d K₀ uA
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  obtain ⟨CC,hCC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨CB,hCB,UB,hUB,eB,heB,HB⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨CD,hCD,C2,hC2,UD,hUD,eD,heD,HD⟩ := rr63Dc2_sourceContract hn hL heta
  obtain ⟨CE,hCE,UE,hUE,eE,heE,HE⟩ := rr63E_sourceContract hn hL ht
  obtain ⟨CE2,hCE2,UE2,hUE2,eE2,heE2,HE2⟩ := rr63Dc2E2_sourceContract hn hL heta
  obtain ⟨CF,hCF,UF,hUF,eF,heF,HF⟩ := rr63F_sourceBondiDifferences hn hL heta
  obtain ⟨CG,hCG,UG,hUG,eG,heG,HG⟩ := rr63Dc2Cons_sourceContract hn hL heta
  have hd : d = 1-1/(2*(n:ℝ)) := by dsimp [d]; field_simp
  have hd1 : d < 1 := by rw [hd]; linarith only [show 0 < 1/(2*(n:ℝ)) by positivity]
  have hd0 : 0 ≤ d := by
    dsimp [d]
    exact div_nonneg (by linarith only [hnR]) (by positivity)
  have hpow : 0 < 2-d*(d+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hd1) (show 0 < d+2 by linarith only [hd0])]
  obtain ⟨Us,hUs,Hs⟩ := LocRi191.improveA3_small_rpow C2 _ hC2.le hpow
  let U := min 1 (min Us (min UC (min UB (min UD (min UE (min UE2 (min UF UG)))))))
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  have heP : 0 < eP := by dsimp [eP]; positivity
  let e := min eP (min eC (min eB (min eD (min eE (min eE2 (min eF eG))))))
  refine ⟨CC,hCC,CB,hCB,CD,hCD,CE,hCE,CE2,hCE2,CF,hCF,CG,hCG,U,?_,e,?_,?_⟩
  · simp [U,lt_min_iff,hUs,hUC,hUB,hUD,hUE,hUE2,hUF,hUG]
  · simp [e,lt_min_iff,heP,heC,heB,heD,heE,heE2,heF,heG]
  intro c hc uIn hu eps he S hB hD hDataB hDataE u huCurve p
  have hU : U ≤ 1 ∧ U ≤ Us ∧ U ≤ UC ∧ U ≤ UB ∧ U ≤ UD ∧
      U ≤ UE ∧ U ≤ UE2 ∧ U ≤ UF ∧ U ≤ UG := by
    simp [U,min_le_iff]
  obtain ⟨hU1,hUabs,hUC',hUB',hUD',hUE',hUE2',hUF',hUG'⟩ := hU
  have hE : e ≤ eP ∧ e ≤ eC ∧ e ≤ eB ∧ e ≤ eD ∧ e ≤ eE ∧ e ≤ eE2 ∧ e ≤ eF ∧ e ≤ eG := by
    simp [e,min_le_iff]
  obtain ⟨heP',heC',heB',heD',heE',heE2',heF',heG'⟩ := hE
  have huU {Z : ℝ} (hZ : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg ((min_le_left _ _).trans hZ)).trans hu.1,hu.2⟩
  have heEps {Z : ℝ} (hZ : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans hZ)) (he.2.trans_le (min_le_right _ _))⟩
  have hCurveU : uIn ∈ Ico (-(min 1 uA)) 0 :=
    ⟨(neg_le_neg (min_le_min_right _ hU1)).trans hu.1,hu.2⟩
  have hp : p ∈ S.domainEps := by
    rw [hD]
    exact ((rr64A_sourceCurveCutoff hn hL).2 c hc uIn hCurveU eps
      ⟨he.1,he.2.le.trans ((min_le_left _ _).trans heP')⟩ u huCurve).1
  have huAbs : |uIn| ≤ Us := by
    rw [abs_of_neg hu.2]
    have h := (huU hUabs).1
    linarith only [h]
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) := by
    have H := Hs |uIn| ⟨abs_nonneg _,huAbs⟩
    rw [hc]
    apply (le_div_iff₀ (show 0 < 2*C2 by positivity)).2
    nlinarith only [H]
  exact ⟨hp,
    HC c hc uIn (huU hUC') eps (heEps heC') S hB hD hDataB hDataE p hp,
    HB c hc uIn (huU hUB') eps (heEps heB') S hB hD hDataB hDataE p hp,
    HD c hc uIn (huU hUD') hsmall eps (heEps heD') S hB hD hDataB hDataE p hp,
    HE c hc uIn (huU hUE') eps (heEps heE') S hB hD hDataB hDataE p hp,
    HE2 c hc uIn (huU hUE2') eps (heEps heE2') S hB hD hDataB hDataE p hp,
    HF c hc uIn (huU hUF') eps (heEps heF') S hB hD hDataB hDataE p hp,
    HG c hc uIn (huU hUG') eps (heEps heG') S hB hD hDataB hDataE p hp⟩

end CriticalCollapse.RrChainB
