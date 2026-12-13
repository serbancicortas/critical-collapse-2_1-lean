module

public import CriticalCollapse.Proofs.RiEps.GammaIncomingOnSource
public import CriticalCollapse.Proofs.RiEps.BackgroundDmissCampaign

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211 Rrx294

/-- Graph node RIE-DU (RIEOPEN-CLOSE §§4.1–4.3): both background
D-MISS rows and all four differences on the prescribed Region I
solutions. The difference threshold enforces the I2 absorption
inequality and shares a uniform coefficient with the background. -/
theorem rieDU_source {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ uBG ∈ Ioc (0:ℝ) 1, ∃ uD ∈ Ioc (0:ℝ) uBG,
      ∃ e ∈ Ioc (0:ℝ) (1/16),
      (∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
        ∀ uIn ∈ Ico (-uBG) (0:ℝ),
        ∀ O r phi : ℝ × ℝ → ℝ,
        let D := regionK (c^2) ((4:ℝ)^(zC c-1)*|L|^(1/c^2)) uIn
        IsDoubleNullSolution 3 L D O r phi →
        HasCenterData D (phiCenterLog c) O r phi →
        let f := fun q => phi q-GarfExact.phi c q
        ∀ p ∈ D,
          |partialU D (partialU D f) p| ≤ C/|p.1|^2*|p.1/p.2|^(1/2:ℝ) ∧
          |partialU D (partialU D (partialV D f)) p| ≤
            C/|p.1|^2/|p.2| *|p.1/p.2|^(1/2:ℝ)) ∧
      (∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uD) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun q => S.OmegaSq q / partialV S.domain S.radius q
      let ge := fun q => S.OmegaEpsSq q / partialV D S.radiusEps q
      ∀ p ∈ D,
        |partialU D (partialU D (scalarDifference S.phi S.phiEps eps)) p| ≤
          C*eps*theta⁻¹/|p.1|^2*|p.1/p.2|^((1/2:ℝ)+theta) ∧
        |partialU D (fun q => ge q-g q) p| ≤
          C*eps*theta⁻¹/|p.1| *|p.1/p.2|^(c^2+4*theta) ∧
        |partialU D (partialV D (fun q => ge q-g q)) p| ≤
          C*eps*theta⁻¹^2/(|p.1| *|p.2|)*|p.1/p.2|^(c^2+4*theta) ∧
        |partialU D (partialU D (fun q => ge q-g q)) p| ≤
          C*eps*theta⁻¹^2/|p.1|^2*|p.1/p.2|^(c^2+4*theta)) := by
  intro theta
  obtain ⟨uBG,huBG,B,hB,HB⟩ := background_tilde_highU_campaign hn hL
  obtain ⟨J,hJ,TJ,hTJ,UJ,hUJ,eJ,heJ,HJ⟩ := rieDU_secondScalar_onSource hn hL heta
  obtain ⟨G,hG,TG,hTG,UG,hUG,eG,heG,HG⟩ := rieDU_gamma_onSource hn hL heta
  let C := B+J+G
  let T := max TJ TG
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let d := 2-x*(x+1)
  let A := (1/(2*T))^(d⁻¹)
  let uD := min uBG (min UJ (min UG A))
  let e := min eJ eG
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  have hx1 : x < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hd : 0 < d := by
    dsimp only [d]
    nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0 < x+2 by positivity)]
  have hT : 0 < T := hTJ.trans_le (le_max_left _ _)
  have hA : 0 < A := by dsimp [A]; positivity
  have htheta : 0 < theta := div_pos heta.1 (by positivity)
  have hBC : B ≤ C := by dsimp [C]; linarith only [hJ,hG]
  have hJC : J ≤ C := by dsimp [C]; linarith only [hB,hG]
  have hGC : G ≤ C := by dsimp [C]; linarith only [hB,hJ]
  refine ⟨C,by dsimp [C]; positivity,uBG,huBG,uD,
    ⟨lt_min huBG.1 (lt_min hUJ (lt_min hUG hA)),min_le_left _ _⟩,
    e,⟨lt_min heJ.1 heG.1,(min_le_left _ _).trans heJ.2⟩,?_,?_⟩
  · intro c hc uIn hu O r phi D hsol hdata f p hp
    have hcut : |uIn| ≤ uBG := by rw [abs_of_neg hu.2]; linarith only [hu.1]
    obtain ⟨h1,h2⟩ := HB c hc uIn hu.2 hcut O r phi hsol hdata p hp
    exact ⟨h1.trans (by gcongr),h2.trans (by gcongr)⟩
  · intro c hc uIn hu eps he S hDB hDE hdB hdE D gb ge p hp
    have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*T) := by
      have hcut : |uIn| ≤ A := by
        rw [abs_of_neg hu.2]
        linarith only [hu.1,show uD ≤ A by simp only [uD,min_le_iff,le_refl,or_true,true_or]]
      rw [hc]
      change |uIn|^d ≤ _
      calc
        _ ≤ A^d := Real.rpow_le_rpow (abs_nonneg _) hcut hd.le
        _ = _ := by
          dsimp only [A]
          rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ hd.ne',Real.rpow_one]
    have liftU {Z : ℝ} (h : uD ≤ Z) : uIn ∈ Ico (-Z) 0 :=
      ⟨(neg_le_neg h).trans hu.1,hu.2⟩
    have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
      ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
    have liftT {Z : ℝ} (hZ : 0 < Z) (h : Z ≤ T) :
        |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*Z) :=
      hsmall.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
    have hj := HJ c hc uIn (liftU (by simp only [uD,min_le_iff,le_refl,or_true,true_or]))
      (liftT hTJ (le_max_left _ _)) eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE p hp
    obtain ⟨h1,h2,h3⟩ := HG c hc uIn
      (liftU (by simp only [uD,min_le_iff,le_refl,or_true,true_or]))
      (liftT hTG (le_max_right _ _)) eps (liftE (min_le_right _ _)) S hDB hDE hdB hdE p hp
    have he0 : 0 ≤ eps := he.1.le
    exact ⟨hj.trans (by gcongr),h1.trans (by gcongr),h2.trans (by gcongr),h3.trans (by gcongr)⟩

/-- Graph node RIE-OPEN-OMITTED-U-DERIVATIVES (RIEOPEN-CLOSE §1.4):
the complete omitted-derivative result follows from Theorem D. -/
theorem rieOpenOmittedUDerivatives_source {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ uBG ∈ Ioc (0:ℝ) 1, ∃ uD ∈ Ioc (0:ℝ) uBG,
      ∃ e ∈ Ioc (0:ℝ) (1/16),
      (∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
        ∀ uIn ∈ Ico (-uBG) (0:ℝ),
        ∀ O r phi : ℝ × ℝ → ℝ,
        let D := regionK (c^2) ((4:ℝ)^(zC c-1)*|L|^(1/c^2)) uIn
        IsDoubleNullSolution 3 L D O r phi →
        HasCenterData D (phiCenterLog c) O r phi →
        let f := fun q => phi q-GarfExact.phi c q
        ∀ p ∈ D,
          |partialU D (partialU D f) p| ≤ C/|p.1|^2*|p.1/p.2|^(1/2:ℝ) ∧
          |partialU D (partialU D (partialV D f)) p| ≤
            C/|p.1|^2/|p.2| *|p.1/p.2|^(1/2:ℝ)) ∧
      (∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uD) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun q => S.OmegaSq q / partialV S.domain S.radius q
      let ge := fun q => S.OmegaEpsSq q / partialV D S.radiusEps q
      ∀ p ∈ D,
        |partialU D (partialU D (scalarDifference S.phi S.phiEps eps)) p| ≤
          C*eps*theta⁻¹/|p.1|^2*|p.1/p.2|^((1/2:ℝ)+theta) ∧
        |partialU D (fun q => ge q-g q) p| ≤
          C*eps*theta⁻¹/|p.1| *|p.1/p.2|^(c^2+4*theta) ∧
        |partialU D (partialV D (fun q => ge q-g q)) p| ≤
          C*eps*theta⁻¹^2/(|p.1| *|p.2|)*|p.1/p.2|^(c^2+4*theta) ∧
        |partialU D (partialU D (fun q => ge q-g q)) p| ≤
          C*eps*theta⁻¹^2/|p.1|^2*|p.1/p.2|^(c^2+4*theta)) :=
  rieDU_source hn hL heta

end CriticalCollapse.RiEps
