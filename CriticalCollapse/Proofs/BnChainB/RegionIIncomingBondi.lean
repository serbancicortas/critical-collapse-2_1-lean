module

public import CriticalCollapse.Proofs.RiEps.BondiRestrictedClosed
public import CriticalCollapse.Proofs.RiEps.EpsilonBondi
public import CriticalCollapse.Proofs.BnChainB.IntegralJets
public import CriticalCollapse.Proofs.EpsChainB.IncomingConvergence
public import CriticalCollapse.Proofs.Gt36.BondiTopology

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function DoubleNull Elem GammaCe NCData Ri211 RiEps

/-- Graph node BN-05d ( §4). The complete RIE-BC3
source theorem supplies the initial scalar bounds on the actual closed
Region-I radial image, in the one-dimensional derivative convention
used by the retained cone datum. The image endpoints and its positive
length follow from the prescribed fields. -/
theorem bn05d_regionI_incoming_bondi {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U ∈ Ioc (0 : ℝ) (1/2),
    ∀ uIn ∈ Ico (-U) 0, ∃ C > 0,
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)),
    ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c Λ eps (uEps eps)) eps Λ,
    S.domain = regionK (c^2) (curveCoeffEps c Λ 0/4) uIn →
    S.domainEps = regionIEps uIn (uEps eps) c Λ eps →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
    let D := S.domainEps
    let r := S.radiusEps
    let f := EpsChainB.incomingBondiScalar D r S.phiEps uIn
    let J := BondiConv2.fixedUSlice (Gt36.bondiMap r '' D) uIn
    let b := vCurveEps c Λ eps uIn
    J = Icc (r (uIn,uIn)) (r (uIn,b)) ∧
    r (uIn,uIn) < r (uIn,b) ∧ ContDiffOn ℝ 3 f J ∧
    ∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin j f J ρ| ≤ C := by
  obtain ⟨U₁,hU₁,C₀,hC₀,source⟩ := rieBC3_source hn hΛ
  obtain ⟨U₂,hU₂,order⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min U₁ U₂
  refine ⟨U,⟨lt_min hU₁.1 hU₂.1,(min_le_left _ _).trans hU₁.2⟩,?_⟩
  intro uIn hu
  have hu₁ : uIn ∈ Ico (-U₁) 0 :=
    ⟨(neg_le_neg (min_le_left U₁ U₂)).trans hu.1,hu.2⟩
  have hu₂ : uIn ∈ Ico (-U₂) 0 :=
    ⟨(neg_le_neg (min_le_right U₁ U₂)).trans hu.1,hu.2⟩
  obtain ⟨C,hC,rows⟩ := source uIn hu₁
  refine ⟨C,hC,?_⟩
  intro c hc eps he S hBg hD hCentre hCentreE D r f J b
  obtain ⟨ht,hWidth,_⟩ := order c hc uIn hu₂ eps he
  have hub : uIn < b := hWidth uIn ⟨le_rfl,ht.le⟩
  obtain ⟨hc0,_⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := mul_ne_zero
    (by have hcap := he.2.trans_le (min_le_left _ _); linarith)
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hK : 0 < curveCoeffEps c Λ 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hΛ) (by norm_num)
  have hLower := epsilon_radiusLower_from_sourceData hΛ.le hK hce
    (uEps_neg he.1) S hBg hD rfl hCentre hCentreE
  have hpos : ∀ p ∈ D, 0 < partialV D r p :=
    fun p hp => (by norm_num : (0 : ℝ) < 1/2).trans_le (hLower p hp).1
  have hs := S.solutionEps
  obtain ⟨_,hSections⟩ := epsilonRegion_compact_slices uIn (uEps eps) c Λ eps
  rw [← hD] at hSections
  have hSlice : BondiConv2.fixedUSlice D uIn = Icc uIn b := by
    ext v
    change (uIn,v) ∈ S.domainEps ↔ _
    rw [hD]
    exact ⟨fun hv => ⟨hv.2.2.1,hv.2.2.2⟩,fun hv => ⟨le_rfl,ht.le,hv.1,hv.2⟩⟩
  have hMono := Gt36.gt36_slice_strictMono hSections
    (hs.2.2.2.1.differentiableOn (by norm_num)) hpos uIn
  change StrictMonoOn (fun v => r (uIn,v)) (BondiConv2.fixedUSlice D uIn) at hMono
  rw [hSlice] at hMono
  have hLine (v : ℝ) (hv : v ∈ Icc uIn b) : (uIn,v) ∈ D := by
    change v ∈ BondiConv2.fixedUSlice D uIn
    rwa [hSlice]
  have hCont : ContinuousOn (fun v => r (uIn,v)) (Icc uIn b) :=
    hs.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hLine
  have hImage : J = (fun v => r (uIn,v)) '' Icc uIn b := by
    ext ρ
    constructor
    · rintro ⟨⟨u,v⟩,hp,heq⟩
      have huEq : u = uIn := congrArg Prod.fst heq
      subst u
      have hv : v ∈ BondiConv2.fixedUSlice D uIn := hp
      exact ⟨v,hSlice ▸ hv,congrArg Prod.snd heq⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(uIn,v),hLine v hv,rfl⟩
  have hJ := hImage.trans (hCont.image_Icc_of_monotoneOn hub.le hMono.monotoneOn)
  have hRad := hMono ⟨le_rfl,hub.le⟩ ⟨hub.le,le_rfl⟩ hub
  let B := Gt36.bondiMap r '' D
  let fB := fun p => S.phiEps (invFunOn (Gt36.bondiMap r) D p)
  have hSolE := S.solutionEps
  rw [hD] at hSolE
  have hPosE := hpos
  change ∀ p ∈ S.domainEps, 0 < partialV S.domainEps r p at hPosE
  rw [hD] at hPosE
  have hReg := (epsilonBondiFields_regularity hSolE hPosE).2.2.1
  rw [← hD] at hReg
  have hRegB : ContDiffOn ℝ 3 fB B := hReg
  have hUD := bondiImage_uniqueDiffOn hs.2.1
    (hs.2.2.2.1.differentiableOn (by norm_num))
    (fun p hp => (hpos p hp).ne')
  have hUDJ : UniqueDiffOn ℝ J := hJ.symm ▸ uniqueDiffOn_Icc hRad
  have hRegJ : ContDiffOn ℝ 3 f J :=
    hRegB.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hρ => hρ)
  refine ⟨hJ,hRad,hRegJ,?_⟩
  intro j hj ρ hρ
  change |iteratedDerivWithin j (fun y => fB (uIn,y)) J ρ| ≤ C
  rw [bncdTU_slice_jet hUD hUDJ uIn (fun _ hq => hq) j
    (hRegB.of_le (by exact_mod_cast hj)) ρ hρ]
  rw [hImage] at hρ
  obtain ⟨v,hv,rfl⟩ := hρ
  obtain ⟨h0,h1,h2,h3⟩ := (rows c hc eps he S hBg hD hCentre hCentreE).2 v (hLine v hv)
  have hjcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hjcases with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end CriticalCollapse.BnChainB
