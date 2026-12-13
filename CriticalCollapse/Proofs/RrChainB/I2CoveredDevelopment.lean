module

public import CriticalCollapse.Proofs.RrChainB.I2UniformContract
public import CriticalCollapse.Proofs.Gcc258.Data
public import CriticalCollapse.Proofs.Riasm275.MetricCentreLimits
public import CriticalCollapse.Proofs.Ria279.ClippedEpsDomainSeven
public import CriticalCollapse.Proofs.Ria279.UniformRootSeven
public import CriticalCollapse.Proofs.P52gData.StripTriangle
public import CriticalCollapse.Proofs.Rm267.RootM

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-DC2-I2 (RR-63D-C2 §2.4): the exact clipped Region I domain
has unique within-domain derivatives, including both ends of its cone.
The open interior follows from strict separation at the seam alone. -/
theorem rr63Dc2I2_regionUniqueDiff {uIn a c L eps : ℝ}
    (hu : uIn < a) (ha : a < 0) (hL : L < 0) (hc : cEps c eps ≠ 0)
    (hab : a < vCurveEps c L eps a) :
    UniqueDiffOn ℝ (regionIEps uIn a c L eps) := by
  let F := vCurveEps c L eps
  let K := curveCoeffEps c L eps
  let d := (cEps c eps)^2
  have hK : 0 < K := RrChainA.rrP_curveCoefficient_pos hL
  have hF : F = fun u => -(K*|u|^(d+2)) :=
    funext (RrChainA.rrP_curveFormula hc)
  have hcont : Continuous F := by
    rw [hF]
    exact (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (show 0 ≤ d+2 by dsimp [d]; positivity)))).neg
  have hregion : regionIEps uIn a c L eps = regionK d K uIn ∩ {p | p.1 ≤ a} := by
    ext p
    change (uIn ≤ p.1 ∧ p.1 ≤ a ∧ p.1 ≤ p.2 ∧ p.2 ≤ F p.1) ↔
      (uIn ≤ p.1 ∧ p.1 < 0 ∧ p.1 ≤ p.2 ∧ p.2 ≤ -(K*|p.1|^(d+2))) ∧ p.1 ≤ a
    rw [hF]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.trans_lt ha,h.2.2.1,h.2.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2.2.1,h.1.2.2.2⟩⟩
  have hconv : Convex ℝ (regionIEps uIn a c L eps) := by
    rw [hregion]
    exact (Riasm275.MetricBridge.convex_region (sq_nonneg _) hK.le).inter
      (convex_halfSpace_le ⟨fun _ _ => rfl,fun _ _ => rfl⟩ a)
  obtain ⟨v,hav,hv⟩ := exists_between hab
  have hopen : IsOpen {u : ℝ | v < F u} := isOpen_lt continuous_const hcont
  obtain ⟨s,hs,hsV⟩ := Metric.isOpen_iff.mp hopen a hv
  let t := min (s/2) ((a-uIn)/2)
  have ht : 0 < t := lt_min (by linarith only [hs]) (by linarith only [hu])
  have ht₁ : t ≤ s/2 := min_le_left _ _
  have ht₂ : t ≤ (a-uIn)/2 := min_le_right _ _
  have hvF : v < F (a-t) := hsV (show a-t ∈ Metric.ball a s by
    rw [Metric.mem_ball,Real.dist_eq]
    have he : a-t-a = -t := by ring
    rw [he,abs_neg,abs_of_pos ht]
    linarith only [ht₁,hs])
  let O : Set (ℝ × ℝ) := {p | uIn < p.1 ∧ p.1 < a ∧ p.1 < p.2 ∧ p.2 < F p.1}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd (hcont.comp continuous_fst))))
  have hsub : O ⊆ regionIEps uIn a c L eps :=
    fun _ hp => ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.le⟩
  have hp : (a-t,v) ∈ O :=
    ⟨by linarith only [hu,ht₂],sub_lt_self _ ht,(sub_lt_self _ ht).trans hav,hvF⟩
  exact uniqueDiffOn_convex hconv ⟨_,hO.subset_interior_iff.mpr hsub hp⟩

/-- RR-63-DC2-I2 and the Region I continuation step (RR-63B-STEPS
L129,L161–165): the exact clipped region is a compact backward-past
test set in the original mixed chart, even when its outgoing edge
ends strictly before the end of the prescribed cone. -/
theorem rr63Dc2I2_regionCompactPast {uIn a c L eps X : ℝ}
    (ha : a < 0) (hb : vCurveEps c L eps a ≤ X) :
    IsCompact (regionIEps uIn a c L eps) ∧
      Geom.IsBPast (Geom.kM uIn a X) (regionIEps uIn a c L eps) := by
  let D := regionIEps uIn a c L eps
  let F := vCurveEps c L eps
  have hExp : 0 ≤ 1+alphaEps c eps/(cEps c eps)^2 := by
    unfold alphaEps
    positivity
  have hcoef : 0 ≤ Real.rpow 4 (zEps c eps)*Real.rpow |L| (1/(cEps c eps)^2) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hF : Continuous F := by
    unfold F vCurveEps
    exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hExp))
  have hsub : D ⊆ Geom.kM uIn a X := by
    intro p hp
    have hpa : |a| ≤ |p.1| := by
      rw [abs_of_neg ha,abs_of_neg (hp.2.1.trans_lt ha)]
      exact neg_le_neg hp.2.1
    have htop := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg a) hpa hExp) hcoef
    have hle : F p.1 ≤ F a := by
      dsimp only [F,vCurveEps]
      nlinarith only [htop]
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hle.trans hb)⟩
  have heq : D = Geom.kM uIn a X ∩ {p | p.2 ≤ F p.1} :=
    Subset.antisymm (fun _ hp => ⟨hsub hp,hp.2.2.2⟩)
      (fun _ hp => ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2⟩)
  refine ⟨?_,hsub,?_⟩
  · change IsCompact D
    rw [heq]
    exact (Geom.isCompact_kM _ _ _).inter_right (isClosed_le continuous_snd (hF.comp continuous_fst))
  · intro p hp q hq hqp
    exact Ria279.r63b3srcClipped_epsContainment7 ha hp
      ⟨hqp.1,le_min hq.2.2.1 hq.2.1,hqp.2⟩

/-- Region I continuation for RR-63-DC2-I2: positive outgoing
radius derivative on the prescribed cone propagates to the covered
backward-past points. Integration from the regular centre supplies a
quantitative radius lower bound even before full coverage is known. -/
theorem rr63Dc2I2_mixedRadiusLower {uIn a c L eps X : ℝ} {F : ℝ → ℝ}
    {Od rd fd : ℝ × ℝ → ℝ} (hL : L ≤ 0) (ha : a < 0)
    (hbX : vCurveEps c L eps a ≤ X)
    (m : LocRi191.BackwardDevelopment 3 L (Geom.kM uIn a X) (Geom.dataM uIn a X)
      centerLine F Od rd fd)
    (hcone : ∀ v ∈ Icc a (vCurveEps c L eps a), 1/2 ≤ partialV m.domain m.radius (a,v)) :
    ∀ p ∈ m.domain ∩ regionIEps uIn a c L eps,
      1/2 ≤ partialV m.domain m.radius p ∧ (p.2-p.1)/2 ≤ m.radius p := by
  obtain ⟨_,hPast⟩ := rr63Dc2I2_regionCompactPast ha hbX
  have hr0 (p : ℝ × ℝ) (hp : p ∈ m.domain) : 0 ≤ m.radius p := by
    by_cases hctr : p ∈ centerLine
    · rw [(m.centre p ⟨hp,hctr⟩).1]
    · exact (m.positive p hp hctr).le
  have hV (p : ℝ × ℝ) (hp : p ∈ m.domain ∩ regionIEps uIn a c L eps) :
      1/2 ≤ partialV m.domain m.radius p := by
    let e := min p.2 a
    have he : p.1 ≤ e := le_min hp.2.2.2.1 hp.2.2.1
    have hseg (s : ℝ) (hs : s ∈ Icc p.1 e) : (s,p.2) ∈ m.domain := by
      have hK : (s,p.2) ∈ Geom.kM uIn a X :=
        ⟨hp.2.1.trans hs.1,hs.2.trans (min_le_right _ _),
          hs.2.trans (min_le_left _ _),(hPast.1 hp.2).2.2.2⟩
      exact m.past.2 p hp.1 (s,p.2) hK ⟨hs.1,le_rfl⟩
    have hEnd := hseg e ⟨he,le_rfl⟩
    have h0 : 1/2 ≤ partialV m.domain m.radius (e,p.2) := by
      by_cases h : p.2 ≤ a
      · have hdiag : e = p.2 := min_eq_left h
        exact (m.centre (e,p.2) ⟨hEnd,hdiag⟩).2.1.ge
      · have heq : e = a := min_eq_right (not_le.mp h).le
        rw [heq]
        have htop := (hPast.2 p hp.2 (e,p.2) (m.sub hEnd) ⟨he,le_rfl⟩).2.2.2
        rw [heq] at htop
        exact hcone p.2 ⟨(not_le.mp h).le,htop⟩
    exact h0.trans (rrF1D_outgoingTransport m.solution hL he hseg
      (fun s hs => hr0 (s,p.2) (hseg s hs)))
  intro p hp
  have hseg (v : ℝ) (hv : v ∈ Icc p.1 p.2) : (p.1,v) ∈ m.domain ∩ regionIEps uIn a c L eps := by
    have hK : (p.1,v) ∈ Geom.kM uIn a X :=
      ⟨hp.2.1,hp.2.2.1,hv.1,hv.2.trans (hPast.1 hp.2).2.2.2⟩
    have hle : Geom.bLe (p.1,v) p := ⟨le_rfl,hv.2⟩
    exact ⟨m.past.2 p hp.1 _ hK hle,hPast.2 p hp.2 _ hK hle⟩
  have hdiag := (m.centre (p.1,p.1) ⟨(hseg p.1 ⟨le_rfl,hp.2.2.2.1⟩).1,rfl⟩).1
  have hFTC := Energy2.integral_partialV_segment m.solution.2.1
    (m.solution.2.2.2.1.of_le (by norm_num))
    (a := p.1) (b := p.2) (u := p.1)
    (by simpa only [uIcc_of_le hp.2.2.2.1] using (fun v hv => (hseg v hv).1))
  rw [hdiag,sub_zero] at hFTC
  have hcont : ContinuousOn (fun v => partialV m.domain m.radius (p.1,v)) (Icc p.1 p.2) :=
    (contDiffOn_partialV (n := 1) (m.solution.2.2.2.1.of_le (by norm_num))
      m.solution.2.1).continuousOn.comp (by fun_prop) (fun v hv => (hseg v hv).1)
  have hmono := intervalIntegral.integral_mono_on hp.2.2.2.1
    (intervalIntegrable_const (c := (1/2:ℝ)))
    (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hp.2.2.2.1)
    (fun v hv => hV _ (hseg v hv))
  rw [hFTC,intervalIntegral.integral_const,smul_eq_mul] at hmono
  exact ⟨hV p hp,by linarith only [hmono]⟩

/-- RR-63-DC2-I2 (RR-63D-C2 §2.4) and the prescribed cone of
Definition 6.1: once the backward development covers the clipped region,
its restriction provides the standing source fields. Cone normalization,
tangential data and all centre data are inherited from the same fields. -/
theorem rr63Dc2I2_restrictMixedDevelopment {uIn a b X c L eps : ℝ}
    (hu : uIn < a) (ha : a < 0) (hL : L < 0) (hc : cEps c eps ≠ 0)
    (hb : b = vCurveEps c L eps a) (hab : a < b) (hbX : b ≤ X)
    {BG : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    (hB : IsDoubleNullSolution 3 L BG O r phi)
    (hdB : HasCenterData BG (phiCenterLog c) O r phi)
    (hcone : ∀ v ∈ Icc a b, (a,v) ∈ BG ∧ 0 < partialV BG r (a,v))
    {XL : ℝ → ℝ × ℝ × ℝ}
    (htrace : ∀ v ∈ Icc a b, (XL v).1 = r (a,v) ∧ (XL v).2.2 = (1-eps)*phi (a,v))
    (d : LocRi191.BackwardDevelopment 3 L (Geom.kM uIn a X) (Geom.dataM uIn a X)
      centerLine (phiCenterLog (cEps c eps))
      (fun p => Real.exp (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).2.1)
      (fun p => (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).1)
      (fun p => (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).2.2))
    (hd : HasCenterData d.domain (phiCenterLog (cEps c eps)) d.lapse d.radius d.scalar)
    (hcover : regionIEps uIn a c L eps ⊆ d.domain) :
    ∃ S : NonCollapsingSolutionData a b eps L,
      S.domain = BG ∧ S.domainEps = regionIEps uIn a c L eps ∧
      S.OmegaSq = O ∧ S.radius = r ∧ S.phi = phi ∧
      S.OmegaEpsSq = d.lapse ∧ S.radiusEps = d.radius ∧ S.phiEps = d.scalar ∧
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c))
        S.OmegaEpsSq S.radiusEps S.phiEps := by
  let D := regionIEps uIn a c L eps
  have hD : UniqueDiffOn ℝ D := rr63Dc2I2_regionUniqueDiff hu ha hL hc (hb ▸ hab)
  have hs := Model2.isDoubleNullSolution_mono d.solution hcover hD
  have hs2 : IsDoubleNullSolution 2 L d.domain d.lapse d.radius d.scalar :=
    ⟨le_rfl,d.solution.2.1,d.solution.2.2.1.of_le (by norm_num),
      d.solution.2.2.2.1.of_le (by norm_num),d.solution.2.2.2.2.1.of_le (by norm_num),
      d.solution.2.2.2.2.2⟩
  have hdD := LocRi191.hasCenterData_restrict hs2 hd hcover hD
  have hline (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ D :=
    ⟨hu.le,le_rfl,hv.1,hv.2.trans_eq hb⟩
  have hlineM (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ Geom.dataM uIn a X :=
    Or.inr ⟨rfl,hv.1,hv.2.trans hbX⟩
  have haa : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hvertex := hdB.2 (a,a) (hcone a haa).1 rfl
  let S : NonCollapsingSolutionData a b eps L :=
    { domain := BG
      domainEps := D
      OmegaSq := O
      OmegaEpsSq := d.lapse
      radius := r
      radiusEps := d.radius
      phi := phi
      phiEps := d.scalar
      hab := hab
      solution := hB
      solutionEps := hs
      cone := fun v hv => (hcone v hv).1
      coneEps := hline
      radius_data := fun v hv =>
        (by simpa only [Gcc258.mixedDatum,Prod.fst,ite_true] using d.data.2.1 (hlineM v hv) :
          d.radius (a,v) = (XL v).1).trans (htrace v hv).1
      scalar_data := fun v hv =>
        (by simpa only [Gcc258.mixedDatum,Prod.fst,Prod.snd,ite_true] using d.data.2.2 (hlineM v hv) :
          d.scalar (a,v) = (XL v).2.2).trans (htrace v hv).2
      dRadius_pos := fun v hv => (hcone v hv).2
      Omega_vertex := hvertex.2.2.2.2.1
      OmegaEps_vertex := (hdD.2 (a,a) (hline a haa) rfl).2.2.2.2.1
      dRadius_vertex := hvertex.1 }
  exact ⟨S,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hdB,hdD⟩

/-- RR-63-DC2-I2 (RR-63D-C2 §§2.3–2.6) on a covered backward
development. The original Region I estimates use the actual background
and perturbation fields, and the same threshold and constants for every
development covering that region. -/
theorem rr63Dc2I2_onCoveredDevelopment {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ uRR > 0, ∃ epsRR > 0, ∃ C > 0, ∃ C2 > 0, ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      let a := uEps eps
      let b := vCurveEps c L eps a
      let D := regionIEps uIn a c L eps
      let BG := regionK (c^2) (curveCoeffEps c L 0/4) uIn
      ∀ (O r phi : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 L BG O r phi →
      HasCenterData BG (phiCenterLog c) O r phi →
      (∀ v ∈ Icc a b, (a,v) ∈ BG) →
      ∀ (X : ℝ), b ≤ X → a < b →
      ∀ (XL : ℝ → ℝ × ℝ × ℝ),
      (∀ v ∈ Icc a b, (XL v).1 = r (a,v) ∧ (XL v).2.2 = (1-eps)*phi (a,v)) →
      ∀ d : LocRi191.BackwardDevelopment 3 L (Geom.kM uIn a X) (Geom.dataM uIn a X)
        centerLine (phiCenterLog (cEps c eps))
        (fun p => Real.exp (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).2.1)
        (fun p => (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).1)
        (fun p => (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).2.2),
      HasCenterData d.domain (phiCenterLog (cEps c eps)) d.lapse d.radius d.scalar →
      D ⊆ d.domain →
      let f := scalarDifference phi d.scalar eps
      let Z := fun q : ℝ × ℝ => |q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)
      ∀ p ∈ D,
        deltaEnergy D f a p ≤ C*theta⁻¹^2*eps^2*(r p)^5*(Z p)^2 ∧
        |f p| ≤ C*eps*theta⁻¹*min ((r p)^3*Z p) ((r p)^2*Z p*|p.2|) ∧
        |partialV D f p| ≤ C*eps*theta⁻¹*(r p)^2*Z p ∧
        |partialU D f p| ≤ C*eps*theta⁻¹*(r p)^2*Z p ∧
        |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*r p*Z p := by
  obtain ⟨U,hU,e,he,C,hC,C2,hC2,H⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  let uRR := min U (1/2)
  let epsRR := min e (1/16)
  refine ⟨uRR,lt_min hU (by norm_num),epsRR,lt_min he (by norm_num),C,hC,C2,hC2,?_⟩
  intro c hc uIn hu hsmall eps heps a b D BG O r phi hs hd hcone X hbX hab XL htr m hm hcov f Z p hp
  have huU : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have he1 : eps < eps1 uIn := heps.2.trans_le (min_le_right _ _)
  have heP : eps ∈ Ioo 0 (min e (eps1 uIn)) :=
    ⟨heps.1,lt_min (heps.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))) he1⟩
  have huhalf : -(1/2:ℝ) ≤ uIn := (neg_le_neg (min_le_right _ _)).trans hu.1
  have hua : uIn < a := ((bn01_between_iff hu.2 (by linarith only [huhalf]) heps.1).mpr he1).1
  have he16 : eps ≤ 1/16 := heps.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcp := RrChainA.rrP_sourceParameterBounds hn hc
  have hc0 : c ≠ 0 := sq_pos_iff.mp (by linarith only [hcp.1])
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16]) hc0
  have hK : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hR := Prio7.rr63B_backgroundOutgoingLower hK hL.le hs hd
  have hB (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ BG ∧ 0 < partialV BG r (a,v) :=
    ⟨hcone v hv,by linarith only [hR (a,v) (hcone v hv)]⟩
  obtain ⟨S,hS,hSE,_,hr,hphi,_,_,hphiE,hcB,hcE⟩ :=
    rr63Dc2I2_restrictMixedDevelopment hua (uEps_neg heps.1) hL hce
      rfl hab hbX hs hd hB htr m hm hcov
  have hpS : p ∈ S.domainEps := hSE ▸ hp
  simpa only [hSE,hr,hphi,hphiE] using
    H c hc uIn huU hsmall eps heP S hS hSE hcB hcE p hpS

private theorem rr63Dc2I2_triangleClass {D : Set (ℝ × ℝ)} {a b L : ℝ}
    {O r phi : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hab : a < b) (hs : IsDoubleNullSolution 2 L D O r phi)
    (hsub : CentreExt.centreTriangle a b ⊆ D)
    (hdata : ∀ t ∈ Icc a b, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      O (t,t) = 1 ∧ phi (t,t) = F t) :
    P52gData.TriangleClass L a b F O r phi := by
  have hU := CentreExt.uniqueDiffOn_centreTriangle hab
  have hsol := Model2.isDoubleNullSolution_mono hs hsub hU
  refine ⟨hsol.2.2.1,hsol.2.2.2.1.of_le (by norm_num),hsol.2.2.2.2.1,
    hsol.2.2.2.2.2.1,hsol.2.2.2.2.2.2,fun t ht => (hdata t ht).1,?_,
    fun t ht => (hdata t ht).2.2.1,fun t ht => (hdata t ht).2.2.2⟩
  intro t ht
  have hpt : (t,t) ∈ CentreExt.centreTriangle a b := ⟨ht.1,le_rfl,ht.2⟩
  rw [Model2.partialV_subset hsub hU hpt
    (hs.2.2.2.1.differentiableOn (by norm_num) _ (hsub hpt))]
  exact (hdata t ht).2.1

/-- Region I existence needed by RR-63-DC2-I2 (RR-63A-CLOSE §3):
the part at or below the outgoing characteristic lies in the maximal
mixed development. Centre-triangle uniqueness identifies the physical
fields with the landed Region I reference on the portion already
covered. Its radius comparison and compact lapse bound then imply
full coverage of this part by the landed continuation criterion. -/
theorem rr63Dc2I2_coverageThroughCharacteristic {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioc (0:ℝ) (1/16),
      let a := uEps eps
      let b := vCurveEps c L eps a
      let D := regionIEps uIn a c L eps
      let F := phiCenterLog (cEps c eps)
      ∀ {X eta : ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {O R phi : ℝ × ℝ → ℝ},
      b ≤ X → Gcc258.MixedData 3 L uIn a X eta F XL O R phi →
      ∀ m : LocRi191.BackwardDevelopment 3 L (Geom.kM uIn a X) (Geom.dataM uIn a X)
        centerLine F (fun p => Real.exp (Gcc258.mixedDatum a F XL p).2.1)
        (fun p => (Gcc258.mixedDatum a F XL p).1)
        (fun p => (Gcc258.mixedDatum a F XL p).2.2),
      LocRi191.IsMaximalBackwardDevelopment m →
      D ∩ {p | p.2 ≤ a} ⊆ m.domain ∧
        ∃ M : ℝ, ∀ p ∈ m.domain ∩ D, p.2 ≤ a → m.lapse p ≤ M := by
  obtain ⟨_,_,_,_,U,hU,hU1,H⟩ := Ria279.rr63aU hn hL
  refine ⟨U,hU,hU1,?_⟩
  intro c hc uIn hu eps he a b D F X eta XL Om Rm phim hb hmix m hmax
  let ce := cEps c eps
  let K := curveCoeffEps c L eps
  let E := regionK (ce^2) K uIn
  have hpar := Ria279.r63b3srcClipped_epsParameters8 hn hL hc he.1.le he.2
  have hpar' := (Riabc272.riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hpar
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hpar'.1])
  have ha : a < 0 := uEps_neg he.1
  have hK : 0 < K := hpar'.2.2
  have huU : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  obtain ⟨O,r,phi,hs,hd,_,_,_,_,_⟩ := H ce K uIn hpar hu.2 huU
  have hs2 : IsDoubleNullSolution 2 L E O r phi := hs 2 le_rfl
  have hDE : D ⊆ E := Ria279.r63b3srcClipped_epsRegion8 hce ha
  let P := D ∩ {p | p.2 ≤ a}
  obtain ⟨hDc,hDP⟩ := rr63Dc2I2_regionCompactPast ha hb
  have hPc : IsCompact P := hDc.inter_right (isClosed_le continuous_snd continuous_const)
  have hP : Geom.IsBPast (Geom.kM uIn a X) P :=
    ⟨fun p hp => hDP.1 hp.1,fun p hp q hq hqp => ⟨hDP.2 p hp.1 q hq hqp,hqp.2.trans hp.2⟩⟩
  have hm2 := LocRi191.gtContU_solution_two m.solution
  have hEq (p : ℝ × ℝ) (hp : p ∈ m.domain ∩ P) :
      m.lapse p = O p ∧ m.radius p = r p := by
    have hpE := hDE hp.2.1
    have hle := hp.2.1.2.2.1
    rcases hle.lt_or_eq with hlt | hdiag
    · let T := CentreExt.centreTriangle p.1 p.2
      have hTE : T ⊆ E := Ri211.riaEs_region_triangle (sq_nonneg ce) hK hpE
      have hTD : T ⊆ m.domain := by
        intro q hq
        have hqK : q ∈ Geom.kM uIn a X :=
          ⟨hp.2.1.1.trans hq.1,hq.2.1.trans (hq.2.2.trans hp.2.2),
            hq.2.1,hq.2.2.trans (m.sub hp.1).2.2.2⟩
        exact m.past.2 p hp.1 q hqK ⟨hq.1,hq.2.2⟩
      have hpT : p ∈ T := ⟨le_rfl,hlt.le,le_rfl⟩
      have hLine (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (t,t) ∈ T := ⟨ht.1,le_rfl,ht.2⟩
      have hclassM := rr63Dc2I2_triangleClass hlt hm2 hTD
        (fun t ht => m.centre (t,t) ⟨hTD (hLine t ht),rfl⟩)
      have hclassE := rr63Dc2I2_triangleClass (F := F) hlt hs2 hTE (by
        intro t ht
        have hpt := hTE (hLine t ht)
        have hv := hd.2 (t,t) hpt rfl
        exact ⟨(hd.1 (t,t) hpt).2.mpr rfl,hv.1,hv.2.2.2.2.1,hv.2.1⟩)
      obtain ⟨hO,hr,_⟩ := P52gData.stripUniq_triangle hL hlt hclassM hclassE
      exact ⟨hO hpT,hr hpT⟩
    · have hM := m.centre p ⟨hp.1,hdiag⟩
      exact ⟨hM.2.2.1.trans (hd.2 p hpE hdiag).2.2.2.2.1.symm,
        hM.1.trans ((hd.1 p hpE).2.mpr hdiag).symm⟩
  obtain ⟨M,hM⟩ := hPc.bddAbove_image (hs2.2.2.1.continuousOn.mono (fun p hp => hDE hp.1))
  have hM' (p : ℝ × ℝ) (hp : p ∈ m.domain ∩ P) : m.lapse p ≤ M := by
    rw [(hEq p hp).1]
    exact hM ⟨p,hp.2,rfl⟩
  refine ⟨?_,M,fun p hp hpa => hM' p ⟨hp.1,hp.2,hpa⟩⟩
  obtain ⟨_,_,_,Hcont⟩ := Rm267.gtContM hL hmix m hmax
  apply Hcont P (1/4) M hPc hP (by norm_num)
  intro p hp
  have heq := hEq p hp.1
  have hg := rr63Dc2I2_backgroundRadiusGeometry (uE := a) hK hL.le hs2 hd p (hDE hp.1.2.1)
  exact ⟨by rw [heq.2]; linarith only [hg.2.1],hM' p hp.1⟩

/-- Region I continuation for RR-63-DC2-I2: once the actual lapse is
bounded on the covered portion above the outgoing characteristic,
the proven radius lower bound and the reference solution below that
characteristic give full coverage by the mixed continuation theorem.
The lapse bound is for each fixed development, as in GT-CONT-M. -/
theorem rr63Dc2I2_fullCoverage_of_outgoingLapseBound {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioc (0:ℝ) (1/16),
      let a := uEps eps
      let b := vCurveEps c L eps a
      let D := regionIEps uIn a c L eps
      let F := phiCenterLog (cEps c eps)
      ∀ {X eta : ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {O R phi : ℝ × ℝ → ℝ},
      a < b → b ≤ X → Gcc258.MixedData 3 L uIn a X eta F XL O R phi →
      ∀ m : LocRi191.BackwardDevelopment 3 L (Geom.kM uIn a X) (Geom.dataM uIn a X)
        centerLine F (fun p => Real.exp (Gcc258.mixedDatum a F XL p).2.1)
        (fun p => (Gcc258.mixedDatum a F XL p).1)
        (fun p => (Gcc258.mixedDatum a F XL p).2.2),
      LocRi191.IsMaximalBackwardDevelopment m →
      let BG := regionK (c^2) (curveCoeffEps c L 0/4) uIn
      ∀ {OB rB phiB : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 L BG OB rB phiB →
      HasCenterData BG (phiCenterLog c) OB rB phiB →
      (∀ v ∈ Icc a b, (a,v) ∈ BG ∧ (XL v).1 = rB (a,v)) →
      (∃ M : ℝ, ∀ p ∈ m.domain ∩ D, a < p.2 → m.lapse p ≤ M) →
      D ⊆ m.domain := by
  obtain ⟨U,hU,hU1,H⟩ := rr63Dc2I2_coverageThroughCharacteristic hn hL
  refine ⟨U,hU,hU1,?_⟩
  intro c hc uIn hu eps he a b D F X eta XL O R phi hab hb hdata m hmax BG OB rB phiB
    hsolB hdataB htrace hright
  have hcone (v : ℝ) (hv : v ∈ Icc a b) : 1/2 ≤ partialV m.domain m.radius (a,v) := by
    have hBG : MapsTo (fun v : ℝ => (a,v)) (Icc a b) BG := fun v hv => (htrace v hv).1
    have hData (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ Geom.dataM uIn a X :=
      Or.inr ⟨rfl,hv.1,hv.2.trans hb⟩
    have hMD : MapsTo (fun v : ℝ => (a,v)) (Icc a b) m.domain :=
      fun v hv => m.contains (hData v hv)
    have hEq : EqOn (fun v => m.radius (a,v)) (fun v => rB (a,v)) (Icc a b) := by
      intro t ht
      have hd : m.radius (a,t) = (XL t).1 := by
        simpa only [Gcc258.mixedDatum,Prod.fst,ite_true] using m.data.2.1 (hData t ht)
      exact hd.trans (htrace t ht).2
    have hM := trace_hasDerivWithinAt hMD
      (m.solution.2.2.2.1.differentiableOn (by norm_num) (a,v) (hMD hv))
    have hB := trace_hasDerivWithinAt hBG
      (hsolB.2.2.2.1.differentiableOn (by norm_num) (a,v) (hBG hv))
    have hJ := (uniqueDiffOn_Icc hab v hv).eq_deriv _ hM (hB.congr_of_mem hEq hv)
    rw [hJ]
    exact Prio7.rr63B_backgroundOutgoingLower
      (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)) hL.le hsolB hdataB _ (hBG hv)
  obtain ⟨_,M0,hM0⟩ := H c hc uIn hu eps he hb hdata m hmax
  obtain ⟨M1,hM1⟩ := hright
  have ha : a < 0 := uEps_neg he.1
  obtain ⟨hD,hP⟩ := rr63Dc2I2_regionCompactPast ha hb
  obtain ⟨_,_,_,Hcont⟩ := Rm267.gtContM hL hdata m hmax
  apply Hcont D (1/2) (max M0 M1) hD hP (by norm_num)
  intro p hp
  refine ⟨by
    have hr := (rr63Dc2I2_mixedRadiusLower hL.le ha hb m hcone p hp.1).2
    linarith only [hr],?_⟩
  rcases le_or_gt p.2 a with h | h
  · exact (hM0 p hp.1 h).trans (le_max_left _ _)
  · exact (hM1 p hp.1 h).trans (le_max_right _ _)

end CriticalCollapse.RrChainB
