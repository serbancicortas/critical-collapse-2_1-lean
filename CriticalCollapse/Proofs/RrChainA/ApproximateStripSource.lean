module

public import CriticalCollapse.Proofs.RrChainA.ApproximateScalarSource
public import CriticalCollapse.Proofs.RrChainA.ApproximateGeometricSource
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.P52gData.StripTriangle

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set B0 BnChainA CentreExt Elem NCData Rrx294 GammaCe DoubleNull

/-- The second-strip approximate solution, using the prescribed first-strip
development for its incoming scalar, and the actual exterior data for
both outgoing geometric fields and the outgoing scalar. -/
theorem approximateSolutionStrip_source
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ B > 0, ∃ VCap > 0,
    ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) VCap,
    ∃ epsCap > 0, ∀ eps ∈ Ioo (0 : ℝ) (min epsCap (eps1 uIn)),
      let c := b0c n
      let a := uEps eps
      let v := epsilonSeam c Λ eps
      let V := epsilonVSeam n c Λ eps
      let Q := Geom.kM uIn a v
      let S := b0D uIn
      let T := strip2 uIn a V
      ∀ (D : NonCollapsingInteriorData a eps Λ) (E : NonCollapsingExteriorData D v V V0),
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ w ∈ Icc V 0, w < 0 → E.radius (a,w) = D.radius (Eiib299.chartW n (a,w))) →
      (∀ w ∈ Icc V 0, w < 0 → E.phi (a,w) = D.phi (Eiib299.chartW n (a,w))) →
      (∀ w ∈ Icc V 0, w < 0 → E.OmegaSq (a,w) =
        (2*(n : ℝ)*|w|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (a,w))) →
      let d := (cEps c eps)^2
      let m := (2*(n : ℝ)-1)*(1-eps)^2
      let gEnd := fun w => E.OmegaEpsSq (a,w)/partialV E.domainEps E.radiusEps (a,w)
      let rVEnd := fun w => partialV E.domain E.radius (a,w)
      let g := stripGammaA Λ d a gEnd
      let rV := stripDvRA Λ d a gEnd rVEnd
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ Q Ω r φ ∧
        IsDoubleNullSolution 3 Λ (regionIEps uIn a c Λ eps) Ω r φ ∧
        HasCenterData (regionIEps uIn a c Λ eps) (phiCenterLog (cEps c eps)) Ω r φ ∧
        (∀ w ∈ Icc a v, r (a,w) = D.radius (a,w) ∧ φ (a,w) = (1-eps)*D.phi (a,w)) ∧
        let φa := fun p : ℝ × ℝ => φ (p.1,v)+Real.sqrt (|a|/|p.1|)*
          (E.phiEps (a,p.2)-E.phiEps (a,V))
        ContDiffOn ℝ 3 g T ∧ ContDiffOn ℝ 3 rV T ∧ ContDiffOn ℝ 3 φa T ∧
        (∀ w ∈ Icc V 0, g (a,w) = gEnd w ∧
          rV (a,w) = partialV E.domainEps E.radiusEps (a,w)) ∧
        (∀ u ∈ Icc uIn a, φa (u,V) = φ (u,v)) ∧
        (∀ w ∈ Icc V 0, φa (a,w) = E.phiEps (a,w)) ∧
        ∀ p ∈ T,
          |p.1|^d/g p = |a|^d/gEnd p.2+
            |Λ|/(4*(d+2))*(|p.1|^(d+2)-|a|^(d+2)) ∧
          partialU T g p = |p.1|⁻¹*g p*((|Λ|/4)*|p.1|^2*g p-d) ∧
          partialU T (fun q => Real.log (rV q)) p = -(|Λ|/4)*|p.1| * g p ∧
          2*partialU T (partialV T φa) p = |p.1|⁻¹*partialV T φa p ∧
          B⁻¹*(|p.1|^(d+2)+|p.2|^m) ≤ |p.1|^d/g p ∧
          |p.1|^d/g p ≤ B*(|p.1|^(d+2)+|p.2|^m) ∧
          B⁻¹*(|p.1|^(d+2)+|p.2|^m) ≤ rV p ∧
          rV p ≤ B*(|p.1|^(d+2)+|p.2|^m) := by
  obtain ⟨UF,hUF,VCap,hCap,HF⟩ := approximateSolutionStrip_scalarFromFirstStrip n hn Λ hΛ
  obtain ⟨UG,hUG,B,hB,HG⟩ := approximateSolutionStrip_geometric_source hn hΛ
  let U := min UF (min UG (1/2))
  refine ⟨U,by dsimp [U]; positivity,B,hB,VCap,hCap,?_⟩
  intro uIn hu V0 hV0
  have huF : uIn ∈ Ioo (-UF) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have huG : uIn ∈ Ico (-UG) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1.le,hu.2⟩
  have huOne : -1 < uIn :=
    (by norm_num : (-1:ℝ) < -(1/2)).trans_le
      ((neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans hu.1.le)
  obtain ⟨eF,heF,HF'⟩ := HF uIn huF V0 hV0
  refine ⟨min eF (1/16),lt_min heF (by norm_num),?_⟩
  intro eps he c a v V Q S T D E hSol hCentre hr hφ hΩ d m gEnd rVEnd g rV
  have hea : uIn < a :=
    ((bn01_between_iff hu.2 huOne he.1).2 (he.2.trans_le (min_le_right _ _))).1
  have heF' : eps ∈ Ioo (0:ℝ) (min eF (eps1 uIn)) :=
    ⟨he.1,lt_min ((he.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
      (he.2.trans_le (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have ha := uEps_neg he.1
  have hv : v < 0 := E.hvC.2
  have hV : V < 0 := b0Vchart_neg hv
  have hVeq : V = b0Vchart n v := rfl
  have hVE : V ∈ Icc V V0 := ⟨le_rfl,hV.le.trans hV0.1.le⟩
  obtain ⟨ΩB,rB,φB,Ω,r,φ,_,hPaper,hCentreB,hTriangle,hRI,hRICentre,hTrace,_,_,_,_⟩ := HF' eps heF'
  have hAgreement (w : ℝ) (hw : w ∈ Icc a v) :
      D.radius (a,w) = rB (a,b0Vchart n w) ∧
      D.phi (a,w) = φB (a,b0Vchart n w) := by
    have hwNeg := hw.2.trans_lt hv
    have hp : (a,w) ∈ S := ⟨hea.le,hw.1,hwNeg⟩
    rcases eq_or_lt_of_le hw.1 with hEq | hLt
    · subst w
      exact ⟨((hCentre.1 _ hp).2.mpr rfl).trans
        (((hCentreB.1 _ hp).2.mpr rfl).symm),
        (hCentre.2 _ hp rfl).2.1.trans (hCentreB.2 _ hp rfl).2.1.symm⟩
    let Δ := centreTriangle a w
    have hSub : Δ ⊆ S := fun q hq => ⟨hea.le.trans hq.1,hq.2.1,hq.2.2.trans_lt hwNeg⟩
    have hUnique := uniqueDiffOn_centreTriangle hLt
    have toTriangle {O R P : ℝ × ℝ → ℝ}
        (h : IsDoubleNullSolution 2 Λ S O R P)
        (hC : HasCenterData S (phiCenterLog c) O R P) :
        P52gData.TriangleClass Λ a w (phiCenterLog c) O R P := by
      have h' := Model2.isDoubleNullSolution_mono h hSub hUnique
      have hLine (s : ℝ) (hs : s ∈ Icc a w) : (s,s) ∈ Δ := ⟨hs.1,le_rfl,hs.2⟩
      refine ⟨h'.2.2.1,h'.2.2.2.1.of_le (by norm_num),h'.2.2.2.2.1,
        h'.2.2.2.2.2.1,h'.2.2.2.2.2.2,?_,?_,?_,?_⟩
      · intro s hs
        exact (hC.1 _ (hSub (hLine s hs))).2.mpr rfl
      · intro s hs
        rw [Model2.partialV_subset hSub hUnique (hLine s hs)
          (h.2.2.2.1.differentiableOn (by norm_num) _ (hSub (hLine s hs)))]
        exact (hC.2 _ (hSub (hLine s hs)) rfl).1
      · intro s hs
        exact (hC.2 _ (hSub (hLine s hs)) rfl).2.2.2.2.1
      · intro s hs
        exact (hC.2 _ (hSub (hLine s hs)) rfl).2.1
    obtain ⟨_,hR,hP⟩ := P52gData.stripUniq_triangle hΛ hLt
      (toTriangle hSol hCentre) (toTriangle (LocRi191.gtContU_solution_two hPaper) hCentreB)
    have hpΔ : (a,w) ∈ Δ := ⟨le_rfl,hLt.le,le_rfl⟩
    exact ⟨hR hpΔ,hP hpΔ⟩
  have hChart : Eiib299.chartW n (a,V) = (a,v) := by
    rw [hVeq]
    simpa only [Eiib299.chartW,inverseOutgoingChart,abs_of_neg (b0Vchart_neg hv)] using
      congrArg (fun y => (a,y)) (bnc01_power_inverse (by omega : 1 ≤ n) hv)
  have hCorner : φ (a,v) = E.phiEps (a,V) := by
    rw [E.scalar_data V hVE,hφ V ⟨le_rfl,hV.le⟩ hV,hChart,
      (hAgreement v ⟨E.hvC.1,le_rfl⟩).2]
    exact (hTrace v ⟨E.hvC.1,le_rfl⟩).2
  let traces := fun p : ℝ × ℝ => φ (p.1,v)+E.phiEps (a,p.2)-E.phiEps (a,V)
  have hIn : MapsTo (fun u : ℝ => (u,v)) (Icc uIn a) Q :=
    fun _ h => ⟨h.1,h.2,h.2.trans E.hvC.1,le_rfl⟩
  have hOut : MapsTo (fun w : ℝ => (a,w)) (Icc V 0) E.domainEps :=
    fun w hw => E.coneEps w ⟨hw.1,hw.2.trans hV0.1.le⟩
  have hUreg : ContDiffOn ℝ 3 (fun u => traces (u,V)) (Icc uIn a) := by
    have h : ContDiffOn ℝ 3 (fun u : ℝ => φ (u,v)) (Icc uIn a) :=
      hTriangle.2.2.2.2.1.comp (by fun_prop) hIn
    simpa only [traces,add_sub_cancel_right] using h
  have hVreg : ContDiffOn ℝ 3 (fun w => traces (a,w)) (Icc V 0) := by
    have h : ContDiffOn ℝ 3 (fun w : ℝ => E.phiEps (a,w)) (Icc V 0) :=
      E.solutionEps.2.2.2.2.1.comp (by fun_prop) hOut
    change ContDiffOn ℝ 3 (fun w => φ (a,v)+E.phiEps (a,w)-E.phiEps (a,V)) (Icc V 0)
    exact (contDiffOn_const.add h).sub contDiffOn_const
  have hFormula (p : ℝ × ℝ) : stripPhiA a V traces p =
      φ (p.1,v)+Real.sqrt (|a|/|p.1|)*(E.phiEps (a,p.2)-E.phiEps (a,V)) := by
    dsimp [stripPhiA,traces]
    ring
  have hReg := approximateSolutionStrip_scalarRegularity ha hUreg hVreg
  have hWave := approximateSolutionStrip_scalarWave hea ha hV
    (hUreg.of_le (by norm_num)) (hVreg.of_le (by norm_num))
  rw [funext hFormula] at hReg hWave
  obtain ⟨hG,hR,hMatch,_,_,hGeom⟩ :=
    HG c eps uIn V0 hc he.1 he16 huG hea hV0.1.le D E hSol hCentre hr hΩ
  refine ⟨Ω,r,φ,hTriangle,hRI,hRICentre,?_,hG,hR,hReg,hMatch,?_,?_,?_⟩
  · intro w hw
    rw [(hAgreement w hw).1,(hAgreement w hw).2]
    exact hTrace w hw
  · intro u _
    simp
  · intro w _
    change φ (a,v)+Real.sqrt (|a|/|a|)*(E.phiEps (a,w)-E.phiEps (a,V)) = E.phiEps (a,w)
    rw [hCorner,div_self (abs_pos.mpr ha.ne).ne',Real.sqrt_one,one_mul]
    ring
  · intro p hp
    obtain ⟨hGform,hGode,hRode,hGlo,hGhi,hRlo,hRhi⟩ := hGeom p hp
    exact ⟨hGform,hGode,hRode,hWave p hp,hGlo,hGhi,hRlo,hRhi⟩

end CriticalCollapse.RrChainA
