module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.SmallPowerEdge
public import CriticalCollapse.Proofs.NonColl.CommonChartStripBondi

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 NCData P66ExtA Prio10 RrChainA RrChainC RrChainD Rrx294

/-- The two incoming differences at zero on any full prescribed exterior development
in its own integral chart. The strip comparison has a uniform constant and carries
across the common zero ray including its two time endpoints. -/
theorem exteriorAttained_smallPowerZeroEdge (n : ℕ) (hn : 4 ≤ n) (Λ A eta : ℝ)
    (hΛ : Λ < 0) (hA : 0 < A) (heta : 0 < eta) (heta1 : eta ≤ 1) :
    ∃ C > 0, ∃ VStar > 0, ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) VStar,
      ∀ (κ : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) →
      HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      HasCurveCData (b0c n) Λ uIn (regionI (b0c n) Λ uIn) A (paperLapse n Ωb)
        (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let v := epsilonSeam c Λ eps
      let vE := epsilonVSeam n c Λ eps
      let L := b0VGamma n t
      let w := tildeV eps (c^2) |t| (fun z => Ωb (t,z)/partialV (b0P n uIn V0) rb (t,z))
      let F := Function.invFunOn w (Icc vE V0)
      let J := Icc (w vE) (w V0)
      let PT := Icc uIn t ×ˢ J
      let ψ := phiCenterLog ((1-eps)*c)
      ∀ K j : ℝ → ℝ, ∀ XL : ℝ → ℝ × ℝ × ℝ,
      ∀ d : BackwardDevelopment 3 Λ (kM uIn t (K V0)) (dataM uIn t (K V0)) centerLine ψ
        (fun p => Real.exp (mixedDatum t ψ XL p).2.1)
        (fun p => (mixedDatum t ψ XL p).1)
        (fun p => (mixedDatum t ψ XL p).2.2),
        EqOn K (inverseOutgoingChart n) (Icc L (b0VC n Λ t)) →
        (∀ z, HasDerivAt K (j z) z ∧ 0 < j z) →
        IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V0)) (Icc L V0) (Icc t (K V0)) →
        (∀ z ∈ Icc L V0, d.radius (t,K z) = rb (t,z) ∧ d.scalar (t,K z) = (1-eps)*φb (t,z)) →
        d.domain = kM uIn t (K V0) →
        IsIncrDiffeoOn 4 w F (Icc vE V0) J →
        let rOut := outgoingChartField (K ∘ F) d.radius
        let φOut := outgoingChartField (K ∘ F) d.scalar
        DifferentiableOn ℝ rOut PT → DifferentiableOn ℝ φOut PT →
        ∀ u ∈ Icc uIn t, |u|^eta ≤ eps →
          |bondiGammabar PT rOut (u,0) - bondiGammabar (b0P n uIn V0) rb (u,0)| ≤ C*eps*|u|^(2-eta) ∧
          |partialU PT φOut (u,0) - (1-eps)*partialU (b0P n uIn V0) φb (u,0)| ≤
            C*eps*|u|^(1-b0alpha n-eta) := by
  obtain ⟨C,hC,Vs,hVs,Us,hUs,hUs1,es,hes,hes16,paired⟩ :=
    exteriorFinite_smallPowerZeroEdge n hn Λ A eta hΛ hA heta heta1
  obtain ⟨Ug,hUg,eg,heg,_,geom⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨C,hC,Vs,hVs,min Us Ug,lt_min hUs hUg,(min_le_left _ _).trans hUs1,
    min es eg,lt_min hes heg,(min_le_left _ _).trans hes16,?_⟩
  intro a ha V0 hV κ O r φ hb hpos hcen hcurve eps he c t v S L w F J PT ψ K j XL d hK hj hKC htr hdom hw Rfull φfull diffR diffφ
  have has : a ∈ Ioo (-Us) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans_lt ha.1,ha.2⟩
  have heS : eps ∈ Ioo 0 (min es (eps1 a)) := ⟨he.1,he.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have hat : a < t := ((bn01_between_iff ha.2 ((neg_le_neg hUs1).trans_lt has.1) he.1).mpr
    (he.2.trans_le (min_le_right _ _))).1
  obtain ⟨htv,hvb,hb0,hLS,_⟩ := geom a ha.2
    (by rw [abs_of_neg ha.2]; exact (neg_le.mp ha.1.le).trans (min_le_right _ _))
    eps he.1 ((he.2.le.trans (min_le_left _ _)).trans (min_le_right _ _)) hat
  have hS : S < 0 := b0Vchart_neg (hvb.trans hb0)
  have hn1 : 1 ≤ n := by omega
  obtain ⟨I,E,vStar,hs,O',G,R,P,_,hRP,_,d',_,_,_,_,hmix,hEc,hphys,_,_,_,_,hED,hEO,hER,hEP,atPair⟩ :=
    paired a has V0 hV κ O r φ hb hpos hcen hcurve eps heS
  have hMap : MapsTo (fun z => (t,z)) (Icc L V0) E.domain := by
    rw [hED]
    exact fun z hz => ⟨hat.le,uEps_neg he.1,hz⟩
  have tr' := strip2_bncPrescribedTrace hn1 (htv.le.trans hs.1.le) hs.2 hV.1.le ψ G R P d'
  have t1 (z : ℝ) (hz : z ∈ Icc L V0) := htr z hz
  have t2 (z : ℝ) (hz : z ∈ Icc L V0) :=
    And.intro ((tr' z hz).1.trans (hRP z hz).1) ((tr' z hz).2.trans (hRP z hz).2)
  rw [← hER,← hEP] at t1 t2
  have cover : MapsTo (fun p : ℝ × ℝ => (p.1,K p.2)) (strip2 a t S) d.domain := by
    rw [hdom]
    intro p hp
    have h := hKC.mapsTo (show p.2 ∈ Icc L V0 from ⟨hLS.le.trans hp.2.2.1,hp.2.2.2.trans hV.1.le⟩)
    exact ⟨hp.1,hp.2.1,hp.2.1.trans h.1,h.2⟩
  let w' := tildeV eps (c^2) |t| (fun z => E.OmegaSq (t,z)/partialV E.domain E.radius (t,z))
  have ew : w' = w := by dsimp [w',w]; rw [hEO,hER,hED]
  have same := NonColl.secondStrip_bondiFamilies_of_attainedDevelopment (q := c^2)
    hn1 hΛ hat htv hvb.le hb0 hs hV.1 hK hj hKC d d' E hMap t1 t2
    (show IsIncrDiffeoOn 4 w' (Function.invFunOn w' (Icc S V0)) (Icc S V0) (Icc (w' S) (w' V0)) from ew.symm ▸ hw)
    cover hmix hEc hphys
  let D := strip2 a t (w S)
  have hw0 : w 0 = 0 := intervalIntegral.integral_same
  have h0 : (0:ℝ) ∈ Icc S V0 := ⟨hS.le,hV.1.le⟩
  have hlo : w S < 0 := (hw.strictMonoOn ⟨le_rfl,hS.le.trans hV.1.le⟩ h0 hS).trans_eq hw0
  have hhi : 0 ≤ w V0 := hw0 ▸ (hw.strictMonoOn.monotoneOn h0 ⟨hS.le.trans hV.1.le,le_rfl⟩ hV.1.le)
  have sub : D ⊆ PT := fun p hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2.1,hp.2.2.2.trans hhi⟩
  have hshape : D = Icc a t ×ˢ Icc (w S) 0 := by
    ext p; exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  have ud : UniqueDiffOn ℝ D := hshape ▸ (uniqueDiffOn_Icc hat).prod (uniqueDiffOn_Icc hlo)
  intro u hu hbranch
  have hp : (u,0) ∈ D := ⟨hu.1,hu.2,hlo.le,le_rfl⟩
  have hp' : (u,0) ∈ strip2 a t (w' S) := ew.symm ▸ hp
  obtain ⟨_,f,g⟩ := atPair u hu hbranch
  have eqg := same.2.1 hp'
  have eqf := same.2.2 hp'
  change bondiGammabar (strip2 a t (w' S)) _ (u,0) = bondiGammabar (strip2 a t (w' S))
    (outgoingChartField (K ∘ Function.invFunOn w' (Icc S V0)) d.radius) (u,0) at eqg
  change partialU (strip2 a t (w' S)) _ (u,0) = partialU (strip2 a t (w' S))
    (outgoingChartField (K ∘ Function.invFunOn w' (Icc S V0)) d.scalar) (u,0) at eqf
  have edgeG := (congrArg (fun y : ℝ => |y - bondiGammabar (b0P n a V0) r (u,0)|) eqg.symm).le.trans g
  have edgeF := (congrArg (fun y : ℝ => |y - (1-eps)*partialU (b0P n a V0) φ (u,0)|) eqf.symm).le.trans f
  rw [ew] at edgeG edgeF
  have er := Model2.partialU_subset sub ud hp (diffR _ (sub hp))
  have eφ := Model2.partialU_subset sub ud hp (diffφ _ (sub hp))
  unfold bondiGammabar at edgeG ⊢
  rw [← er,← eφ]
  exact ⟨edgeG,edgeF⟩

end CriticalCollapse.Cond
