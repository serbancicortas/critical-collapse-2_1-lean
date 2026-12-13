module

public import CriticalCollapse.Proofs.BnChainA.CoordinatePolygon
public import CriticalCollapse.Proofs.BnChainA.ContinuationExport
public import CriticalCollapse.Proofs.BnChainB.ChartDomain

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Geom Gcc258 LocRi191 DoubleNull BnChainB

/-- The source retained backward region in old V coordinates,
 .
Its centre boundary is the original background centre curve. -/
def bndRetainedOldV (n : ℕ) (uIn uS B : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 ≤ uS ∧ B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ B}

/-- Graph node BND-O1, actual source-domain chart: the constructed common BNC-01 coordinate gives precisely
the original retained region, including both interfaces and every boundary.
The null reparametrization is constructed, rather than assumed. -/
theorem bndO1_source_chart {n : ℕ} (hn : 1 ≤ n)
    {uIn uS vStar B : ℝ} (hu : uIn < uS) (hS : uS ≤ vStar)
    (hvStar : vStar < 0) (hB : 0 ≤ B) :
    let H := bnc01CommonCoordinate n vStar
    let G := Function.invFunOn H (Icc (B0.b0VGamma n uIn) B)
    let K := kM uIn uS (H B)
    paperChartDomain (Icc uIn uS) (Icc (B0.b0VGamma n uIn) B) H K =
      bndRetainedOldV n uIn uS B ∧
    IsNullReparam 4 id id H G (Icc uIn uS) (Icc uIn uS)
      (Icc (B0.b0VGamma n uIn) B) (Icc uIn (H B))
      (bndRetainedOldV n uIn uS B) K := by
  intro H G K
  have hm : StrictMono H := (bnc01_common_smooth hn hvStar).2.1
  have hc : H (B0.b0VGamma n uIn)=uIn :=
    bnc01_common_centre hn hvStar (hu.le.trans hS)
  have hAB : B0.b0VGamma n uIn < B :=
    (B0.b0Vchart_neg ((hu.le.trans hS).trans_lt hvStar)).trans_le hB
  have hd := (bnc01_common_compact_charts hn hvStar hAB).1
  change IsIncrDiffeoOn 4 H G (Icc (B0.b0VGamma n uIn) B)
    (Icc (H (B0.b0VGamma n uIn)) (H B)) at hd
  rw [hc] at hd
  have hD : K ⊆ Icc uIn uS ×ˢ Icc uIn (H B) := by
    intro p hp
    exact ⟨⟨hp.1,hp.2.1⟩,hp.1.trans hp.2.2.1,hp.2.2.2⟩
  have he : paperChartDomain (Icc uIn uS)
      (Icc (B0.b0VGamma n uIn) B) H K = bndRetainedOldV n uIn uS B := by
    ext p
    constructor
    · intro hp
      have hcentre : H (B0.b0VGamma n p.1)=p.1 :=
        bnc01_common_centre hn hvStar (hp.1.1.2.trans hS)
      refine ⟨hp.1.1.1,hp.1.1.2,?_,hp.1.2.2⟩
      apply hm.le_iff_le.mp
      rw [hcentre]
      exact hp.2.2.2.1
    · intro hp
      have hcentre : H (B0.b0VGamma n p.1)=p.1 :=
        bnc01_common_centre hn hvStar (hp.2.1.trans hS)
      have hlo : B0.b0VGamma n uIn ≤ p.2 := by
        apply hm.le_iff_le.mp
        rw [hc]
        exact hp.1.trans (by rw [← hcentre]; exact hm.monotone hp.2.2.1)
      exact ⟨⟨⟨hp.1,hp.2.1⟩,hlo,hp.2.2.2⟩,
        hp.1,hp.2.1,by rw [← hcentre]; exact hm.monotone hp.2.2.1,
        hm.monotone hp.2.2.2⟩
  refine ⟨he,?_⟩
  have hcR := bn05_chart_from_diffeo ordConnected_Icc
    (show (Icc uIn uS).Nontrivial from
      ⟨uIn,⟨le_rfl,hu.le⟩,uS,⟨hu.le,le_rfl⟩,hu.ne⟩) hd hD
  rwa [he] at hcR

/-- Graph node BND-O1, source-coordinate regularity and physical
positivity. Pulling back one polygon
solution gives one classical solution on the actual old-V region.
Its positive outgoing derivative is derived with frozen within-domain
partials, at endpoints as well as at the interfaces. -/
theorem bndO1_source_representation {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn uS vStar B : ℝ} (hu : uIn < uS) (hS : uS ≤ vStar)
    (hvStar : vStar < 0) (hB : 0 ≤ B) {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ
      (kM uIn uS (bnc01CommonCoordinate n vStar B)) Ω r φ)
    (hp : ∀ p ∈ kM uIn uS (bnc01CommonCoordinate n vStar B),
      0 < partialV (kM uIn uS (bnc01CommonCoordinate n vStar B)) r p) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (B0.b0VGamma n uIn) B
    let R := bndRetainedOldV n uIn uS B
    IsDoubleNullSolution 3 Λ R (paperChartLapse J H Ω)
      (paperChartField H r) (paperChartField H φ) ∧
    (∀ p ∈ R, 0 < partialV R (paperChartField H r) p) := by
  intro H J R
  obtain ⟨he,hchart⟩ := bndO1_source_chart hn hu hS hvStar hB
  have hc := bn05_paper_representation (by rwa [he] : IsNullReparam 4 id id H
    (Function.invFunOn H J) (Icc uIn uS) (Icc uIn uS) J (Icc uIn (H B))
    (paperChartDomain (Icc uIn uS) J H (kM uIn uS (H B))) (kM uIn uS (H B))) hs
  rw [he] at hc
  refine ⟨hc,?_⟩
  intro p hpr
  have hd := partials_r_of_reparam (k := 3) hchart (by norm_num) hc.2.1
    (hc.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hpr
  have hmem := hchart.mem_image hpr
  have hξ := (hchart.mem hmem.1).2.2.2
  have hi := hchart.hg.symm.derivWithin_pos (by norm_num : 1 ≤ 4) hξ
  have ho := hp _ hmem.1
  rw [hd.2] at ho
  exact pos_of_mul_pos_right ho hi.le

/-- Graph node BND-O1, physical mass in the source chart
(GT-32): the source lapse has the actual
outgoing Jacobian, so the frozen Hawking mass is unchanged at every
point, including the centre and both interfaces. -/
theorem bndO1_source_mass {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn uS vStar B : ℝ} (hu : uIn < uS) (hS : uS ≤ vStar)
    (hvStar : vStar < 0) (hB : 0 ≤ B) {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ
      (kM uIn uS (bnc01CommonCoordinate n vStar B)) Ω r φ) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (B0.b0VGamma n uIn) B
    let K := kM uIn uS (H B)
    let S := bndRetainedOldV n uIn uS B
    ∀ p ∈ S, hawkingMass Λ S (paperChartLapse J H Ω) (paperChartField H r) p =
      hawkingMass Λ K Ω r (p.1,H p.2) := by
  intro H J K S p hp
  obtain ⟨he,hchart⟩ := bndO1_source_chart hn hu hS hvStar hB
  have hc := bn05_paper_representation (by rwa [he] : IsNullReparam 4 id id H
    (Function.invFunOn H J) (Icc uIn uS) (Icc uIn uS) J (Icc uIn (H B))
    (paperChartDomain (Icc uIn uS) J H K) K) hs
  rw [he] at hc
  have hΩ : ∀ q ∈ S, Ω (id q.1,H q.2)=
      paperChartLapse J H Ω q/(derivWithin id (Icc uIn uS) q.1*derivWithin H J q.2) := by
    intro q hq
    have hi : derivWithin (id : ℝ → ℝ) (Icc uIn uS) q.1=1 :=
      (hasDerivWithinAt_id q.1 _).derivWithin (uniqueDiffOn_Icc hu q.1 (hchart.sub hq).1)
    have hg : derivWithin H J q.2 ≠ 0 :=
      (hchart.hg.derivWithin_pos (by norm_num) (hchart.sub hq).2).ne'
    change Ω (q.1,H q.2)=
      (Ω (q.1,H q.2)*derivWithin H J q.2)/
        (derivWithin id (Icc uIn uS) q.1*derivWithin H J q.2)
    rw [hi,one_mul,mul_div_cancel_right₀ _ hg]
  exact (hawkingMass_sign_reparam hchart (fun _ _ => rfl)
    (fun _ _ => rfl) hΩ hc hp).1.symm

/-- Graph node BND-O1, full fixed-epsilon source implication.
The source DM datum is used on its actual common-coordinate polygon.
BND-POS supplies the radius bounds and GT-CONT-M fills that polygon;
the old-V solution, including both interfaces, is the explicit pullback
of the same maximal solution. The full BNASM-B2 conclusion includes
its supplementary natural-width exterior bound. -/
theorem bndO1_sourceChart_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn ε εFam vStar B η : ℝ} {a₀ : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (_hε : ε ∈ Ioo (0:ℝ) εFam)
    (hS : Elem.uEps ε ≤ vStar) (hvStar : vStar < 0) (hB : 0 ≤ B)
    (hdata : MixedData 3 Λ uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B) η
      (fun u => (1-ε)*a₀ u) XL Ω r φ)
    (hcone : ∀ t ∈ Icc (Elem.uEps ε) (bnc01CommonCoordinate n vStar B),
      0 < derivWithin (fun s => (XL s).1)
        (Icc (Elem.uEps ε) (bnc01CommonCoordinate n vStar B)) t)
    (d : BackwardDevelopment 3 Λ
      (kM uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B))
      (dataM uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B))
      centerLine (fun u => (1-ε)*a₀ u)
      (fun p => Real.exp (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).2.1)
      (fun p => (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).1)
      (fun p => (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d) :
    let H := bnc01CommonCoordinate n vStar
    let K := kM uIn (Elem.uEps ε) (H B)
    let S := bndRetainedOldV n uIn (Elem.uEps ε) B
    let J := Icc (B0.b0VGamma n uIn) B
    ∃ aN > 0, aN ≤ η ∧ ∀ P₄ : Set (ℝ × ℝ),
    (∃ M : ℝ,
      (∀ p ∈ d.domain \ mixedCollar uIn (Elem.uEps ε) (H B)
        (mixedCentreWidth Λ uIn (Elem.uEps ε) η (fun u => (1-ε)*a₀ u)/4) (aN/2),
        d.lapse p ≤ M) ∧
      (∀ p ∈ d.domain ∩ P₄, d.lapse p ≤ M)) →
    d.domain = K ∧
    IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar ∧
    IsDoubleNullSolution 3 Λ S (paperChartLapse J H d.lapse)
      (paperChartField H d.radius) (paperChartField H d.scalar) ∧
    (∀ V ∈ Icc (B0.b0VGamma n (Elem.uEps ε)) B,
      let p := (Elem.uEps ε,V)
      paperChartField H d.radius p = (XL (H V)).1 ∧
      paperChartLapse J H d.lapse p = Real.exp ((XL (H V)).2.1)*derivWithin H J V ∧
      paperChartField H d.scalar p = (XL (H V)).2.2) ∧
    (∀ p ∈ K ∩ centerLine,
      d.radius p=0 ∧ d.lapse p=1 ∧ partialV K d.radius p=1/2 ∧
      hawkingMass Λ K d.lapse d.radius p=0 ∧ d.scalar p=(1-ε)*a₀ p.1) ∧
    (∀ u ∈ Icc uIn (Elem.uEps ε),
      let p := (u,B0.b0VGamma n u)
      paperChartField H d.radius p=0 ∧ paperChartField H d.scalar p=(1-ε)*a₀ u ∧
      hawkingMass Λ S (paperChartLapse J H d.lapse) (paperChartField H d.radius) p=0) ∧
    (∃ c₀ > 0, ∀ p ∈ K,
      c₀ ≤ partialV K d.radius p ∧ c₀*(p.2-p.1) ≤ d.radius p) ∧
    (∀ p ∈ S, 0 < partialV S (paperChartField H d.radius) p) ∧
    (∀ p ∈ S, B0.b0VGamma n p.1 < p.2 → 0 < paperChartField H d.radius p) ∧
    (∃ M : ℝ, ∀ p ∈ d.domain ∩ P₄, d.lapse p ≤ M) := by
  intro H K S J
  obtain ⟨aN,haN,haNη,hCont⟩ := bndO1_polygon_of_inputs hΛ hdata hcone d hmax
  refine ⟨aN,haN,haNη,?_⟩
  intro P₄ hBnasmB2
  obtain ⟨he,hs,hd,hc,hrpos,⟨c₀,hc₀,hbound⟩,hP₄⟩ := hCont P₄ hBnasmB2
  have hn1 : 1 ≤ n := by omega
  have hpos : ∀ p ∈ K, 0 < partialV K d.radius p :=
    fun p hp => hc₀.trans_le (hbound p hp).1
  obtain ⟨hsV,hposV⟩ := bndO1_source_representation hn1 hdata.u_lt hS hvStar hB hs hpos
  obtain ⟨hdom,hchart⟩ := bndO1_source_chart hn1 hdata.u_lt hS hvStar hB
  have hm : StrictMono H := (bnc01_common_smooth hn1 hvStar).2.1
  have hcentre : H (B0.b0VGamma n (Elem.uEps ε))=Elem.uEps ε :=
    bnc01_common_centre hn1 hvStar hS
  refine ⟨he,hs,hsV,?_,hc,?_,⟨c₀,hc₀,hbound⟩,hposV,?_,hP₄⟩
  · intro V hV p
    have hξ : H V ∈ Icc (Elem.uEps ε) (H B) :=
      ⟨by rw [← hcentre]; exact hm.monotone hV.1,hm.monotone hV.2⟩
    have hp : (Elem.uEps ε,H V) ∈ dataM uIn (Elem.uEps ε) (H B) :=
      Or.inr ⟨rfl,hξ⟩
    have heq : mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL
        (Elem.uEps ε,H V)=XL (H V) := by simp [mixedDatum]
    refine ⟨?_,?_,?_⟩
    · exact (hd.2.1 hp).trans (congrArg Prod.fst heq)
    · change d.lapse (Elem.uEps ε,H V)*derivWithin H J V = _
      exact congrArg (fun z : ℝ => z*derivWithin H J V)
        (by simpa [mixedDatum] using hd.1 hp)
    · exact (hd.2.2 hp).trans (congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) heq)
  · intro u hu p
    have hcu : H (B0.b0VGamma n u)=u :=
      bnc01_common_centre hn1 hvStar (hu.2.trans hS)
    have hpS : p ∈ S := ⟨hu.1,hu.2,le_rfl,
      (B0.b0Vchart_neg (hu.2.trans_lt (hS.trans_lt hvStar))).le.trans hB⟩
    have hpK : (u,u) ∈ K ∩ centerLine := by
      have hh := (hchart.mem_image hpS).1
      change (u,H (B0.b0VGamma n u)) ∈ K at hh
      rw [hcu] at hh
      exact ⟨hh,rfl⟩
    have hc' := hc (u,u) hpK
    have hm := bndO1_source_mass hn1 hdata.u_lt hS hvStar hB hs p hpS
    change hawkingMass Λ S (paperChartLapse J H d.lapse) (paperChartField H d.radius) p =
      hawkingMass Λ K d.lapse d.radius (u,H (B0.b0VGamma n u)) at hm
    rw [hcu,hc'.2.2.2.1] at hm
    refine ⟨?_,?_,hm⟩
    · change d.radius (u,H (B0.b0VGamma n u))=0
      rw [hcu]
      exact hc'.1
    · change d.scalar (u,H (B0.b0VGamma n u))=(1-ε)*a₀ u
      rw [hcu]
      exact hc'.2.2.2.2
  · intro p hp hstrict
    have hF := (hchart.mem_image hp).1
    apply hrpos _ hF
    change p.1 ≠ H p.2
    have hcp : H (B0.b0VGamma n p.1)=p.1 :=
      bnc01_common_centre hn1 hvStar (hp.2.1.trans hS)
    exact (by rw [← hcp]; exact (hm hstrict).ne)

end CriticalCollapse.BnChainA
