module

public import CriticalCollapse.Proofs.RrChainA.ClippedFifthSource
public import CriticalCollapse.Proofs.RrChainA.ImprovedScalarRefinement
public import CriticalCollapse.Proofs.RrChainA.RadiusSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294

/-- R63B-4 K4a–K4c, RR-63B-STEPS L214–216. The improved clipped
energy and all physical scalar rows hold on the same prescribed
development, with the two source minimum weights and centre values. -/
theorem r63b4_improvedScalar_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let Z := fun q : ℝ × ℝ => |q.1|^(ce^2-1/2)*|q.2|^(-ce^2-1/2)
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      let f := fun q => φ q-phi ce q
      IsDoubleNullSolution 3 Λ G Ω r φ ∧ HasCenterData G (phiCenterLog ce) Ω r φ ∧
      (∀ v, (a,v) ∈ G →
        r (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      ∀ p ∈ G,
        |scalarForcing G r ce p| ≤ B*(r p)^2*Z p ∧
        clippedEnergy7 G f p.1 p.2 a ≤ B*(r p)^5*(Z p)^2 ∧
        |f p| ≤ B*min ((r p)^3*Z p) ((r p)^2*Z p*|p.2|) ∧
        |partialU G f p| ≤ B*min ((r p)^2*Z p) (r p*Z p*|p.2|) ∧
        |partialV G f p| ≤ B*(r p)^2*Z p ∧
        |partialU G (partialV G f) p| ≤ B*r p*Z p := by
  obtain ⟨E,hE,W,hW,UE,hUE,eE,heE,hecap,HE⟩ := r63b4_clippedFifthEnergy_source hn hΛ
  obtain ⟨_,_,UR,hUR,_,_,_,_,eR,heR,_,_,HR⟩ := r63b5_source hn hΛ
  obtain ⟨UZ,hUZ,eZ,heZ,_,HZ⟩ := r63b4_clippedScalarCentreJets hn hΛ
  obtain ⟨UM,hUM,eM,heM,_,HM⟩ := r63b3_sourceMixedData hn hΛ
  obtain ⟨UO,hUO,HO⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let M := E/2+3*W/4
  let B := 32*E+4*W+4*M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 < B := by dsimp [B,M]; positivity
  let U := min UE (min UR (min UZ (min UM UO)))
  let e := min eE (min eR (min eZ eM))
  refine ⟨B,hB,U,by dsimp [U]; have := hUO.1; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce Z
  simp only [U,le_min_iff] at hU
  obtain ⟨hUE',hUR',hUZ',hUM',hUO'⟩ := hU
  have he' : eps < eE ∧ eps < eR ∧ eps < eZ ∧ eps < eM := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heE',heR',heZ',heM'⟩ := he'
  obtain ⟨Ω,r,φ,hs,hd,htrace,hRows⟩ := HE c hc uIn hu hUE' eps he heE' hi
  obtain ⟨Ω',r',φ',hs',hd',htrace',hRad⟩ := HR c hc uIn hu hUR' eps he heR' hi
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,eta,heta,_,_,_,hMixed⟩ :=
    HM c hc uIn hu hUM' eps he heM' hi
  let top := vCurveEps c Λ eps a
  have htop : a < top := (lt_add_of_pos_right _ heta).trans_le hMixed.eta_right
  have ha : a < 0 := uEps_neg he
  have hEdge (v : ℝ) (hv : v ∈ Icc a top) : (a,v) ∈ G := ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hEq := r63b4_prescribedRegionI_eq hΛ ha hi.le htop hs hs' hd hd'
    (fun v hv => (htrace v (hEdge v hv)).1.trans (htrace' v (hEdge v hv)).1.symm)
    (fun v hv => (htrace v (hEdge v hv)).2.trans (htrace' v (hEdge v hv)).2.symm)
    (fun v hv => (by
      have h := (hRad (a,v) (hEdge v hv)).1.1
      linarith only [h] : 0 < partialV G r' (a,v)))
  have hEqR : EqOn r r' G := fun p hp => (hEq p hp).2.1
  have h16 : eps < 1/16 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact (heE'.trans_le hecap).trans_le
      ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
        (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have huBox : uIn ∈ Ico (-UO) 0 := ⟨by rw [abs_of_neg hu] at hUO'; linarith only [hUO'],hu⟩
  have hu1 : -1 < uIn := by linarith only [huBox.1,hUO.2]
  have he1 := (bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩
  have hClosure := (HO c hc uIn huBox eps ⟨he,lt_min h16 he1⟩).2.2
  have hc₀ := (rrP_parameterShifts (rrP_sourceParameterBounds hn hc).1
    (rrP_sourceParameterBounds hn hc).2 he.le h16.le).2.2.2.1
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc₀])
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  have hSeg (p : ℝ × ℝ) (hp : p ∈ G) (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
      (p.1,t) ∈ G := ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hU (p : ℝ × ℝ) (hp : p ∈ G) : |partialU G r p| ≤ 3/4 := by
    rw [partialU_congr hEqR hp]
    have h := (hRad p hp).2.2.1
    exact abs_le.mpr ⟨by linarith only [h.2],by linarith only [h.1]⟩
  have hV (p : ℝ × ℝ) (hp : p ∈ G) : partialV G r p ∈ Icc 0 (3/4) := by
    rw [partialV_congr hEqR hp]
    have h := (hRad p hp).1
    exact ⟨(by norm_num : (0 : ℝ) ≤ 1/3).trans h.1,h.2⟩
  let f := fun q => φ q-phi ce q
  have hf : ContDiffOn ℝ 2 f G := (hs.2.2.2.2.1.of_le (by norm_num)).sub
    (((garfExact_smooth ce).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi ce) D0).mono hG0)
  have hJet := HZ c hc uIn hu hUZ' eps he heZ' hi Ω r φ hs hd
  have hJ (u : ℝ) (hu : (u,u) ∈ G) :
      partialU G f (u,u) = 0 ∧ partialU G (partialV G f) (u,u) = 0 :=
    ⟨(hJet u hu).1,by
      rw [partialU_partialV_comm hf hs.2.1 hu (hClosure hu)]
      exact (hJet u hu).2.2.1⟩
  have hRef := r63b4_refineScalarOnRegion hs hG0 hClosure hd hc₀.le hE.le hW.le
    (show 0 ≤ 32*E by positivity) hSeg hU hV hJ (fun p hp =>
      ⟨(hRows p hp).1,(hRows p hp).2.2.1,
        (hRows p hp).2.2.2.2.1,(hRows p hp).2.2.2.2.2⟩)
  have hLE : E ≤ B := by change E ≤ 32*E+4*W+4*M; linarith only [hE,hW,hM]
  have hLW : W ≤ B := by change W ≤ 32*E+4*W+4*M; linarith only [hE,hW,hM]
  have hLM : M ≤ B := by change M ≤ 32*E+4*W+4*M; linarith only [hE,hW,hM]
  refine ⟨Ω,r,φ,hs,hd,htrace,?_⟩
  intro p hp
  have hr := (hd.1 p hp).1
  have hZ : 0 ≤ Z p := by dsimp [Z]; positivity
  obtain ⟨h0,h1,h2,h3⟩ := hRef p hp
  exact ⟨(hRows p hp).1.trans (by gcongr),(hRows p hp).2.1.trans (by gcongr),
    h0,h1,h2.trans (by gcongr),h3.trans (by gcongr)⟩

end CriticalCollapse.RrChainA
