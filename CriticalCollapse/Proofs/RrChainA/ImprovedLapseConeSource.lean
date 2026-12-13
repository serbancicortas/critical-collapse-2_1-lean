module

public import CriticalCollapse.Proofs.RrChainA.ImprovedScalarFullSource
public import CriticalCollapse.Proofs.RrChainA.ImprovedLapseClosedWeights

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe

/-- R63B-4 K4d–K4e (RR-63B-STEPS L217–218), retaining the
prescribed radius and scalar trace and the bootstrap lapse comparison.
These identify the carrier when using the shifted K5d bound. -/
theorem r63b4_improvedLapseCone_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ J > 0, ∃ C ≥ 1, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      (∀ p ∈ G, D.OmegaEpsSq p ≤ C*(|p.1|/|p.2|)^(ce^2)) ∧
      let r := D.radiusEps
      let L := logLapseError D.OmegaEpsSq ce
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      ∀ p ∈ G,
        |partialV G L p-(if a < p.2 then h1 p.2 else 0)| ≤
          J*r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)) ∧
        |L p-(if a < p.2 then H p.2 else 0)| ≤
          4*J*r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2+1/2)) ∧
        |D.OmegaEpsSq p-lapse ce p| ≤
          C*(4*J)*r p*(|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2))+
          16*C*lapse ce p*|(if a < p.2 then H p.2 else 0)| := by
  obtain ⟨C₀,hC₀,U₀,hU₀,e₀,he₀,hecap,H₀⟩ := r63b3_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,_,HB⟩ := r63b4_improvedScalar_source hn hΛ
  obtain ⟨UC,hUC,eC,heC,_,HC⟩ := r63b4_sourceConeCarrier hn hΛ
  obtain ⟨E,hE,UE,hUE,eE,heE,_,HE⟩ := r63b4_improvedLapseClosedWeights hn hΛ
  let C := 1+C₀
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hC₀]
  have hCC : C₀ ≤ C := by dsimp [C]; linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform (C := C) (F := 0) hn hΛ hC0 le_rfl
  let J := E+(4/3)*B+4*B+4*B*B+2*|Λ| *C
  let U := min U₀ (min UB (min UC (min UE US)))
  let e := min e₀ (min eB (min eC eE))
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨J,hJ,C,hC,U,by dsimp [U]; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU' eps he he' hi a G ce
  simp only [U,le_min_iff] at hU'
  obtain ⟨hU₀',hUB',hUC',hUE',hUS'⟩ := hU'
  have he' : eps < e₀ ∧ eps < eB ∧ eps < eC ∧ eps < eE := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨he₀',heB',heC',heE'⟩ := he'
  obtain ⟨Ω,r,φ,hs,hd,htrace,HR⟩ := H₀ c hc uIn hu hU₀' eps he he₀' hi
  obtain ⟨Ω',r',φ',hs',hd',htrace',HScalar⟩ := HB c hc uIn hu hUB' eps he heB' hi
  obtain ⟨D,hDom,hDE,hDΩ,hDr,hDφ,hDB⟩ :=
    HC c hc uIn hu hUC' eps he heC' hi Ω r φ hs hd htrace
  have hdD : HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps := by
    simpa only [hDΩ,hDr,hDφ] using hd
  have ha := uEps_neg he
  have hTop : a < epsilonSeam c Λ eps := D.hab
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hEq := r63b4_prescribedRegionI_eq hΛ ha hi.le hTop hs' hs hd' hd
    (fun v hv => (htrace' v (hEdge v hv)).1.trans (htrace v (hEdge v hv)).1.symm)
    (fun v hv => (htrace' v (hEdge v hv)).2.trans (htrace v (hEdge v hv)).2.symm)
    (fun v hv => (by
      have hh := (HR (a,v) (hEdge v hv)).2.2.2.1
      linarith only [hh] : 0 < partialV G r (a,v)))
  have hEqPhi (q : ℝ × ℝ) (hq : q ∈ G) : φ' q = φ q := (hEq q hq).2.2
  have h16 : eps ≤ 1/16 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact (he₀'.le.trans hecap).trans
      ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
        (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  let K := curveCoeffEps c Λ eps
  have hps := r63b3srcClipped_epsParameters8 hn hΛ hc he.le h16
  obtain ⟨hc₀,hc₁,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hps
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc₀])
  have hGk : G ⊆ regionK (ce^2) K uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 : G ⊆ D0 := hGk.trans (regionK_subset_D0 hK)
  have hcut := ((HS (ce^2) K hps).2.2.2.2.1 |uIn| (abs_pos.mpr hu.ne) hUS').2.1
  have hSize (p : ℝ × ℝ) (hp : p ∈ G) :
      D.OmegaEpsSq p ≤ C*(|p.1|/|p.2|)^(ce^2) := by
    rw [hDΩ]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hOmega,_⟩ := HR p hp
    exact hOmega.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
  refine ⟨D,hDom,hDE,hDB,hdD,by simpa only [hDr,hDφ] using htrace,hSize,?_⟩
  apply HE c eps uIn hc he heE' hu hUE' hi D hDom hDE hDB hdD B hB.le B hB.le C hC
  intro p hp
  rw [hDr,hDφ,hDΩ]
  let X := (|p.1|/|p.2|)^(ce^2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hpp := hG0 hp
  have hu0 := hpp.1.trans_lt hpp.2
  have hR0 := (hd.1 p hp).1
  have hGap : 0 ≤ p.2-p.1 := sub_nonneg.mpr hpp.1
  have hg : p.2-p.1 ≤ |p.1| := by rw [abs_of_neg hu0]; linarith only [hpp.2]
  obtain ⟨_,_,_,hV,_,hr,hR,_,_,_,_,_,_,_,_,hU,_,_,_,_,hΩ,_⟩ := HR p hp
  have hrU : r p ≤ |p.1| := by rw [abs_of_neg hu0]; linarith only [hR,hpp.2,hu0]
  have hs' := riaEs_region_small (sq_nonneg ce) hc₁ hK hC0 hu hcut (hGk hp)
  have hSmall : (r p)^2*X ≤ 1 := by
    have hmul : (r p)^2*X ≤ C*|p.1|^2*X := by
      calc
        _ ≤ (|p.1|^2)*X := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hC) hX
    exact hmul.trans (hs'.trans (by norm_num))
  have hUneg : partialU G r p ≤ 0 := by
    have hBd : C₀*min ((p.2-p.1)^2*X) ((p.2-p.1)*|p.1|) ≤ C*|p.1|^2*X := by
      calc
        _ ≤ C₀*((p.2-p.1)^2*X) := mul_le_mul_of_nonneg_left (min_le_left _ _) hC₀.le
        _ ≤ C*(|p.1|^2*X) := by gcongr
        _ = _ := by ring
    have hn := (abs_le.mp (hU.trans (hBd.trans hs'))).2
    linarith only [hn]
  let f := fun q => φ q-phi ce q
  let f' := fun q => φ' q-phi ce q
  have hF : EqOn f' f G := fun q hq => by dsimp [f',f]; rw [hEqPhi q hq]
  obtain ⟨_,_,_,hfU,hfV,_⟩ := HScalar p hp
  let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
  change |partialU G f' p| ≤ B*min ((r' p)^2*Z) (r' p*Z*|p.2|) at hfU
  change |partialV G f' p| ≤ B*(r' p)^2*Z at hfV
  rw [(hEq p hp).2.1,partialU_congr hF hp] at hfU
  rw [(hEq p hp).2.1,partialV_congr hF hp] at hfV
  have hfU' := hfU.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le)
  refine ⟨hr,hrU,hSmall,hUneg,(by norm_num : (0:ℝ) ≤ 1/4).trans hV,
    hfV,?_,hΩ.trans (mul_le_mul_of_nonneg_right hCC hX)⟩
  change |partialU G f p| ≤ B*r p*Z*|p.2|
  simpa only [mul_assoc] using hfU'

end CriticalCollapse.RrChainA
