module

public import CriticalCollapse.Proofs.RrChainA.ClippedFifthOnRegion
public import CriticalCollapse.Proofs.RrChainA.ClippedCubicScalar
public import CriticalCollapse.Proofs.RrChainA.ImprovedWeightedWave
public import CriticalCollapse.Proofs.RrChainA.ImprovedFirstScalar
public import CriticalCollapse.Proofs.RrChainA.ImprovedConeWeightedScalar
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarCentreJets
public import CriticalCollapse.Proofs.RrChainA.ImprovedScalarForcingSource
public import CriticalCollapse.Proofs.RrChainA.ImprovedConeFlux
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarCarrier
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294

/-- K4a on the prescribed Region I development, with uniform forcing
and improved energy coefficients selected before the cone and epsilon. -/
theorem r63b4_clippedFifthEnergy_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ BW > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let Z := fun q : ℝ × ℝ => |q.1|^(ce^2-1/2)*|q.2|^(-ce^2-1/2)
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ ∧ HasCenterData G (phiCenterLog ce) Ω r φ ∧
      (∀ v, (a,v) ∈ G →
        r (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      ∀ p ∈ G,
        |scalarForcing G r ce p| ≤ B*(r p)^2*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)) ∧
        clippedEnergy7 G (fun q => φ q-phi ce q) p.1 p.2 a ≤
          B*(r p)^5*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2))^2 ∧
        |φ p-phi ce p| ≤ 32*B*(r p)^3*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)) ∧
        (p.1 < p.2 → |partialU G (partialV G (weightedScalar r φ ce)) p| ≤
          (7*B+8*|Λ| *B^2)*r p*Real.sqrt (r p)*Z p) ∧
        |partialU G (fun q => φ q-phi ce q) p| ≤ BW*(r p)^2*Z p ∧
        |partialV G (fun q => φ q-phi ce q) p| ≤ BW*(r p)^2*Z p := by
  obtain ⟨C₀,hC₀,U₀,hU₀,e₀,he₀,he₀cap,H₀⟩ := r63b3_source hn hΛ
  obtain ⟨F,hF,UF,hUF,eF,heF,_,HF⟩ := r63b4_improvedScalarForcing_source hn hΛ
  obtain ⟨J,hJ,UJ,hUJ,eJ,heJ,_,HJ⟩ := r63b4_improvedConeFluxWeight hn hΛ
  obtain ⟨UC,hUC,eC,heC,_,HC⟩ := r63b4_sourceConeCarrier hn hΛ
  obtain ⟨UZ,hUZ,eZ,heZ,_,HZ⟩ := r63b4_clippedScalarCentreJets hn hΛ
  obtain ⟨JW,hJW,UW,hUW,eW,heW,_,HW⟩ := r63b4_improvedConeWeightedScalarBound hn hΛ
  obtain ⟨UO,hUO,HO⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let C := 1+16*C₀+F
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform (C := C) (F := 0) hn hΛ hC.le le_rfl
  let U := min U₀ (min UF (min UJ (min UC (min UZ (min US (min UW UO))))))
  let e := min e₀ (min eF (min eJ (min eC (min eZ eW))))
  let B := 1+C₀+F+2*(J+128*C^2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by dsimp [B]; linarith only [hC₀,hF,hJ,sq_nonneg C]
  let BW := JW+4*(7*B+8*|Λ| *B^2)+16*B
  have hBW : 0 < BW := by dsimp [BW]; positivity
  refine ⟨B,hB,BW,hBW,U,by dsimp [U]; have := hUO.1; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans he₀cap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce Z
  simp only [U,le_min_iff] at hU
  obtain ⟨hU₀,hUF',hUJ',hUC',hUZ',hUS',hUW',hUO'⟩ := hU
  have he' : eps < e₀ ∧ eps < eF ∧ eps < eJ ∧ eps < eC ∧ eps < eZ ∧ eps < eW := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨he₀',heF',heJ',heC',heZ',heW'⟩ := he'
  obtain ⟨Ω,r,φ,hs,hd,htrace,HR⟩ := H₀ c hc uIn hu hU₀ eps he he₀' hi
  obtain ⟨Ω',r',φ',hs',hd',htrace',HF'⟩ := HF c hc uIn hu hUF' eps he heF' hi
  obtain ⟨D,hD,hDE,_hDΩ,hDr,hDφ,hdD⟩ :=
    HC c hc uIn hu hUC' eps he heC' hi Ω r φ hs hd htrace
  have h16 : eps < 1/16 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact (he₀'.trans_le he₀cap).trans_le
      ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
        (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have huBox : uIn ∈ Ico (-UO) 0 := ⟨by rw [abs_of_neg hu] at hUO'; linarith only [hUO'],hu⟩
  have hu1 : -1 < uIn := by linarith only [huBox.1,hUO.2]
  have he1 := (bn01_between_iff hu hu1 he).1 ⟨hi,uEps_neg he⟩
  have hClosure := (HO c hc uIn huBox eps ⟨he,lt_min h16 he1⟩).2.2
  let K := curveCoeffEps c Λ eps
  have hps := r63b3srcClipped_epsParameters8 hn hΛ hc he.le h16.le
  obtain ⟨hc₀,hc₁,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hps
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc₀])
  have ha : a < 0 := uEps_neg he
  have hGk : G ⊆ regionK (ce^2) K uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 : G ⊆ D0 := hGk.trans (regionK_subset_D0 hK)
  let top := vCurveEps c Λ eps a
  have htop : a < top := D.hab
  have hEdge (v : ℝ) (hv : v ∈ Icc a top) : (a,v) ∈ G := ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hEq := r63b4_prescribedRegionI_eq hΛ ha hi.le htop hs' hs hd' hd
    (fun v hv => (htrace' v (hEdge v hv)).1.trans (htrace v (hEdge v hv)).1.symm)
    (fun v hv => (htrace' v (hEdge v hv)).2.trans (htrace v (hEdge v hv)).2.symm)
    (fun v hv => (by
      have hh := (HR (a,v) (hEdge v hv)).2.2.2.1
      linarith only [hh] : 0 < partialV G r (a,v)))
  have hEqR : EqOn r' r G := fun p hp => (hEq p hp).2.1
  have hForce (p : ℝ × ℝ) (hp : p ∈ G) :
      |scalarForcing G r ce p| ≤ F*(r p)^2*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)) := by
    have hh := HF' p hp
    rw [show scalarForcing G r' ce p = scalarForcing G r ce p by
      simp only [scalarForcing,hEqR hp,partialU_congr hEqR hp,partialV_congr hEqR hp],
      hEqR hp] at hh
    exact hh
  have hrows (p : ℝ × ℝ) (hp : p ∈ G) :
      (p.2-p.1)/4 ≤ r p ∧ r p ≤ |p.1| ∧
      |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(ce^2) ∧
      |partialU G r p+1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(ce^2) := by
    obtain ⟨_,_,_,_,_,hlo,hhi,_,_,_,_,_,_,hv,_,hu',_⟩ := HR p hp
    have hv0 := (hG0 hp).2
    have hu0 := (hG0 hp).1.trans_lt hv0
    have hr := (hd.1 p hp).1
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr (hG0 hp).1)
      (show p.2-p.1 ≤ 4*r p by linarith only [hlo]) 2
    have hm : C₀*((p.2-p.1)^2*(|p.1|/|p.2|)^(ce^2)) ≤
        C*(r p)^2*(|p.1|/|p.2|)^(ce^2) := by
      calc
        _ ≤ C₀*((4*r p)^2*(|p.1|/|p.2|)^(ce^2)) := by gcongr
        _ = (16*C₀)*(r p)^2*(|p.1|/|p.2|)^(ce^2) := by ring
        _ ≤ _ := by
          have hc' : 16*C₀ ≤ C := by dsimp [C]; linarith only [hF]
          gcongr
    refine ⟨hlo,?_,hv.trans hm,hu'.trans
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) hC₀.le).trans hm)⟩
    rw [abs_of_neg hu0]
    linarith only [hhi,hv0,hu0]
  have hSmall (p : ℝ × ℝ) (hp : p ∈ G) :
      C*(r p)^2*(|p.1|/|p.2|)^(ce^2) ≤ 1/64 := by
    have hcut := ((HS (ce^2) K hps).2.2.2.2.1 |uIn| (abs_pos.mpr hu.ne) hUS').2.1
    have hr := (hd.1 p hp).1
    have hrU := (hrows p hp).2.1
    exact le_trans (by gcongr)
      (riaEs_region_small (sq_nonneg ce) hc₁ hK hC.le hu hcut (hGk hp))
  have hCone (p : ℝ × ℝ) (hp : p ∈ G) :
      (∫ t in min p.2 a..p.2, (partialV G (fun q => φ q-phi ce q) (min p.2 a,t))^2) ≤
        J*improvedWeight (ce^2) r p := by
    have hpTop : p.2 ≤ top := (r63b3_regionIEps_compactPast ha).2.1 hp |>.2.2.2
    have hh := HJ c eps uIn top hc he heJ'.le hu hUJ' D hD hdD
      (hDE.symm ▸ hG0) p hp hpTop (r p) (hrows p hp).1
    rw [hDE,hDφ] at hh
    refine hh.trans_eq ?_
    unfold improvedWeight
    rw [mul_pow,← Real.rpow_natCast (|p.1|^(ce^2-1/2)) 2,
      ← Real.rpow_natCast (|p.2|^(-ce^2-1/2)) 2,
      ← Real.rpow_mul (abs_nonneg p.1),← Real.rpow_mul (abs_nonneg p.2)]
    norm_num only [Nat.cast_ofNat]
    rw [show (ce^2-1/2)*(2:ℝ) = 2*ce^2-1 by ring,
      show (-ce^2-1/2)*(2:ℝ) = -2*ce^2-1 by ring]
    ring
  have HE := r63b4_clippedFifthEnergyOnRegion
    (show 1/2 ≤ ce^2 by linarith only [hc₀]) hC.le hJ.le hs hd hG0
    (fun _ hp => hp.2.1) (fun _ hp _ hq => r63b3srcClipped_epsContainment7 ha hp hq)
    (fun p hp => (hrows p hp).1) hSmall
    (fun p hp => (hrows p hp).2.2.1) (fun p hp => (hrows p hp).2.2.2)
    (fun p hp => (hForce p hp).trans (by
      have hFC : F ≤ 4*C := by dsimp [C]; linarith only [hC₀,hF]
      gcongr))
    (HZ c hc uIn hu hUZ' eps he heZ' hi Ω r φ hs hd) hCone
  let f := fun q => φ q-phi ce q
  have hzero (p : ℝ × ℝ) (hp : p ∈ G) (h : p.1 = p.2) : f p = 0 := by
    have hpp : p = (p.1,p.1) := Prod.ext rfl h.symm
    change φ p-phi ce p = 0
    have hh := (hd.2 p hp h).2.1
    rw [hpp] at hh ⊢
    rw [hh]
    rw [(garfExact_centre ce p.1 ((hG0 hp).1.trans_lt (hG0 hp).2)).2.2.2.1]
    change phiCenterLog ce p.1 - (-ce* Real.log (-p.1)) = 0
    simp only [phiCenterLog,sub_self]
  have hLocal (p : ℝ × ℝ) (hp : p ∈ G) :
      |scalarForcing G r ce p| ≤ B*(r p)^2*Z p ∧
      clippedEnergy7 G f p.1 p.2 a ≤ B*(r p)^5*(Z p)^2 ∧
      |f p| ≤ 32*B*(r p)^3*Z p ∧
      (p.1 < p.2 → |partialU G (partialV G (weightedScalar r φ ce)) p| ≤
        (7*B+8*|Λ| *B^2)*r p*Real.sqrt (r p)*Z p) := by
    have hr := (hd.1 p hp).1
    have hFB : F ≤ B := by dsimp [B]; linarith only [hC₀,hJ,sq_nonneg C]
    have hEB : 2*(J+128*C^2) ≤ B := by dsimp [B]; linarith only [hC₀,hF]
    have hZ : 0 ≤ Z p := by dsimp [Z]; positivity
    have hEnergy : clippedEnergy7 G (fun q => φ q-phi ce q) p.1 p.2 a ≤ B*(r p)^5*(Z p)^2 := by
      refine (HE p hp).trans ?_
      unfold improvedWeight
      change 2*(J+128*C^2)*((r p)^5*(Z p)^2) ≤ B*(r p)^5*(Z p)^2
      calc
        _ ≤ B*((r p)^5*(Z p)^2) := by gcongr
        _ = _ := by ring

    have hf : ContDiffOn ℝ 2 f G := (hs.2.2.2.2.1.of_le (by norm_num)).sub
      (((garfExact_smooth ce).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi ce) D0).mono hG0)
    have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G :=
      ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
    have hdiag := hseg p.1 ⟨le_rfl,(hG0 hp).1⟩
    have hz := hzero _ hdiag rfl
    have hcoef : B ≤ 256*B^2 := by
      have hh := mul_nonneg hB.le (show 0 ≤ 256*B-1 by linarith only [hB1])
      nlinarith only [hh]
    have hCubic := r63b4_cubicScalarOfClippedEnergy hs.2.1 hf (hG0 hp).1 hp.2.1 hr hB.le hZ hseg hz
      (by linarith only [(hrows p hp).1]) (hEnergy.trans (by gcongr))
    refine ⟨(hForce p hp).trans (by gcongr),hEnergy,hCubic,?_⟩
    intro hlt
    have hrp : 0 < r p := by linarith only [hlt,(hrows p hp).1]
    have hUerr := (hrows p hp).2.2.2.trans (hSmall p hp)
    have hVerr := (hrows p hp).2.2.1.trans (hSmall p hp)
    have hrU := abs_le.mpr (show -(3/4 : ℝ) ≤ partialU G r p ∧ partialU G r p ≤ 3/4 from
      ⟨by linarith only [(abs_le.mp hUerr).1],by linarith only [(abs_le.mp hUerr).2]⟩)
    have hrV := abs_le.mpr (show -(3/4 : ℝ) ≤ partialV G r p ∧ partialV G r p ≤ 3/4 from
      ⟨by linarith only [(abs_le.mp hVerr).1],by linarith only [(abs_le.mp hVerr).2]⟩)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hΩ₀,_⟩ := HR p hp
    have hB₀ : C₀ ≤ B := by dsimp [B]; linarith only [hF,hJ,sq_nonneg C]
    let X := (|p.1|/|p.2|)^(ce^2)
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hΩ : Ω p ≤ B*X := hΩ₀.trans (mul_le_mul_of_nonneg_right hB₀ hX)
    have hCX : C*(r p)^2*X ≤ 1/64 := hSmall p hp
    have hSmall' : (r p)^2*X ≤ 1 := by
      have hcr : 1 ≤ C := by dsimp [C]; linarith only [hC₀,hF]
      nlinarith only [hCX,mul_nonneg (sub_nonneg.mpr hcr) (show 0 ≤ (r p)^2*X by positivity)]
    exact r63b4_improvedWeightedWave (LocRi191.gtContU_solution_two hs) hp hG0 hlt hrp
      hB.le hrU hrV hΩ hSmall' ((hForce p hp).trans (by
        have hb : F ≤ 4*B := by linarith only [hFB,hB]
        gcongr)) hCubic

  refine ⟨Ω,r,φ,hs,hd,htrace,?_⟩
  intro p hp
  obtain ⟨hF',hE',hCubic,hMixed⟩ := hLocal p hp
  refine ⟨hF',hE',hCubic,hMixed,?_⟩
  have hJt := HZ c hc uIn hu hUZ' eps he heZ' hi Ω r φ hs hd
  have hGap := (hG0 hp).1
  rcases hGap.lt_or_eq with hlt | hdiag
  · have hPast : clippedDelta7 p.1 p.2 a ⊆ G := fun _ hq =>
      r63b3srcClipped_epsContainment7 ha hp hq
    have hR (q : ℝ × ℝ) (hq : q ∈ G) :
        (q.2-q.1)/4 ≤ r q ∧ partialU G r q ∈ Icc (-3/4) 0 ∧ partialV G r q ∈ Icc 0 (3/4) := by
      have hU := abs_le.mp ((hrows q hq).2.2.2.trans (hSmall q hq))
      have hV := abs_le.mp ((hrows q hq).2.2.1.trans (hSmall q hq))
      exact ⟨(hrows q hq).1,⟨by linarith only [hU.1],by linarith only [hU.2]⟩,
        ⟨by linarith only [hV.1],by linarith only [hV.2]⟩⟩
    have hCW (hAbove : a < p.2) :
        |partialV G (fun q => Real.sqrt (r q)*f q) (a,p.2)| ≤ JW*(r p)^2*Real.sqrt (r p)*Z p := by
      have hpTop : p.2 ≤ top := (r63b3_regionIEps_compactPast ha).2.1 hp |>.2.2.2
      have hh := HW c eps uIn top hc he heW'.le hu hUW' D hD hdD
        (hDE.symm ▸ hG0) p hp hAbove hpTop (r p) (hrows p hp).1
      rw [hDE,hDr,hDφ] at hh
      change |partialV G (weightedScalar r φ ce) (a,p.2)| ≤
        JW*((r p)^2*Real.sqrt (r p))*Z p at hh
      change |partialV G (weightedScalar r φ ce) (a,p.2)| ≤
        JW*(r p)^2*Real.sqrt (r p)*Z p
      simpa only [mul_assoc] using hh
    have hf : ContDiffOn ℝ 2 f G := (hs.2.2.2.2.1.of_le (by norm_num)).sub
      (((garfExact_smooth ce).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi ce) D0).mono hG0)
    have HFirst := r63b4_improvedFirstScalar hlt hp.2.1 (hG0 hp).2
      (show 1/2 ≤ ce^2 by linarith only [hc₀]) (show 0 ≤ 16*B by positivity)
      (show 0 ≤ 7*B+8*|Λ| *B^2 by positivity) hJW.le hs.2.1
      (hs.2.2.2.1.of_le (by norm_num)) hf hPast (hPast.trans hClosure)
      (fun q hq he => (hd.1 q (hPast hq)).2.mpr he)
      (fun q hq hr => hzero q hq ((hd.1 q hq).2.mp hr))
      (fun q hq => hR q (hPast hq))
      (fun q hq => by
        have hh := (hLocal q (hPast hq)).2.2.1
        convert hh using 1 <;> ring)
      (fun q hq => (hLocal q (hPast hq)).2.2.2) hCW
    have hpos : 0 ≤ (r p)^2*Z p := by dsimp [Z]; positivity
    exact ⟨HFirst.1.trans (by
      have hh := mul_le_mul_of_nonneg_right (show 4*(7*B+8*|Λ| *B^2)+16*B ≤ BW by
        dsimp [BW]; linarith only [hJW]) hpos
      nlinarith only [hh]),HFirst.2⟩
  · obtain ⟨u,v⟩ := p
    dsimp only at hdiag
    subst v
    obtain ⟨hU,hV,_,_⟩ := hJt u hp
    rw [hU,hV,abs_zero]
    have hZ : 0 ≤ Z (u,u) := by dsimp [Z]; positivity
    exact ⟨by positivity,by positivity⟩

end CriticalCollapse.RrChainA
