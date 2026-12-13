module

public import CriticalCollapse.Proofs.Skel.SEAM_C3_S1
public import CriticalCollapse.Proofs.FrontierSeam.RegionISeam
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.FrontierSIDES.Source
public import CriticalCollapse.Proofs.FrontierS5.PositiveRadius
public import CriticalCollapse.Proofs.FrontierS5.StripGeometry

@[expose] public section

namespace CriticalCollapse.FrontierS5

open Set Filter Geom B0 B0x287 NCData Elem EpsChainB GammaCe Ri211 Rrx294
  RrChainA RrChainB RrChainC LocRi191 FrontierSeam
open scoped Topology

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4). Restriction preserves
the limits of the common within-domain jets on either open side. -/
private theorem tendsto_restrictedJet
    {S D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {i j : ℕ}
    (hDS : D ⊆ S) (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hp : p ∈ S)
    (hf : ContDiffOn ℝ (i+j : ℕ) f S) :
    Tendsto ((partialU D)^[i] ((partialV D)^[j] f)) (𝓝[D] p)
      (𝓝 (((partialU S)^[i] ((partialV S)^[j] f)) p)) := by
  have hV := Calc.contDiffOn_iterate_partialV hS j i hf
  have hUV := GGGou2.contDiffOn_iterate_partialU hS i 0 (by simpa using hV)
  apply ((hUV.continuousOn p hp).mono hDS).congr'
  filter_upwards [self_mem_nhdsWithin (a := p) (s := D)] with q hq
  exact (NonColl.mainNoncollapsing_mixedJetRestrict hDS hD hS i j hf hq).symm

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §§2.2, 2.4). On the prescribed
first-strip solution, the physical scalar and log-lapse jets through
order three and the pure outgoing radius jets through order four
extend across the seam, with the endpoint convention of the skeleton. -/
theorem seamC3S1 : CriticalCollapse.Skel.SEAM_C3_S1 := by
  intro n Λ hn hΛ A hA hRR U e _C _hC _sides uIn hu V₀ hV₀ Ωb rb φb hSb hCb eps he
    c t G B Ω r φ hSol hCenter hCone _source _z _hz _hSourceD _hSourceG
    _hSourceΩ _hSourceR _hSourceφ _d _b _m _σ _Vend _J _H₀ _H _P _hH _hMaps
    δ _r₀ _u₀ _v₀ hδ _hr₀ _hu₀ _hv₀ Q _hQ _hLower
  have heCap : e ≤ (1:ℝ)/16 := hRR.choose_spec.2.choose_spec.2.1
  have he1 : eps < 1 := (he.2.trans_le (min_le_left _ _)).trans_le
    (heCap.trans (by norm_num))
  have hc : cEps c eps ≠ 0 := by
    change (1-eps)*b0c n ≠ 0
    exact mul_ne_zero (sub_ne_zero.mpr he1.ne') (b0Par_c_pos n hn).ne'
  let X := epsilonSeam c Λ eps
  let K := kM uIn t X
  let L := fun p => Real.log (Ω p)
  have ht : t < 0 := uEps_neg he.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hB1⟩ :=
    hRR.choose_spec.2.choose_spec.2.2
  obtain ⟨η,XL,Ωm,rm,φm,hMix,dev,_,hGU,hGD,hCenterD,hConeD,hKD,hBD,_,
    _,_,_,_,_,src,_,_,_,hSG,_,hSR,_,_⟩ :=
    hB1 uIn hu V₀ hV₀ Ωb rb φb hSb hCb eps he
  have hIn : uIn < t := hMix.u_lt
  have htX : t < X := src.hab
  have hGK : G ⊆ K := fun p hp => dev.sub (hGD hp)
  have hBK : B ⊆ K := fun p hp => dev.sub (hBD hp)
  obtain ⟨hUnion,hAxis⟩ := mixedDomainOfStrip hΛ hc he.1 hBK
  change G ∪ B = K at hUnion
  have hSolK : IsDoubleNullSolution 2 Λ K Ω r φ := hUnion ▸ hSol
  have hDevDomain : dev.domain = K := Subset.antisymm dev.sub hKD
  have hDevK : IsDoubleNullSolution 3 Λ K dev.lapse dev.radius dev.scalar :=
    hDevDomain ▸ dev.solution
  have hSolG := Model2.isDoubleNullSolution_mono hSolK hGK hGU
  have hDevG := Model2.isDoubleNullSolution_mono hDevK hGK hGU
  change src.domainEps = G at hSG
  change EqOn dev.radius src.radiusEps G at hSR
  have hConeG (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ G :=
    hSG ▸ src.coneEps v hv
  have hPosConeG (v : ℝ) (hv : v ∈ Icc t X) :
      0 < partialV G dev.radius (t,v) := by
    rw [DoubleNull.partialV_congr hSR (hConeG v hv),← hSG,src.dRadius_eq hv]
    exact src.dRadius_pos v hv
  have hAgreeG := prescribedRegionI_eq_of_C2 hΛ ht hIn.le htX hSolG
    (gtContU_solution_two hDevG) hCenter hCenterD
    (fun v hv => (hCone v (hConeG v hv)).1.trans (hConeD v (hConeG v hv)).1.symm)
    (fun v hv => (hCone v (hConeG v hv)).2.trans (hConeD v (hConeG v hv)).2.symm)
    hPosConeG
  have centerData {O R F : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ K O R F)
      (hC : HasCenterData G (phiCenterLog (cEps c eps)) O R F) (u : ℝ) (hu : u ∈ Icc uIn t) :
      R (u,u) = 0 ∧ partialV K R (u,u) = 1/2 ∧ O (u,u) = 1 ∧
        F (u,u) = phiCenterLog (cEps c eps) u := by
    have hAG := hAxis u hu
    have hD := hC.2 (u,u) hAG rfl
    refine ⟨(hC.1 (u,u) hAG).2.mpr rfl,?_,hD.2.2.2.2.1,hD.2.1⟩
    rw [← Model2.partialV_subset hGK hGU hAG
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hGK hAG))]
    exact hD.1
  have hCenterK := centerData hSolK hCenter
  have hCenterDevK := centerData (gtContU_solution_two hDevK) hCenterD
  have hConeV (v : ℝ) (hv : v ∈ Icc t X) : 0 < partialV K r (t,v) := by
    have hp := hConeG v hv
    have hEq : EqOn r dev.radius G := fun q hq => (hAgreeG q hq).2.1
    rw [← Model2.partialV_subset hGK hGU hp
      (hSolK.2.2.2.1.differentiableOn (by norm_num) _ (hGK hp)),
      DoubleNull.partialV_congr hEq hp]
    exact hPosConeG v hv
  have hPos := positiveRadiusOfCone hΛ.le hSolK
    (fun u hu => ⟨(hCenterK u hu).1,(hCenterK u hu).2.1⟩) hConeV
  obtain ⟨hΩK,hrK,hφK⟩ := Bnc181.bnc04p_core hΛ hIn htX hSolK
    (gtContU_solution_two hDevK) (fun p hp hne => hPos p hp (lt_of_le_of_ne hp.2.2.1 hne))
    (fun p hp hne => dev.positive p (hKD hp) hne)
    (fun u hu => (hCenterK u hu).1) (fun u hu => (hCenterDevK u hu).1)
    (fun u hu => (hCenterK u hu).2.1) (fun u hu => (hCenterDevK u hu).2.1)
    (fun u hu => (hCenterK u hu).2.2.1) (fun u hu => (hCenterDevK u hu).2.2.1)
    (fun u hu => (hCenterK u hu).2.2.2) (fun u hu => (hCenterDevK u hu).2.2.2)
    (fun v hv => hAgreeG (t,v) (hConeG v hv))
  have hΩ : ContDiffOn ℝ 3 Ω K := hDevK.2.2.1.congr hΩK
  have hr : ContDiffOn ℝ 4 r K := hDevK.2.2.2.1.congr hrK
  have hφ : ContDiffOn ℝ 3 φ K := hDevK.2.2.2.2.1.congr hφK
  have hL : ContDiffOn ℝ 3 L K := hΩ.log (fun p hp => (hSolK.2.2.2.2.2.1 p hp).ne')
  by_cases hLo : vCurveEps c Λ eps uIn ≤ t
  · let d := min δ ((X-t)/2)
    have hd : 0 < d := lt_min hδ (by linarith)
    have hHi : t+d < X := by
      have hdX : d ≤ (X-t)/2 := min_le_right _ _
      linarith
    refine ⟨d,⟨hd,min_le_left _ _⟩,?_⟩
    intro S logΩ left right
    have hSK : S ⊆ K := inter_subset_left.trans hBK
    have hSU : UniqueDiffOn ℝ S := stripBandUniqueDiff hΛ hc he.1 hIn.le hd hLo hHi
    have hrS := hr.mono hSK
    have hφS := hφ.mono hSK
    have hLS := hL.mono hSK
    refine ⟨hrS.of_le (by norm_num),hφS,hLS,?_⟩
    intro D hD p hp
    have hp' : p.2 = t := hp.2
    have hpS : p ∈ S := ⟨hp.1,by
      change p.2 ∈ Icc (t-d) (t+d)
      rw [hp']
      exact ⟨by linarith,by linarith⟩⟩
    have hSides : D = left ∨ D = right := by simpa only [mem_insert_iff,mem_singleton_iff] using hD
    have hDS : D ⊆ S := hSides.elim (fun h => h ▸ inter_subset_left)
      (fun h => h ▸ inter_subset_left)
    have hDU : UniqueDiffOn ℝ D := by
      rcases hSides with rfl | rfl
      · exact hSU.inter (isOpen_Iio.preimage continuous_snd)
      · exact hSU.inter (isOpen_Ioi.preimage continuous_snd)
    have jet {f : ℝ × ℝ → ℝ} {i j : ℕ} (hf : ContDiffOn ℝ (i+j : ℕ) f S) :=
      tendsto_restrictedJet hDS hDU hSU hpS hf
    refine ⟨?_,?_,?_⟩
    · intro k _ hk
      exact ⟨jet (i := 0) (j := k) (hφS.of_le (by exact_mod_cast (show 0+k ≤ 3 by omega))),
        jet (i := 0) (j := k) (hLS.of_le (by exact_mod_cast (show 0+k ≤ 3 by omega)))⟩
    · intro k _ hk
      exact jet (i := 0) (j := k) (hrS.of_le (by exact_mod_cast (show 0+k ≤ 4 by omega)))
    · intro i j hij
      exact ⟨jet (i := i) (j := j) (hrS.of_le (by exact_mod_cast (show i+j ≤ 4 by omega))),
        jet (i := i) (j := j) (hφS.of_le (by exact_mod_cast hij)),
        jet (i := i) (j := j) (hLS.of_le (by exact_mod_cast hij))⟩
  · have hBLower (p : ℝ × ℝ) (hp : p ∈ B) : vCurveEps c Λ eps uIn ≤ p.2 :=
      ((rr64bW_curveStrictMono hΛ hc).monotoneOn (hIn.le.trans ht.le)
        (hp.1.2.1.trans ht.le) hp.1.1).trans hp.1.2.2.1
    refine ⟨δ,⟨hδ,le_rfl⟩,?_⟩
    intro S logΩ left right
    have hSK : S ⊆ K := inter_subset_left.trans hBK
    refine ⟨(hr.mono hSK).of_le (by norm_num),hφ.mono hSK,hL.mono hSK,?_⟩
    intro D _ p hp
    have hpt : p.2 = t := hp.2
    exact (hLo (hpt ▸ hBLower p hp.1)).elim

end CriticalCollapse.FrontierS5
