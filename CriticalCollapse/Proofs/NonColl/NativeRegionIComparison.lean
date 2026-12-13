module

public import CriticalCollapse.Proofs.NonColl.PhysicalLowerCharts
public import CriticalCollapse.Proofs.EpsChainB.RegionIIncomingOnPrescribedRegion
public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.Bnc181.RpLoc
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder
public import CriticalCollapse.Proofs.RiEps.EpsilonBondi
public import CriticalCollapse.Proofs.RiEps.BondiRadialChart
public import CriticalCollapse.Proofs.Ren227.Taylor

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Function B0 DoubleNull Elem Geom Gt36 LocRi191 NCData Ri211
  RiEps RrChainA RrChainB RrChainC

/-- The two radial derivatives in M4 are read on the ambient native domain,
including when the point is on the edge of a smaller comparison chart. -/
private theorem nativeBondiJetsOnSubregion
    {D S : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ} (hSD : S ⊆ D)
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S)
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hpos : ∀ p ∈ S, 0 < partialV S r p)
    (hInj : InjOn (bondiMap r) S)
    (hInv : ContDiffOn ℝ 2 (invFunOn (bondiMap r) S) (bondiMap r '' S))
    {p : ℝ × ℝ} (hp : p ∈ S) :
    let B := bondiMap r '' S
    let F := f ∘ invFunOn (bondiMap r) S
    F (bondiMap r p) = f p ∧
    partialV B F (bondiMap r p) = BdBondi.radial D r f p ∧
    partialV B (partialV B F) (bondiMap r p) =
      partialV D (partialV D f) p / (partialV D r p)^2 -
        partialV D (partialV D r) p * partialV D f p / (partialV D r p)^3 := by
  intro B F
  have hB := BdBondi.bdBondi_image_uniqueDiff hS
    ((hr.mono hSD).differentiableOn (by norm_num)) (fun q hq => (hpos q hq).ne')
  have hF : ContDiffOn ℝ 2 F B :=
    (hf.mono hSD).comp hInv (surjOn_image (bondiMap r) S).mapsTo_invFunOn
  have hEq : EqOn (fun q => F (bondiMap r q)) f S :=
    fun q hq => congrArg f (hInj.leftInvOn_invFunOn hq)
  have hFirst := BdBondi.bdBondi_radial_conversion hS hp
    ((hr.mono hSD).differentiableOn (by norm_num) p hp)
    (hF.differentiableOn (by norm_num) _ (mem_image_of_mem _ hp)) (hpos p hp).ne'
  have hSecond := bondiRadial_second_pullback hS hB (hr.mono hSD) (hf.mono hSD)
    hF hEq (fun q hq => (hpos q hq).ne') hp
  have hV (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g D) :
      partialV S g p = partialV D g p :=
    Model2.partialV_subset hSD hS hp (hg.differentiableOn (by norm_num) p (hSD hp))
  have hVV (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g D) :
      partialV S (partialV S g) p = partialV D (partialV D g) p := by
    simpa using Ren227.iterate_partialV_subset hSD hS hD hg (j := 2) le_rfl hp
  unfold BdBondi.radial at hFirst ⊢
  rw [DoubleNull.partialV_congr hEq hp, hV f hf, hV r hr] at hFirst
  rw [hV f hf, hV r hr, hVV f hf, hVV r hr] at hSecond
  exact ⟨hEq hp,hFirst.symm,hSecond⟩

/-- Proposition 6.2, M4 (TeX L.2399), on the Region I part of the native
incoming cone. For any prescribed lower solution, every Region I point has
a negative background partner. All three comparison rows use the full
lower and background domains for the within-domain derivatives. -/
theorem mainNoncollapsingProposition_nativeRegionIComparison
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∀ a ∈ Ico (-U) 0, ∃ C > 0,
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ (b0D a) Ω r φ →
      HasCenterData (b0D a) (phiCenterLog (b0c n)) Ω r φ →
      ∀ ε ∈ Ioo 0 (min e (eps1 a)),
      let c := b0c n
      let t := uEps ε
      let s := vCurveEps c Λ ε t
      let L := kM a t s
      let E := regionIEps a t c Λ ε
      ∀ (Ωe re φe : ℝ × ℝ → ℝ),
        IsDoubleNullSolution 3 Λ L Ωe re φe →
        HasCenterData L (phiCenterLog (cEps c ε)) Ωe re φe →
        (∀ p ∈ L, 0 < partialV L re p) →
        (∀ v ∈ Icc t s, re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φ (t,v)) →
      (∀ v, (a,v) ∈ E → ∃ v', (a,v') ∈ b0D a ∧ re (a,v) = r (a,v')) ∧
      ∀ v v', (a,v) ∈ E → (a,v') ∈ b0D a → re (a,v) = r (a,v') →
        |φe (a,v)-φ (a,v')| ≤ C*ε ∧
        |BdBondi.radial L re φe (a,v) - BdBondi.radial (b0D a) r φ (a,v')| ≤ C*ε ∧
        |(partialV L (partialV L φe) (a,v) / (partialV L re (a,v))^2 -
            partialV L (partialV L re) (a,v) * partialV L φe (a,v) / (partialV L re (a,v))^3) -
          (partialV (b0D a) (partialV (b0D a) φ) (a,v') / (partialV (b0D a) r (a,v'))^2 -
            partialV (b0D a) (partialV (b0D a) r) (a,v') *
              partialV (b0D a) φ (a,v') / (partialV (b0D a) r (a,v'))^3)| ≤ C*ε := by
  let K := curveCoeffEps (b0c n) Λ 0 / 4
  have hK : 0 < K := div_pos (rrP_curveCoefficient_pos hΛ) (by norm_num)
  obtain ⟨UC,hUC,eC,heC,H⟩ :=
    EpsChainB.regionI_incomingConvergence_of_prescribedRegion hn hΛ (eta := 1) ⟨one_pos,le_rfl⟩
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UC (min UO (1 / (1+K)))
  let e := min eC (1/16)
  refine ⟨U,lt_min hUC (lt_min hUO.1 (by positivity)),e,lt_min heC (by norm_num),?_⟩
  intro a ha
  have haU : |a| ≤ U := by rw [abs_of_neg ha.2]; exact neg_le.mp ha.1
  have haC : a ∈ Ico (-UC) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  have haO : a ∈ Ico (-UO) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans ha.1,ha.2⟩
  obtain ⟨C,hC,HC⟩ := H a haC
  refine ⟨C,hC,?_⟩
  intro Ω r φ hBg hCentre ε hε c t s L E Ωe re φe hSol hAxis hSlope hTrace
  have hεC : ε ∈ Ioo 0 (min eC (eps1 a)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have hεO : ε ∈ Ioo 0 (min (1/16) (eps1 a)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min_right _ (min_le_right _ _))⟩
  obtain ⟨hat,hWidth,_⟩ := HO c (b0c_sq_eq n hn) a haO ε hεO
  have ht : t < 0 := uEps_neg hε.1
  have hts : t < s := hWidth t ⟨hat.le,le_rfl⟩
  have hce : cEps c ε ≠ 0 :=
    mul_ne_zero (by linarith only [hεO.2.trans_le (min_le_left _ _)]) (b0Par_c_pos n hn).ne'
  have hEsub : E ⊆ L := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans
    ((rr64bW_curveStrictMono hΛ hce).monotoneOn (hp.2.1.trans ht.le) ht.le hp.2.1)⟩
  have hEL : curveCoeffEps c Λ ε * |a|^((cEps c ε)^2+1) < 1 := by
    have haW := hWidth a ⟨le_rfl,hat.le⟩
    rw [rrP_curveFormula hce] at haW
    have hp : |a|^((cEps c ε)^2+2) = |a|^((cEps c ε)^2+1)*|a| := by
      rw [← Real.rpow_add_one (abs_ne_zero.mpr ha.2.ne)]
      congr 1
      ring
    rw [hp, ← mul_assoc] at haW
    apply (mul_lt_mul_iff_left₀ (abs_pos.mpr ha.2.ne)).mp
    rw [one_mul, abs_of_neg ha.2]
    simpa only [neg_neg,abs_of_neg ha.2] using neg_lt_neg haW
  have hEU : UniqueDiffOn ℝ E := r63b3_regionIEps_uniqueDiff hat ht hΛ hce hEL
  have hSolE := Model2.isDoubleNullSolution_mono hSol hEsub hEU
  have hAxisE := hasCenterData_restrict (gtContU_solution_two hSol) hAxis hEsub hEU
  have hPosE (p : ℝ × ℝ) (hp : p ∈ E) : 0 < partialV E re p := by
    rw [Model2.partialV_subset hEsub hEU hp
      (hSol.2.2.2.1.differentiableOn (by norm_num) p (hEsub hp))]
    exact hSlope p (hEsub hp)
  let D := regionK (c^2) K a
  have hDsub : D ⊆ b0D a := fun p hp => ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt
    (neg_lt_zero.mpr (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hDsmall : K*|a|^(c^2+1) < 1 := by
    have haK : |a| ≤ 1/(1+K) :=
      haU.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hK₁ : 1/(1+K) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hp : |a|^(c^2+1) ≤ |a| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (abs_pos.mpr ha.2.ne) (haK.trans hK₁) (show (1:ℝ) ≤ c^2+1 by linarith [sq_nonneg c])
    apply (mul_le_mul_of_nonneg_left (hp.trans haK) hK.le).trans_lt
    rw [mul_one_div,div_lt_iff₀ (by positivity)]
    linarith
  have hDU := Riabc272.riaBc_region_uniqueDiff (sq_nonneg c) hK ha.2 hDsmall
  have hSolD := Model2.isDoubleNullSolution_mono hBg hDsub hDU
  have hAxisD := hasCenterData_restrict (gtContU_solution_two hBg) hCentre hDsub hDU
  have hLower := Prio7.rr63B_backgroundOutgoingLower hK hΛ.le hSolD hAxisD
  have hPosD (p : ℝ × ℝ) (hp : p ∈ D) : 0 < partialV D r p :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (hLower p hp)
  obtain ⟨hDinj,hDinv⟩ := rr63Dc2Cons_backgroundInverseC3
    (show 0 ≤ c^2+2 by positivity) hK hDU
    (hSolD.2.2.2.1.of_le (by norm_num)) hPosD
  obtain ⟨hEbij,hEinv,_,_,_⟩ := epsilonBondiFields_regularity hSolE hPosE
  have hRows := HC Ω r φ hBg hCentre ε hεC Ωe re φe hSolE hAxisE hTrace
  have hPartner (v : ℝ) (hv : (a,v) ∈ E) :
      ∃ v', (a,v') ∈ D ∧ re (a,v) = r (a,v') := by
    obtain ⟨q,hq,hEq⟩ := (hRows (re (a,v)) ⟨(a,v),hv,rfl⟩).1
    have hq₁ : q.1 = a := congrArg Prod.fst hEq
    have hqPair : q = (a,q.2) := Prod.ext hq₁ rfl
    exact ⟨q.2,hqPair ▸ hq,by rw [← hqPair]; exact (congrArg Prod.snd hEq).symm⟩
  have hBgPos : ∀ v ∈ Ico a 0, 0 < partialV (b0D a) r (a,v) := by
    intro v hv
    have h := B0.b0Mono hΛ (hBg.2.2.2.1.of_le (by norm_num))
      hBg.2.2.2.2.2.1 (fun p hp => (hBg.2.2.2.2.2.2 p hp).2.1)
      (fun u hu => (hCentre.1 (u,u) ⟨hu.1,le_rfl,hu.2⟩).2.mpr rfl)
      (fun u hu => (hCentre.2 (u,u) ⟨hu.1,le_rfl,hu.2⟩ rfl).1)
      (a,v) ⟨le_rfl,hv.1,hv.2⟩
    exact (by norm_num : (0:ℝ) < 1/2).trans_le h.2.1
  have hLine : MapsTo (fun v : ℝ => (a,v)) (Ico a 0) (b0D a) :=
    fun _ hv => ⟨le_rfl,hv.1,hv.2⟩
  have hMono : StrictMonoOn (fun v => r (a,v)) (Ico a 0) := by
    apply Model2.strictMonoOn_of_derivWithin_pos ordConnected_Ico
      (hBg.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hLine)
    intro v hv
    have hDer : HasDerivWithinAt (fun x => r (a,x)) (partialV (b0D a) r (a,v)) (Ico a 0) v :=
      Bnc181.hasDerivWithinAt_slice_v
        (hBg.2.2.2.1.differentiableOn (by norm_num) _ (hLine hv)) hLine
    change 0 < derivWithin (fun x => r (a,x)) (Ico a 0) v
    rw [hDer.derivWithin (uniqueDiffOn_Ico _ _ _ hv)]
    exact hBgPos v hv
  refine ⟨fun v hv => ?_,?_⟩
  · obtain ⟨w,hw,hEq⟩ := hPartner v hv
    exact ⟨w,hDsub hw,hEq⟩
  · intro v v' hv hv' hEqual
    obtain ⟨w,hw,hEq⟩ := hPartner v hv
    have hw' := hDsub hw
    have heq : w = v' := hMono.injOn ⟨hw'.2.1,hw'.2.2⟩ ⟨hv'.2.1,hv'.2.2⟩
      (hEq.symm.trans hEqual)
    subst v'
    have hEjet := nativeBondiJetsOnSubregion hEsub hSol.2.1 hEU
      (hSol.2.2.2.1.of_le (by norm_num)) (hSol.2.2.2.2.1.of_le (by norm_num))
      hPosE hEbij.injOn (hEinv.of_le (by norm_num)) hv
    have hDjet := nativeBondiJetsOnSubregion hDsub hBg.2.1 hDU
      (hBg.2.2.2.1.of_le (by norm_num)) (hBg.2.2.2.2.1.of_le (by norm_num))
      hPosD hDinj (hDinv.of_le (by norm_num)) hw
    have hAt := (hRows (re (a,v)) ⟨(a,v),hv,rfl⟩).2
    have hPoints : bondiMap re (a,v) = bondiMap r (a,w) := Prod.ext rfl hEq
    have hAt' (i : ℕ) (hi : i ≤ 2) :
        |((partialV (bondiMap re '' E))^[i] (φe ∘ invFunOn (bondiMap re) E)) (bondiMap re (a,v)) -
          ((partialV (bondiMap r '' D))^[i] (φ ∘ invFunOn (bondiMap r) D)) (bondiMap r (a,w))| ≤ C*ε := by
      rw [← hPoints]
      exact hAt i hi
    exact ⟨by simpa only [Function.iterate_zero_apply,hEjet.1,hDjet.1] using hAt' 0 (by decide),
      by simpa only [Function.iterate_one,hEjet.2.1,hDjet.2.1] using hAt' 1 (by decide),
      by simpa only [show (2:ℕ) = 1+1 from rfl,Function.iterate_succ_apply',Function.iterate_zero,id_eq,
        hEjet.2.2,hDjet.2.2] using hAt' 2 (by decide)⟩

end CriticalCollapse.NonColl
