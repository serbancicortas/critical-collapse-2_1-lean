module

public import CriticalCollapse.Proofs.CondO2_M2.SeedMatching
import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
import CriticalCollapse.Proofs.RrChainC.RadiusMonotonicity
import CriticalCollapse.Proofs.MiscBGB.FirstStripMixedDomain
import CriticalCollapse.Proofs.LocRi191.BackwardMixed
import CriticalCollapse.Proofs.RiEps.EpsilonOrder
import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 B0x287 Elem Geom NCData O2Chain

set_option autoImplicit false

/-- O2-BOOT and IIF-R. R63B-4 transfers the matching
slope using the BG-CEPS floor in the RR-64-B1 range. The radius equation
then supplies positivity and extends the centre gauge to the mixed domain. -/
theorem firstStrip_prescribedGeometry_slope {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let c := b0c n
      let d := cEps c ε
      let t := uEps ε
      let I := regionIEps uIn t c Λ ε
      let S := RrChainC.firstStrip c Λ uIn ε
      UniqueDiffOn ℝ I ∧
      (∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        S ⊆ De → I ⊆ De → IsDoubleNullSolution 3 Λ De Ωe re φe →
        HasCenterData I (phiCenterLog d) Ωe re φe →
        (∀ v, (t,v) ∈ I → re (t,v) = rb (toUV n (t,v)) ∧
          φe (t,v) = (1-ε) * φb (toUV n (t,v))) →
        uIn < t ∧ (I ∪ S) ⊆ b0D uIn ∧
        IsDoubleNullSolution 3 Λ (I ∪ S) Ωe re φe ∧
        HasCenterData (I ∪ S) (phiCenterLog d) Ωe re φe ∧
        (∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ I) ∧
        ∀ p ∈ S, 0 < partialV De re p) := by
  obtain ⟨UR,hUR,ER,hER,hER16,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,HR⟩ :=
    RrChainB.rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  obtain ⟨UM,hUM,EM,hEM,_,_,HM⟩ := O2M2.prescribed_matching_logSlope hn hΛ
  obtain ⟨UG,hUG,order⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let U := min UR (min UM UG)
  let E := min ER EM
  refine ⟨U,lt_min hUR (lt_min hUM hUG.1),E,lt_min hER hEM,?_⟩
  intro uIn hu V₀ hV Ωb rb φb hs hc ε he c d t I S
  have cone {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {Z : ℝ} (h : min ER EM ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have heR := cut (min_le_left ER EM)
  obtain ⟨_,_,_,_,_,_,_,_,hUnique,_⟩ :=
    HR uIn (cone (min_le_left _ _)) V₀ hV Ωb rb φb hs hc ε heR
  refine ⟨hUnique,?_⟩
  intro De Ωe re φe hSD hID hse hce htr
  have he16 := (heR.2.le.trans (min_le_left _ _)).trans hER16
  obtain ⟨hat,ord,_⟩ := order c (b0c_sq_eq n hn) uIn (cone (by simp [U,min_le_iff])) ε
    ⟨he.1,heR.2.trans_le (min_le_min_right _ hER16)⟩
  have matching := HM uIn (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    (cut (min_le_right _ _)) De Ωe re φe hID hse hce
    (fun v hv => htr v ⟨hat.le,le_rfl,hv.1,hv.2⟩)
  have hd : d ≠ 0 := mul_ne_zero (by linarith only [he16] : 1-ε ≠ 0) (b0Par_c_pos n hn).ne'
  have hd2 : 0 < d^2 := sq_pos_of_ne_zero hd
  have ht := uEps_neg he.1
  let vc := vCurveEps c Λ ε
  have hvTop : vc t < 0 := vCurveEps_neg c Λ ε t hΛ hd ht
  have hcurve (u : ℝ) : vCurveEps c Λ ε u = vCurve d Λ u :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) u
  have curveI (u : ℝ) (hu : u ∈ Icc uIn t) : (u,vc u) ∈ I :=
    ⟨hu.1,hu.2,(ord u hu).le,le_rfl⟩
  have above (p : ℝ × ℝ) (hp : p ∈ S) : p.1 < p.2 :=
    (ord p.1 ⟨hp.1.1,hp.1.2.1⟩).trans_le hp.1.2.2.1
  let K := I ∪ S
  have mixed : K = kM uIn t (vc t) := by
    rw [← MiscBGB.firstStrip_rawDomain_eq_mixed ht.le (fun u hu => (ord u hu).le)]
    ext p
    exact or_congr Iff.rfl
      ⟨fun hp => ⟨⟨hp.1.1,hp.1.2.1⟩,hp.1.2.2.1,hp.2⟩,
        fun hp => ⟨⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2.trans hvTop.le⟩,hp.2.2⟩⟩
  have hKD : K ⊆ b0D uIn := by
    rw [mixed]
    exact fun p hp => ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt hvTop⟩
  have hK := mixed ▸ LocRi191.gtContU_uniqueDiff_kM hat (ord t ⟨hat.le,le_rfl⟩)
  have sub := union_subset hID hSD
  have sol := Model2.isDoubleNullSolution_mono hse sub hK
  have hClosed : IsClosed S := by
    have hvc : Continuous vc :=
      continuous_const.mul ((Real.continuous_rpow_const (by unfold alphaEps; positivity)).comp continuous_abs)
    exact ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le (hvc.comp continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))).inter
      (isClosed_le continuous_snd continuous_const)
  have hCompactK : IsCompact K := mixed.symm ▸ isCompact_kM uIn t (vc t)
  have hCompact : IsCompact S := hCompactK.of_isClosed_subset hClosed subset_union_right
  let V := partialV De re
  have hreg : ContDiffOn ℝ 2 re De := hse.2.2.2.1.of_le (by norm_num)
  have hVcont : ContinuousOn V De :=
    (DoubleNull.contDiffOn_partialV (n := 1) hreg hse.2.1).continuousOn
  have radius (q : ℝ × ℝ) (hq : q ∈ S)
      (hprior : ∀ w ∈ S, tauM w < tauM q → 0 < V w) : 0 < re q := by
    have hLine (v : ℝ) (hv : v ∈ Icc (vc q.1) q.2) : (q.1,v) ∈ S :=
      ⟨⟨hq.1.1,hq.1.2.1,hv.1,hv.2.trans hq.1.2.2.2⟩,hv.2.trans hq.2⟩
    have hle : vc q.1 ≤ q.2 := hq.1.2.2.1
    have hi := Energy2.integral_partialV_segment (a := vc q.1) (b := q.2) (u := q.1)
      hse.2.1 (hreg.of_le (by norm_num))
      (by rw [uIcc_of_le hle]; exact fun v hv => hSD (hLine v hv))
    have hint : IntervalIntegrable (fun v => V (q.1,v)) volume (vc q.1) q.2 :=
      (hVcont.comp (by fun_prop) (fun v hv => hSD (hLine v hv))).intervalIntegrable_of_Icc hle
    have hn := intervalIntegral.integral_mono_on_of_le_Ioo hle
      (intervalIntegrable_const (c := (0:ℝ))) hint (fun v hv =>
        (hprior (q.1,v) (hLine v ⟨hv.1.le,hv.2.le⟩) (by dsimp [tauM]; linarith [hv.2])).le)
    rw [intervalIntegral.integral_zero,hi] at hn
    have hu : q.1 ∈ Icc uIn t := ⟨hq.1.1,hq.1.2.1⟩
    obtain ⟨h₀,hzero⟩ := hce.1 (q.1,vc q.1) (curveI _ hu)
    have hBase := lt_of_le_of_ne h₀ (fun h => (ord _ hu).ne ((hzero.mp h.symm) : q.1 = vc q.1))
    exact hBase.trans_le (sub_nonneg.mp hn)
  have hpos : ∀ p ∈ S, 0 < V p := by
    intro p hp
    by_contra hbad
    let Bad := {q ∈ S | V q ≤ 0}
    have hBc : IsCompact Bad := hCompact.of_isClosed_subset
      (hClosed.isClosed_le (hVcont.mono hSD) continuousOn_const) (fun _ hq => hq.1)
    obtain ⟨q,hq,hmin⟩ := hBc.exists_isMinOn ⟨p,hp,le_of_not_gt hbad⟩
      ((show Continuous tauM by unfold tauM; fun_prop).continuousOn)
    have hprior (w : ℝ × ℝ) (hw : w ∈ S) (hlt : tauM w < tauM q) : 0 < V w :=
      lt_of_not_ge (fun h => hlt.not_ge (hmin (show w ∈ Bad from ⟨hw,h⟩)))
    have hv : q.2 < 0 := hq.1.2.trans_lt hvTop
    let b := uCurve d Λ q.2
    have hbNeg : b < 0 := Riixi300.xi_uCurve_neg_of_neg (sq_pos_iff.mp hd2) hΛ hv
    have hab : q.1 ≤ b := (o2Mj_curveOrder hd2 hΛ (hq.1.1.2.1.trans_lt ht) hv).mp
      ((hcurve q.1) ▸ hq.1.1.2.2.1)
    have hPast : IsBPast S S := ⟨subset_rfl,fun _ _ _ hw _ => hw⟩
    have hSub := O2M2.segmentInPast (d := d) rfl hd2 hΛ he.1 hPast hq.1
    have hLine (s : ℝ) (hs : s ∈ Icc q.1 b) : (s,q.2) ∈ S :=
      hSub ⟨hs.1,hs.2,(o2Mj_curveOrder hd2 hΛ (hs.2.trans_lt hbNeg) hv).mpr hs.2,le_rfl⟩
    have hb := hLine b ⟨hab,le_rfl⟩
    have hEnd := (matching b ⟨hb.1.1,hb.1.2.1⟩).2.2.2.2.1
    have hEndPos : 0 < V (b,q.2) :=
      ((hcurve b).trans (Riid288.vCurve_uCurve hd2 hΛ hv)) ▸ hEnd
    have hAnti := RrChainC.rr64bW_radiusDerivativeAntitone hse hΛ
      (fun s hs => hSD (hLine s hs)) (fun s hs =>
        (radius (s,q.2) (hLine s hs) (fun w hw htau =>
          hprior w hw (htau.trans_le (by dsimp [tauM]; linarith [hs.1])))).le)
    exact (not_lt_of_ge hq.2) (hEndPos.trans_le (hAnti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab))
  have center : HasCenterData K (phiCenterLog d) Ωe re φe := by
    constructor
    · rintro p (hp | hp)
      · exact hce.1 p hp
      · have hR := radius p hp (fun q hq _ => hpos q hq)
        exact ⟨hR.le,⟨fun h => (hR.ne' h).elim,fun he => ((above p hp).ne he).elim⟩⟩
    · intro p hp he
      have hIp : p ∈ I := hp.resolve_right (fun hS => (above p hS).ne he)
      have hsub : I ⊆ K := subset_union_left
      have hr := sol.2.2.2.1.differentiableOn (by norm_num) p (hsub hIp)
      have hφ := sol.2.2.2.2.1.differentiableOn (by norm_num) p (hsub hIp)
      have hΩ := sol.2.2.1.differentiableOn (by norm_num) p (hsub hIp)
      simpa only [Model2.partialV_subset hsub hUnique hIp hr,
        Model2.partialU_subset hsub hUnique hIp hφ,Model2.partialV_subset hsub hUnique hIp hφ,
        Model2.partialU_subset hsub hUnique hIp hΩ,Model2.partialV_subset hsub hUnique hIp hΩ]
        using hce.2 p hIp he
  exact ⟨hat,hKD,sol,center,fun u hu => hcurve u ▸ curveI u hu,hpos⟩

end CriticalCollapse.Cond
