module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BondiCoefficients
import Mathlib
import CriticalCollapse.Proofs.BdBondi.Identities
import CriticalCollapse.Proofs.MiscBGB.CommonRegionITransfer
import CriticalCollapse.Proofs.GarfR.Bounds
import CriticalCollapse.Proofs.MiscBGB.CommonRegionIBounds
import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
import CriticalCollapse.Proofs.RiiEps.FirstStripDomain

@[expose] public section

namespace CriticalCollapse.Cond
open RiiEps

-- Calculation from RiiEps/FirstStripRegionIFactors.lean.

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2): the raw Region I
second radial quotient is controlled by the printed common-coordinate
weight. The matching-width lower bound absorbs the radius and scalar
nonlinear terms as well as the explicit Garfinkle second derivative. -/
private theorem first_strip_regionI_second_factors {U t K a q C r rv r2 p1 p2 : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 < t) (htU : t ≤ U)
    (hK : 0 < K) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1/2)
    (hlo : K*U^(a+2) ≤ t) (hC : 0 ≤ C) (hr : r ≤ U)
    (hrv : 1/4 ≤ rv)
    (hr2 : |r2| ≤ C*(r*(U/t)^(a+1)))
    (hp1 : |p1| ≤ C*(U*t)^(-1/2 : ℝ))
    (hp2 : |p2| ≤ C*(U^(-1/2 : ℝ)*t^(-3/2 : ℝ)+r*U^a*t^(-a-1))) :
    |p2/rv^2-p1*r2/rv^3| ≤
      (16*C*(1+K⁻¹)+64*C^2*K⁻¹)*K^(-3/2-q)*
        (t^q*U^(-13/2 : ℝ)) := by
  let H := U^(-1/2 : ℝ)*t^(-3/2 : ℝ)
  have ht1 := htU.trans hU1
  have hT : t^(-a) ≤ t^(-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have hwidth : U^(a+2)*t⁻¹ ≤ K⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ ht hK]
    simpa only [one_mul,mul_one,mul_comm] using hlo
  have hR : |r2| ≤ C*K⁻¹*t^(-1 : ℝ) := calc
    _ ≤ C*(r*(U/t)^(a+1)) := hr2
    _ ≤ C*(U*(U/t)^(a+1)) := by gcongr
    _ = C*((U^(a+2)*t⁻¹)*t^(-a)) := by
      rw [Real.div_rpow hU.le ht.le,div_eq_mul_inv,← Real.rpow_neg ht.le,
        ← Real.rpow_neg_one t]
      rw [show U * (U^(a+1)*t^(-(a+1))) =
        (U^(1:ℝ)*U^(a+1)) * t^(-(a+1)) by rw [Real.rpow_one]; ring]
      rw [← Real.rpow_add hU]
      have he : t^(-(a+1)) = t^(-1:ℝ)*t^(-a) := by
        rw [← Real.rpow_add ht]
        congr 1 <;> ring
      rw [he,show 1+(a+1) = a+2 by ring]
      ring
    _ ≤ C*(K⁻¹*t^(-1:ℝ)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hwidth hT (by positivity) (by positivity)) hC
    _ = _ := by ring
  have hErr : r*U^a*t^(-a-1) ≤ K⁻¹*H := calc
    _ ≤ U*U^a*t^(-a-1) := by gcongr
    _ = (U^(a+2)*t⁻¹)*(U^(-1:ℝ)*t^(-a)) := by
      rw [← Real.rpow_neg_one t, show -a-1 = -1 + -a by ring,Real.rpow_add ht]
      have hu : U*U^a = U^(a+2)*U^(-1:ℝ) := by
        rw [← Real.rpow_add hU,show a+2+(-1) = 1+a by ring,Real.rpow_add hU,Real.rpow_one]
      rw [hu]
      ring
    _ ≤ K⁻¹*(U^(-1:ℝ)*t^(-1:ℝ)) := by gcongr
    _ ≤ K⁻¹*H := by
      have hx : U^(-1/2:ℝ) ≤ t^(-1/2:ℝ) :=
        Real.rpow_le_rpow_of_nonpos ht htU (by norm_num)
      dsimp [H]
      rw [show U^(-1:ℝ) = U^(-1/2:ℝ)*U^(-1/2:ℝ) by rw [← Real.rpow_add hU]; norm_num,
        show t^(-3/2:ℝ) = t^(-1/2:ℝ)*t^(-1:ℝ) by rw [← Real.rpow_add ht]; norm_num]
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx (show 0 ≤ U^(-1/2:ℝ) by positivity))
        (show 0 ≤ t^(-1:ℝ) by positivity)
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hh) (by positivity)
  have hP2 : |p2| ≤ C*(1+K⁻¹)*H := calc
    _ ≤ C*(H+r*U^a*t^(-a-1)) := hp2
    _ ≤ C*(H+K⁻¹*H) := by gcongr
    _ = _ := by ring
  have hPR : |p1*r2| ≤ (C^2*K⁻¹)*H := by
    rw [abs_mul]
    calc
      _ ≤ (C*(U*t)^(-1/2:ℝ))*(C*K⁻¹*t^(-1:ℝ)) :=
        mul_le_mul hp1 hR (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hU.le ht.le]
        dsimp [H]
        rw [show t^(-3/2:ℝ) = t^(-1/2:ℝ)*t^(-1:ℝ) by rw [← Real.rpow_add ht]; norm_num]
        ring
  have hrv0 : 0 < rv := by linarith
  have hinv : rv⁻¹ ≤ 4 := by rw [inv_eq_one_div,div_le_iff₀ hrv0]; linarith
  have hrad : |p2/rv^2-p1*r2/rv^3| ≤ (16*C*(1+K⁻¹)+64*C^2*K⁻¹)*H := calc
    _ ≤ |p2/rv^2| + |p1*r2/rv^3| := abs_sub _ _
    _ = |p2| * (rv⁻¹)^2 + |p1*r2| * (rv⁻¹)^3 := by
      rw [abs_div,abs_div,abs_of_pos (pow_pos hrv0 _),abs_of_pos (pow_pos hrv0 _)]
      simp only [div_eq_mul_inv, inv_pow]
    _ ≤ (C*(1+K⁻¹)*H)*4^2+((C^2*K⁻¹)*H)*4^3 := by gcongr
    _ = _ := by ring
  have hwidth3 : K*U^(3:ℝ) ≤ t :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith))
      hK.le).trans hlo
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hK (Real.rpow_pos_of_pos hU _))
    hwidth3 (show -3/2-q ≤ 0 by linarith)
  have hH : H ≤ K^(-3/2-q)*(t^q*U^(-13/2:ℝ)) := by
    dsimp [H]
    rw [show t^(-3/2:ℝ) = t^q*t^(-3/2-q) by
      rw [← Real.rpow_add ht]; congr 1 <;> ring]
    rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hU.le] at hpow
    calc
      _ ≤ U^(-1/2:ℝ)*(t^q*(K^(-3/2-q)*U^(3*(-3/2-q)))) := by gcongr
      _ = K^(-3/2-q)*(t^q*U^(-1/2+3*(-3/2-q))) := by rw [Real.rpow_add hU]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hU hU1
          (show (-13/2 : ℝ) ≤ -1/2+3*(-3/2-q) by linarith only [hq1]))
          (by positivity)) (by positivity)
  exact hrad.trans ((mul_le_mul_of_nonneg_left hH (by positivity)).trans_eq (by ring))

-- Calculation from RiiEps/FirstStripBackgroundRadialChart.lean.
open Set B0 Elem Ri211 MiscBGB BdBondi

private theorem partialV_divide {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    {f g : ℝ × ℝ → ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p)
    (hg0 : g p ≠ 0) :
    partialV D (fun q => f q / g q) p =
      partialV D f p / g p - f p * partialV D g p / (g p)^2 := by
  have hi := (hasFDerivAt_inv (𝕜 := ℝ) hg0).comp_hasFDerivWithinAt p hg.hasFDerivWithinAt
  have hprod := (hf.hasFDerivWithinAt.mul hi).fderivWithin hD
  change fderivWithin ℝ (fun q => f q * (g q)⁻¹) D p = _ at hprod
  simp only [partialV, div_eq_mul_inv]
  rw [hprod]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Function.comp_apply]
  ring

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2): the background's second
Bondi radial derivative in Region I is the same within-domain radial
operator in the raw and common negative charts, including their
matching boundaries. -/
private theorem first_strip_background_regionI_radial_chart {n : ℕ} (hn : 4 ≤ n)
    {L : ℝ} (hL : L < 0) (uIn : ℝ) (hu : uIn ∈ Ico (-bgSourceCutoff hn hL) 0)
    (hcut : |uIn| ≤ u9SourceCutoff hn hL) :
    let R := regionK (b0c n^2) ((4:ℝ)^(zC (b0c n)-1)*|L|^(1/b0c n^2)) uIn
    let D := B0.toUV n '' B0.b0D uIn
    let r := bgSourceRadius hn hL uIn
    let phi := bgSourceScalar hn hL uIn
    let rC := bgCommonRadius hn hL uIn
    let phiC := bgCommonScalar hn hL uIn
    ∀ p ∈ R, partialV R r p ≠ 0 →
      radial D rC (radial D rC phiC) (B0.toUV n p) =
      partialV R (partialV R phi) p / (partialV R r p)^2 -
        partialV R phi p * partialV R (partialV R r) p / (partialV R r p)^3 := by
  intro R D r phi rC phiC p hp hrv
  let T := B0.b0D uIn
  let P := B0.toUV n p
  have hsub : R ⊆ T := bgSource_regionI_subset hn hL uIn
  have hpT := hsub hp
  have hPD : P ∈ D := ⟨p,hpT,rfl⟩
  have hsol := (bgSource_solution hn hL uIn hu).1 3 (by norm_num)
  have hsolC := bgSource_common_chart_solution hn hL uIn hu 3 (by norm_num)
  have hRd : UniqueDiffOn ℝ R :=
    ((u9Source_spec hn hL (u9Source_parameter (Lambda := L) hn (b0Par_c_sq n hn)) hu.2 hcut).1
      2 le_rfl).2.1
  have hr : ContDiffOn ℝ 2 r T := hsol.2.2.2.1.of_le (by norm_num)
  have hphi : ContDiffOn ℝ 2 phi T := hsol.2.2.2.2.1.of_le (by norm_num)
  let qmap := fun q : ℝ × ℝ => (q.1,B0.b0vOfV n q.2)
  let J := fun q : ℝ × ℝ => 2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1)
  let rv := partialV T r
  let pv := partialV T phi
  let rvC := rv ∘ qmap
  let pvC := pv ∘ qmap
  have hw : ∀ z ∈ T, qmap (B0.toUV n z) = z := by
    intro z hz
    exact Prod.ext rfl ((background_power_chart 2 hn).leftInvOn hz.2.2)
  have hJ : ∀ z ∈ T, J (B0.toUV n z) ≠ 0 := by
    intro z hz
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hW := abs_pos.mpr (B0.b0Vchart_neg (n := n) hz.2.2).ne
    exact (mul_pos (by positivity) (Real.rpow_pos_of_pos hW _)).ne'
  have hrV : ∀ z ∈ T, partialV D rC (B0.toUV n z) = J (B0.toUV n z) * rv z :=
    fun z hz => (bgCommon_pullback_partials hn hL uIn hu (hr.of_le (by norm_num)) z hz).2
  have hpV : ∀ z ∈ T, partialV D phiC (B0.toUV n z) = J (B0.toUV n z) * pv z :=
    fun z hz => (bgCommon_pullback_partials hn hL uIn hu (hphi.of_le (by norm_num)) z hz).2
  have he : EqOn (radial D rC phiC) (fun q => pvC q / rvC q) D := by
    rintro _ ⟨z,hz,rfl⟩
    simp only [radial,hrV z hz,hpV z hz,pvC,rvC,Function.comp_apply,hw z hz,
      mul_div_mul_left _ _ (hJ z hz)]
  have hrvCD : ContDiffOn ℝ 1 rv T := Calc.contDiffOn_partialV hsol.2.1 hr
  have hpvCD : ContDiffOn ℝ 1 pv T := Calc.contDiffOn_partialV hsol.2.1 hphi
  have hrC' := (bgCommon_pullback_partials hn hL uIn hu hrvCD p hpT).2
  have hpC' := (bgCommon_pullback_partials hn hL uIn hu hpvCD p hpT).2
  change partialV D rvC P = J P * partialV T rv p at hrC'
  change partialV D pvC P = J P * partialV T pv p at hpC'
  have hmap : MapsTo qmap D T := by
    rintro _ ⟨z,hz,rfl⟩
    rwa [hw z hz]
  have hdiff : DifferentiableWithinAt ℝ qmap D P := by
    have hq (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 := by
      obtain ⟨z,hz,rfl⟩ := hq
      exact B0.b0Vchart_neg hz.2.2
    have hv := ((background_power_chart 2 hn).contDiffOn_inv.differentiableOn (by norm_num)) P.2
      (hq P hPD)
    exact differentiableAt_fst.differentiableWithinAt.prodMk
      (hv.comp P differentiableAt_snd.differentiableWithinAt hq)
  have hrv0 : rv p = partialV R r p :=
    (Model2.partialV_subset hsub hRd hp (hr.differentiableOn (by norm_num) p hpT)).symm
  have hpv0 : pv p = partialV R phi p :=
    (Model2.partialV_subset hsub hRd hp (hphi.differentiableOn (by norm_num) p hpT)).symm
  have hrEq : EqOn rv (partialV R r) R := fun z hz =>
    (Model2.partialV_subset hsub hRd hz (hr.differentiableOn (by norm_num) z (hsub hz))).symm
  have hpEq : EqOn pv (partialV R phi) R := fun z hz =>
    (Model2.partialV_subset hsub hRd hz (hphi.differentiableOn (by norm_num) z (hsub hz))).symm
  have hrd := hrvCD.differentiableOn (by norm_num) p hpT
  have hpd := hpvCD.differentiableOn (by norm_num) p hpT
  have hr2 := (Model2.partialV_subset hsub hRd hp hrd).symm.trans (Calc.partialV_congr hrEq hp)
  have hp2 := (Model2.partialV_subset hsub hRd hp hpd).symm.trans (Calc.partialV_congr hpEq hp)
  rw [← hw p hpT] at hrd hpd
  have hrD := hrd.comp P hdiff hmap
  have hpD := hpd.comp P hdiff hmap
  change DifferentiableWithinAt ℝ rvC D P at hrD
  change DifferentiableWithinAt ℝ pvC D P at hpD
  have hvalsR : rvC P = rv p := congrArg rv (hw p hpT)
  have hvalsP : pvC P = pv p := congrArg pv (hw p hpT)
  change partialV D (radial D rC phiC) P / partialV D rC P = _
  rw [Calc.partialV_congr he hPD,partialV_divide (f := pvC) (g := rvC) (hsolC.2.1 P hPD) hpD hrD
    (by rw [hvalsR,hrv0]; exact hrv),hrC',hpC',hvalsR,hvalsP,hrV p hpT,hr2,hp2,hrv0,hpv0]
  field_simp [hJ p hpT,hrv]
  ring

-- Calculation from RiiEps/FirstStripBackgroundRegionI.lean.
open Set Elem B0 Ri211 GarfExact MiscBGB BdBondi

private theorem regionI_second_outgoing_data {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      let R := regionK (b0c n ^ 2)
        ((4 : ℝ) ^ (zC (b0c n) - 1) * |Λ| ^ (1 / b0c n ^ 2)) uIn
      let r := bgSourceRadius hn hΛ uIn
      let φ := bgSourceScalar hn hΛ uIn
      ∀ p ∈ R,
        |partialV R (partialV R r) p| ≤
          C * (r p * (|p.1| / |p.2|) ^ (b0c n ^ 2 + 1)) ∧
        |partialV R (partialV R φ) p| ≤
          C * (|p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-3 / 2 : ℝ) +
            r p * |p.1| ^ (b0c n ^ 2) * |p.2| ^ (-b0c n ^ 2 - 1)) := by
  obtain ⟨_,_,C,hC,U,hU,hU1,hUS,_,_,_,_,H⟩ := u9Bg hn hΛ
  refine ⟨C + 1,by linarith,U,hU,hU1,hUS,?_⟩
  intro uIn huIn hcut R r φ p hp
  obtain ⟨O',r',φ',HS,_,HID⟩ :=
    H 0 uIn (by norm_num) (by norm_num) huIn hcut (b0c n) (Or.inl rfl)
  obtain ⟨_,her,heφ,_⟩ := HID rfl
  have hs := HS.1
  have hrows := HS.2.2.2.2.2.2.2.2.1
  have hfirst := hrows.2.1
  have hsecond := hrows.2.2.1
  have hR : UniqueDiffOn ℝ R := (hs 3 (by norm_num)).2.1
  have hsub : R ⊆ D0 := fun q hq => ⟨hq.2.2.1,
    (bgSource_regionI_subset hn hΛ uIn hq).2.2⟩
  have hφ' : ContDiffOn ℝ 3 φ' R := (hs 3 (by norm_num)).2.2.2.2.1
  have hg0 : ContDiffOn ℝ 3 (GarfExact.phi (b0c n)) D0 :=
    (garfExact_smooth (b0c n)).2.of_le (by norm_num)
  have hg := hg0.mono hsub
  have eV {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g R) :
      EqOn (partialV R f) (partialV R g) R :=
    fun q hq => Calc.partialV_congr hfg hq
  have eG {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D0) :
      EqOn (partialV R f) (partialV D0 f) R :=
    fun q hq => Model2.partialV_subset hsub hR hq
      (hf.differentiableOn (by norm_num) q (hsub hq))
  have hg1 := Calc.contDiffOn_partialV (n := 2) GarfExact.garfExact_uniqueDiff hg0
  have eg1 := eG (hg0.of_le (by norm_num))
  have eg2 := (eV eg1).trans (eG (hg1.of_le (by norm_num)))
  let F : ℝ × ℝ → ℝ := fun q => φ' q - GarfExact.phi (b0c n) q
  have subV {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f R) (hgc : ContDiffOn ℝ 1 g R) :
      EqOn (partialV R (fun q => f q - g q))
        (fun q => partialV R f q - partialV R g q) R := by
    intro q hq
    exact DoubleNull.partialV_sub (hR q hq)
      (hf.differentiableOn (by norm_num) q hq) (hgc.differentiableOn (by norm_num) q hq)
  have hp1 := Calc.contDiffOn_partialV (n := 2) hR hφ'
  have hgr1 := Calc.contDiffOn_partialV (n := 2) hR hg
  have ef1 : EqOn (partialV R F)
      (fun q => partialV R φ' q - partialV R (GarfExact.phi (b0c n)) q) R :=
    subV (hφ'.of_le (by norm_num)) (hg.of_le (by norm_num))
  have ef2 := (eV ef1).trans (subV (hp1.of_le (by norm_num)) (hgr1.of_le (by norm_num)))
  have hc : 3/4 ≤ b0c n ^ 2 ∧ b0c n ^ 2 < 1 := by
    have h := b0Par_c_sq_mem n hn
    exact ⟨by linarith only [h.1.1],h.1.2⟩
  have hgar := GarfR.garfinkleApproximationProposition_boundsFromExplicitFormulas
    (b0c n) hc (hsub hp)
  have hr2 := (hfirst p hp).2.2.2.2
  have hφ2 := (hsecond p hp).2.2.1
  change |partialV R (partialV R F) p| ≤ _ at hφ2
  rw [ef2 hp] at hφ2
  dsimp only at hφ2
  rw [eg2 hp] at hφ2
  have er2 := eV (eV her) hp
  have ep2 := eV (eV heφ) hp
  have hr0 : 0 ≤ r' p := (by linarith only [hp.2.2.1] : 0 ≤ (p.2-p.1)/4).trans
    ((hrows.1 p hp).1.2.2.2.2.1)
  dsimp only [r, φ]
  rw [← her hp, ← er2, ← ep2]
  refine ⟨?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith)
      (show 0 ≤ r' p * (|p.1| / |p.2|) ^ (b0c n ^ 2 + 1) by positivity)
    exact hr2.trans (by simpa only [mul_assoc] using hm)
  · have hh := abs_sub_le (partialV R (partialV R φ') p)
        (partialV D0 (partialV D0 (GarfExact.phi (b0c n))) p) 0
    simp only [sub_zero] at hh
    have hx : 0 ≤ |p.1| ^ (-1/2:ℝ) * |p.2| ^ (-3/2:ℝ) := by positivity
    have hy : 0 ≤ r' p * |p.1| ^ (b0c n ^ 2) * |p.2| ^ (-b0c n ^ 2 - 1) := by positivity
    nlinarith only [hh,hφ2,hgar.2.2.2.1,mul_nonneg hC.le hx,hy]

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2): the selected
background has the required second radial scalar weight on the
Region I side. The radius and scalar data are the landed U9-BG
and Garfinkle estimates on the actual background. -/
private theorem first_strip_background_common_regionI_second_size {n : ℕ} (hn : 4 ≤ n)
    {L : ℝ} (hL : L < 0) :
    ∃ U0 > 0, U0 ≤ 1 ∧ U0 ≤ bgSourceCutoff hn hL ∧ ∃ M > 0,
    ∀ uIn ∈ Ico (-U0) 0,
      let R := regionK (b0c n^2) ((4:ℝ)^(zC (b0c n)-1)*|L|^(1/b0c n^2)) uIn
      let D := B0.toUV n '' B0.b0D uIn
      let r := bgCommonRadius hn hL uIn
      let phi := bgCommonScalar hn hL uIn
      ∀ p ∈ R, |radial D r (radial D r phi) (B0.toUV n p)| ≤
          M*(|p.1|^(-(2 : ℝ))+|B0.b0Vchart n p.2| * |p.1|^(-(13/2 : ℝ))) := by
  obtain ⟨C0,hC0,U0,hU0,hU01,hU0S,H0⟩ := bgSource_regionI_bounds hn hL
  obtain ⟨C2,hC2,U2,hU2,_,_,H2⟩ := regionI_second_outgoing_data hn hL
  let U := min U0 (min U2 (u9SourceCutoff hn hL))
  have hU0' : U ≤ U0 := min_le_left _ _
  have hU2' : U ≤ U2 := (min_le_right _ _).trans (min_le_left _ _)
  have hU9' : U ≤ u9SourceCutoff hn hL := (min_le_right _ _).trans (min_le_right _ _)
  let a := b0c n^2
  let q := 1/(2*(n:ℝ))
  let K := (4:ℝ)^(zC (b0c n)-1)*|L|^(1/a)
  let C := C0+C2
  let M := (16*C*(1+K⁻¹)+64*C^2*K⁻¹)*K^(-3/2-q)
  have hK : 0 < K := by
    have := abs_pos.mpr hL.ne
    dsimp [K]
    positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1/2 := by dsimp [q]; apply (div_le_iff₀ (by positivity)).2; linarith
  refine ⟨U,lt_min hU0 (lt_min hU2 (u9SourceCutoff_spec hn hL).1),
    hU0'.trans hU01,hU0'.trans hU0S,M,hM,?_⟩
  intro uIn hu R D r phi p hp
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hL) 0 :=
    ⟨by linarith only [hu.1,hU0'.trans hU0S],hu.2⟩
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hbase := H0 uIn hu.2 (hcut.trans hU0') p hp
  have hhigh := H2 uIn hu.2 (hcut.trans hU2') p hp
  let r0 := bgSourceRadius hn hL uIn p
  have hv : p.2 < 0 := (bgSource_regionI_subset hn hL uIn hp).2.2
  have huP : p.1 < 0 := hp.2.1
  have ht := abs_pos.mpr hv.ne
  have hu0 := abs_pos.mpr huP.ne
  have hu1 : |p.1| ≤ 1 := by
    rw [abs_of_neg huP]
    have hsmall := hcut.trans (hU0'.trans hU01)
    rw [abs_of_neg hu.2] at hsmall
    linarith only [hp.1,hsmall]
  have htu : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hv,abs_of_neg huP]
    exact neg_le_neg hp.2.2.1
  have hlo : K*|p.1|^(a+2) ≤ |p.2| := by
    rw [abs_of_neg hv]
    exact le_neg.mp hp.2.2.2
  have hr0 : 0 ≤ r0 := by dsimp only [r0]; linarith only [hbase.2.2.2.2.1,hp.2.2.1]
  have hr1 : r0 ≤ |p.1| := by
    rw [abs_of_neg huP]
    dsimp only [r0]
    linarith only [hbase.2.2.2.2.2.1,hv,huP]
  have ha1 : a ≤ 1 := (b0Par_c_sq_mem n hn).1.2.le
  rw [first_strip_background_regionI_radial_chart hn hL uIn huS (hcut.trans hU9') p hp
    (ne_of_gt (by linarith only [hbase.1]))]
  have hb := first_strip_regionI_second_factors hu0 hu1 ht htu hK ha1 hq hq1 hlo hC.le
    hr1 hbase.1
    (hhigh.1.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)))
    (by
      rw [← abs_mul]
      exact hbase.2.2.2.2.2.2.2.2.2.trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)))
    (hhigh.2.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)))
  have hchart : |B0.b0Vchart n p.2| = |p.2|^q := by
    change |- |p.2|^q| = _
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [hchart]
  have hweight : |p.2|^q * |p.1|^(-13/2 : ℝ) ≤
      |p.1|^(-(2 : ℝ)) + |p.2|^q * |p.1|^(-(13/2 : ℝ)) := by
    rw [neg_div]
    exact le_add_of_nonneg_left (by positivity)
  exact hb.trans (mul_le_mul_of_nonneg_left hweight hM.le)

-- Calculation from RiiEps/FirstStripRegionIISecondSize.lean.

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2, BG-CEPS §§7.2–7.3):
pointwise reduction of the Region II radius and scalar template rows
to the background second radial bound. The denominator retains both
weights from the actual outgoing radius comparison. -/
private theorem first_strip_regionII_second_size {n U W C H rv rvv pv pvv : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hC : 1 ≤ C) (hH : 0 ≤ H) :
    let a := 1-1/(2*n)
    let X := U^(a+2)
    let Y := W^(2*n-1)
    (X+Y)/C ≤ rv →
    |pv| ≤ C*(U^(a+1)+U^(-(1/2 : ℝ))*W^(n-1)) →
    |pvv| ≤ C*(U^(2*a+2)+U^(-(1/2 : ℝ))*W^(n-2)) →
    |rvv| ≤ C*(U^(2*a+3)+H*X*W^(n-1-n/(a+2))+W^(2*n-2)) →
    |pvv/rv^2-pv*rvv/rv^3| ≤
      (C^3+(4+2*H)*C^5)*(U^(-(2 : ℝ))+W*U^(-(13/2 : ℝ))) := by
  intro a X Y hrv hpv hpvv hrvv
  have hn0 : 0 < n := by linarith
  have ha0 : 0 ≤ a := by
    dsimp [a]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have ha1 : a ≤ 1 := sub_le_self _ (by positivity)
  have hC0 : 0 < C := by linarith
  let D := X+Y
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hD : 0 < D := add_pos hX hY
  have hXD : X ≤ D := le_add_of_nonneg_right hY.le
  have hYD : Y ≤ D := le_add_of_nonneg_left hX.le
  have hrv0 : 0 < rv := (div_pos hD hC0).trans_le hrv
  let B := U^(-(2 : ℝ))
  let Z := W*U^(-(13/2 : ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hmono (k b e : ℝ) (hk : 1 ≤ k) (he : b-(a+2)*e ≥ -(13/2 : ℝ)) :
      W^k*U^b ≤ Z*U^((a+2)*e) := by
    have hw : W^k ≤ W := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hW hW1 hk
    have hu : U^b ≤ U^(-(13/2 : ℝ)+(a+2)*e) :=
      Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
    exact (mul_le_mul hw hu (by positivity) hW.le).trans_eq (by
      dsimp [Z]; rw [Real.rpow_add hU]; ring)
  have hXD2 : X^2 ≤ D^2 := pow_le_pow_left₀ hX.le hXD _
  have hXD3 : X^3 ≤ D^3 := pow_le_pow_left₀ hX.le hXD _
  have hX2 : U^((a+2)*(2 : ℝ)) = X^2 := by
    dsimp only [X]; rw [Real.rpow_mul hU.le]; norm_num
  have hX3 : U^((a+2)*(3 : ℝ)) = X^3 := by
    dsimp only [X]; rw [Real.rpow_mul hU.le]; norm_num
  have hP₂a : U^(2*a+2) ≤ B*D^2 := by
    calc
      _ = B*X^2 := by
        rw [← hX2,show 2*a+2 = -(2 : ℝ)+(a+2)*2 by ring,Real.rpow_add hU]
      _ ≤ _ := mul_le_mul_of_nonneg_left hXD2 hB
  have hP₂b : U^(-(1/2 : ℝ))*W^(n-2) ≤ Z*D^2 := by
    have h := hmono (n-2) (-(1/2)) 2 (by linarith) (by linarith)
    rw [hX2,mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hXD2 hZ)
  have hPRa : U^(a+1)*U^(2*a+3) ≤ B*D^3 := by
    calc
      _ = B*X^3 := by
        rw [← Real.rpow_add hU,← hX3,show a+1+(2*a+3) = -(2 : ℝ)+(a+2)*3 by ring,
          Real.rpow_add hU]
      _ ≤ _ := mul_le_mul_of_nonneg_left hXD3 hB
  have hPRb : (U^(-(1/2 : ℝ))*W^(n-1))*U^(2*a+3) ≤ Z*D^3 := by
    have h := hmono (n-1) (2*a+5/2) 3 (by linarith) (by linarith)
    have he : (U^(-(1/2 : ℝ))*W^(n-1))*U^(2*a+3) = W^(n-1)*U^(2*a+5/2) := by
      calc
        _ = W^(n-1)*(U^(-(1/2 : ℝ))*U^(2*a+3)) := by ring
        _ = _ := by rw [← Real.rpow_add hU,show -(1/2 : ℝ)+(2*a+3) = 2*a+5/2 by ring]
    rw [he]
    rw [hX3] at h
    exact h.trans (mul_le_mul_of_nonneg_left hXD3 hZ)
  let e := n-1-n/(a+2)
  have he1 : 1 ≤ e := by
    have hhalf : n/(a+2) ≤ n/2 := (div_le_iff₀ (by linarith)).mpr (by
      nlinarith only [mul_nonneg (show 0 ≤ n/2 by positivity) ha0])
    dsimp only [e]
    linarith
  have hcurve (k b : ℝ) (hk : 1 ≤ k) (hb : b-(a+2)*2 ≥ -(13/2 : ℝ)) :
      (W^k*U^b)*X ≤ Z*D^3 := by
    have h := hmono k b 2 hk hb
    rw [hX2] at h
    exact (mul_le_mul_of_nonneg_right h hX.le).trans (by
      rw [mul_assoc,← pow_succ]; exact mul_le_mul_of_nonneg_left hXD3 hZ)
  have hPRc : U^(a+1)*(H*X*W^e) ≤ H*(Z*D^3) := calc
    _ = H*((W^e*U^(a+1))*X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcurve e (a+1) he1 (by linarith)) hH
  have hPRd : (U^(-(1/2 : ℝ))*W^(n-1))*(H*X*W^e) ≤ H*(Z*D^3) := calc
    _ = H*((W^(n-1+e)*U^(-(1/2 : ℝ)))*X) := by rw [Real.rpow_add hW]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hcurve (n-1+e) (-(1/2)) (by linarith) (by linarith)) hH
  have hPRe : U^(a+1)*W^(2*n-2) ≤ Z*D^3 := by
    have hw : W^(2*n-2) ≤ W*Y^((1/2 : ℝ)) := by
      dsimp only [Y]
      calc
        _ ≤ W^(1+(2*n-1)*(1/2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hW hW1 (by linarith)
        _ = _ := by rw [Real.rpow_add hW,Real.rpow_one,Real.rpow_mul hW.le]
    have hu : W*U^(a+1) ≤ Z*X^((5/2 : ℝ)) := by
      have h := hmono 1 (a+1) (5/2) (by norm_num) (by linarith)
      rw [Real.rpow_one,Real.rpow_mul hU.le] at h
      exact h
    calc
      _ ≤ (W*U^(a+1))*Y^((1/2 : ℝ)) := by
        rw [show (W*U^(a+1))*Y^((1/2 : ℝ)) = U^(a+1)*(W*Y^((1/2 : ℝ))) by ring]
        exact mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ (Z*D^((5/2 : ℝ)))*D^((1/2 : ℝ)) :=
        mul_le_mul (hu.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hX.le hXD (by norm_num)) hZ))
          (Real.rpow_le_rpow hY.le hYD (by norm_num)) (by positivity) (by positivity)
      _ = Z*D^3 := by
        rw [mul_assoc,← Real.rpow_add hD]
        norm_num
  have hPRf : (U^(-(1/2 : ℝ))*W^(n-1))*W^(2*n-2) ≤ Z*D^3 := by
    have he : W^(n-1)*W^(2*n-2) = W^(n-2)*Y := by
      dsimp only [Y]; rw [← Real.rpow_add hW,← Real.rpow_add hW]; congr 1 <;> ring
    calc
      _ = (U^(-(1/2 : ℝ))*W^(n-2))*Y := by rw [mul_assoc,he,← mul_assoc]
      _ ≤ (Z*D^2)*D := mul_le_mul hP₂b hYD hY.le (by positivity)
      _ = _ := by ring
  have hnum₂ : |pvv| ≤ C*((B+Z)*D^2) := by
    refine hpvv.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    linarith only [hP₂a,hP₂b]
  have hnum₃ : |pv*rvv| ≤ C^2*((4+2*H)*(B+Z)*D^3) := by
    rw [abs_mul]
    refine (mul_le_mul hpv hrvv (abs_nonneg _) (by positivity)).trans ?_
    have hsum :
        (U^(a+1)+U^(-(1/2 : ℝ))*W^(n-1))*
          (U^(2*a+3)+H*X*W^e+W^(2*n-2)) ≤ (4+2*H)*(B+Z)*D^3 := by
      nlinarith only [hPRa,hPRb,hPRc,hPRd,hPRe,hPRf,
        mul_nonneg hB (pow_nonneg hD.le 3),mul_nonneg hH (mul_nonneg hB (pow_nonneg hD.le 3))]
    calc
      _ = C^2*((U^(a+1)+U^(-(1/2 : ℝ))*W^(n-1))*
          (U^(2*a+3)+H*X*W^e+W^(2*n-2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hden : D ≤ C*rv := by
    rw [mul_comm]; exact (div_le_iff₀ hC0).mp hrv
  have h₂ : |pvv/rv^2| ≤ C^3*(B+Z) := by
    rw [abs_div,abs_of_pos (pow_pos hrv0 _)]
    apply (div_le_iff₀ (pow_pos hrv0 _)).mpr
    calc
      _ ≤ C*((B+Z)*D^2) := hnum₂
      _ ≤ C*((B+Z)*(C*rv)^2) := by gcongr
      _ = _ := by ring
  have h₃ : |pv*rvv/rv^3| ≤ (4+2*H)*C^5*(B+Z) := by
    rw [abs_div,abs_of_pos (pow_pos hrv0 _)]
    apply (div_le_iff₀ (pow_pos hrv0 _)).mpr
    calc
      _ ≤ C^2*((4+2*H)*(B+Z)*D^3) := hnum₃
      _ ≤ C^2*((4+2*H)*(B+Z)*(C*rv)^3) := by gcongr
      _ = _ := by ring
  refine (abs_sub_le (pvv/rv^2) 0 (pv*rvv/rv^3)).trans ?_
  simp only [sub_zero,zero_sub,abs_neg]
  exact (add_le_add h₂ h₃).trans_eq (by ring)

-- Calculation from RiiEps/FirstStripBackgroundRegionII.lean.
open Set B0 Elem MiscBGB BdBondi

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2, BG-CEPS §§7.2–7.3):
the selected background's second radial scalar size on its Region II
part. Both second characteristic derivatives come from the landed
background template. Their conversion uses the divided scalar jet,
the actual positive radius, and the frozen matching-curve weight. -/
private theorem first_strip_background_regionII_second_size {n : ℕ} (hn : 4 ≤ n)
    {L : ℝ} (hL : L < 0) :
    ∃ M > 0, ∀ uIn ∈ Ico (-bgSourceCutoff hn hL) 0,
      let P := B0.toUV n '' B0.regionII n L uIn
      let r := bgSourceOutgoingRadius hn hL uIn
      let phi := bgSourceOutgoingScalar hn hL uIn
      ∀ p ∈ P, 0 < |p.1| → |p.1| ≤ 1 → 0 < |p.2| → |p.2| ≤ 1 →
        |radial P r (radial P r phi) p| ≤
          M*(|p.1|^(-(2 : ℝ))+|p.2| * |p.1|^(-(13/2 : ℝ))) := by
  let a := 1-1/(2*(n : ℝ))
  have ha : (b0c n)^2 = a := b0Par_c_sq n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha0 : 0 < a := ha ▸ sq_pos_of_pos (b0Par_c_pos n hn)
  let K := (4 : ℝ)^(-((b0c n)^2*zC (b0c n))/((b0c n)^2+alphaC (b0c n))) *
    |L|^(-1/((b0c n)^2+alphaC (b0c n)))
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _)
  let H := K^(-(1/2 : ℝ))
  have hH : 0 ≤ H := Real.rpow_nonneg hK.le _
  have hcurve (V : ℝ) (hV : 0 < |V|) :
      |uCurve (b0c n) L (-|V|^(2*n))|^(-(1/2 : ℝ)) =
        H*|V|^(-(n : ℝ)/(a+2)) := by
    have hExp : (b0c n)^2/((b0c n)^2+alphaC (b0c n)) = 1/(a+2) := by
      rw [alphaC,ha]
      field_simp
      ring
    unfold uCurve
    rw [abs_neg,abs_of_nonneg (mul_nonneg hK.le (by positivity))]
    rw [Real.mul_rpow hK.le (by positivity),abs_neg,abs_of_nonneg (by positivity : 0 ≤ |V|^(2*n)),
      ← Real.rpow_natCast, hExp,← Real.rpow_mul (abs_nonneg _),← Real.rpow_mul (abs_nonneg _)]
    congr 2
    push_cast
    ring
  let C0 := bgSourceCoefficient hn hL
  have hC0 : 0 < C0 := bgSourceCoefficient_pos hn hL
  let C := max 1 (C0+C0^2)
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hCC : C0 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg C0)).trans (le_max_right _ _)
  let M := C^3+(4+2*H)*C^5
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro uIn huIn P r phi p hp hU hU1 hW hW1
  let U := |p.1|
  let W := |p.2|
  let X := U^(a+2)
  let Y := W^(2*(n : ℝ)-1)
  let rv := partialV P r
  let pv := partialV P phi
  let rvv := partialV P rv
  let pvv := partialV P pv
  have hspec := (bgSource_spec hn hL uIn huIn).2.1
  have hsol := hspec.2.1 3 (by norm_num)
  have hs := hspec.2.2.2.2.2.1 p hp
  rcases hs with ⟨hRadius,_,hRadiusV,_,_,_,_,_,_,_,_,_,hScalarV,_,_,
    hRadiusVV,hScalarVV,_⟩
  have hr : C0⁻¹*U ≤ r p := hRadius
  have hrU : U ≤ C0*r p := by
    rw [← div_eq_inv_mul] at hr
    exact ((div_le_iff₀ hC0).mp hr).trans_eq (mul_comm _ _)
  have hrpos : 0 < r p := (mul_pos (inv_pos.mpr hC0) hU).trans_le hr
  have hRv : (X+Y)/C ≤ rv p := by
    have hraw : C0⁻¹*(U^((b0c n)^2+2)+Y) ≤ rv p := hRadiusV
    rw [ha,← div_eq_inv_mul] at hraw
    exact (div_le_div_of_nonneg_left (by dsimp [X,Y]; positivity) hC0 hCC).trans hraw
  have hRvpos : 0 < rv p := (div_pos (by dsimp [X,Y]; positivity) hCpos).trans_le hRv
  have hPv : |pv p| ≤ C*(U^(a+1)+U^(-(1/2 : ℝ))*W^((n : ℝ)-1)) := by
    have hraw : |pv p| ≤ C0*(W^((n : ℝ)-1)*U^(-(1/2 : ℝ))+U^((b0c n)^2+1)) :=
      hScalarV
    rw [ha,mul_comm (W^_),add_comm] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
  have hRvv : |rvv p| ≤
      C*(U^(2*a+3)+H*X*W^((n : ℝ)-1-(n : ℝ)/(a+2))+W^(2*(n : ℝ)-2)) := by
    have hraw : |rvv p| ≤ C0*(U^(2*(b0c n)^2+3)+U^((b0c n)^2+2)*
        W^((n : ℝ)-1)*|uCurve (b0c n) L (-W^(2*n))|^(-(1/2 : ℝ))+W^(2*(n : ℝ)-2)) :=
      hRadiusVV
    rw [ha,hcurve p.2 hW] at hraw
    have hh : X*W^((n : ℝ)-1)*(H*W^(-(n : ℝ)/(a+2))) =
        H*X*W^((n : ℝ)-1-(n : ℝ)/(a+2)) := by
      rw [show (n : ℝ)-1-(n : ℝ)/(a+2) = ((n : ℝ)-1)+(-(n : ℝ)/(a+2)) by ring,
        Real.rpow_add hW]
      ring
    change |rvv p| ≤ C0*(U^(2*a+3)+X*W^((n : ℝ)-1)*
      (H*W^(-(n : ℝ)/(a+2)))+W^(2*(n : ℝ)-2)) at hraw
    rw [hh] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
  have hPvv : |pvv p| ≤ C*(U^(2*a+2)+U^(-(1/2 : ℝ))*W^((n : ℝ)-2)) := by
    have hraw : |Real.sqrt (r p)*pvv p| ≤
        C0*(W^((n : ℝ)-2)+U^(2*(b0c n)^2+5/2)) :=
      hScalarVV
    rw [ha,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hraw
    have hSqrt : Real.sqrt U ≤ Real.sqrt C0*Real.sqrt (r p) := by
      rw [← Real.sqrt_mul hC0.le]
      exact Real.sqrt_le_sqrt hrU
    have hCSqrt : C0*Real.sqrt C0 ≤ C := by
      have hh : Real.sqrt C0 ≤ 1+C0 := by
        nlinarith only [Real.sq_sqrt hC0.le,sq_nonneg (Real.sqrt C0-1)]
      exact (mul_le_mul_of_nonneg_left hh hC0.le).trans_eq (by ring)
        |>.trans (le_max_right _ _)
    have hsize : |pvv p| * Real.sqrt U ≤
        C*(W^((n : ℝ)-2)+U^(2*a+5/2)) := calc
      _ ≤ Real.sqrt C0*(Real.sqrt (r p)*|pvv p|) := by
        rw [← mul_assoc,mul_comm (Real.sqrt C0*Real.sqrt (r p))]
        exact mul_le_mul_of_nonneg_left hSqrt (abs_nonneg _)
      _ ≤ _ := by
        calc
          _ ≤ Real.sqrt C0*(C0*(W^((n : ℝ)-2)+U^(2*a+5/2))) :=
            mul_le_mul_of_nonneg_left hraw (Real.sqrt_nonneg _)
          _ = (C0*Real.sqrt C0)*(W^((n : ℝ)-2)+U^(2*a+5/2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hCSqrt (by positivity)
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hU)).2 at hsize
    have he : C*(W^((n : ℝ)-2)+U^(2*a+5/2))/Real.sqrt U =
        C*(U^(2*a+2)+U^(-(1/2 : ℝ))*W^((n : ℝ)-2)) := by
      rw [Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg hU.le, mul_assoc,add_mul,
        ← Real.rpow_add hU,show 2*a+5/2 + -(1/2 : ℝ) = 2*a+2 by ring]
      ring
    exact hsize.trans_eq he
  have hdphi := (Calc.contDiffOn_partialV hsol.2.1
    (hsol.2.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 phi P)).differentiableOn
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0) _ hp
  have hdr := (Calc.contDiffOn_partialV hsol.2.1
    (hsol.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 r P)).differentiableOn
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0) _ hp
  have hi := (hasFDerivAt_inv (𝕜 := ℝ) hRvpos.ne').comp_hasFDerivWithinAt p
    hdr.hasFDerivWithinAt
  have hprod := (hdphi.hasFDerivWithinAt.mul hi).fderivWithin (hsol.2.1 p hp)
  change fderivWithin ℝ (fun q => pv q*(rv q)⁻¹) P p = _ at hprod
  have hrad : radial P r (radial P r phi) p = pvv p/(rv p)^2-pv p*rvv p/(rv p)^3 := by
    change partialV P (fun q => pv q/rv q) p/rv p = _
    simp only [div_eq_mul_inv,partialV] at ⊢
    rw [hprod]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
    change (pv p*(rvv p*(-((rv p)^2)⁻¹))+(rv p)⁻¹*pvv p)*(rv p)⁻¹ = _
    field_simp
    <;> ring
  rw [hrad]
  exact first_strip_regionII_second_size (by exact_mod_cast hn) hU hU1 hW hW1 hC hH
    hRv hPv hPvv hRvv


/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2): the background Region II
bound holds with both radial operators taken on the common negative
chart. The first partials identify the radial functions on Region II,
and the second outer partial restricts to that same physical domain. -/
private theorem first_strip_background_common_regionII_second_size {n : ℕ} (hn : 4 ≤ n)
    {L : ℝ} (hL : L < 0) :
    ∃ M > 0, ∀ uIn ∈ Ico (-bgSourceCutoff hn hL) 0,
      let P := B0.toUV n '' B0.regionII n L uIn
      let D := B0.toUV n '' B0.b0D uIn
      let r := bgCommonRadius hn hL uIn
      let phi := bgCommonScalar hn hL uIn
      ∀ p ∈ P, 0 < |p.1| → |p.1| ≤ 1 → 0 < |p.2| → |p.2| ≤ 1 →
        |radial D r (radial D r phi) p| ≤
          M*(|p.1|^(-(2 : ℝ))+|p.2| * |p.1|^(-(13/2 : ℝ))) := by
  obtain ⟨M,hM,hsize⟩ := first_strip_background_regionII_second_size hn hL
  refine ⟨M,hM,?_⟩
  intro uIn huIn P D r phi p hp hU hU1 hW hW1
  let rP := bgSourceOutgoingRadius hn hL uIn
  let phiP := bgSourceOutgoingScalar hn hL uIn
  have hsub : P ⊆ D := Set.image_mono (bgSource_regionII_subset hn hL uIn huIn)
  have hs := (bgSource_spec hn hL uIn huIn).2.1
  have hsolP := hs.2.1 3 (by norm_num)
  have hsolD := bgSource_common_chart_solution hn hL uIn huIn 3 (by norm_num)
  have hparts := bgCommon_regionII_partials hn hL uIn huIn
  have hv : partialV D r p = partialV P rP p := (hparts p hp).2.1
  have hvP : 0 < partialV P rP p := by
    refine lt_of_lt_of_le ?_ ((hs.2.2.2.2.2.1 p hp).2.2.1)
    exact mul_pos (inv_pos.mpr (bgSourceCoefficient_pos hn hL))
      ((Real.rpow_pos_of_pos hU _).trans_le
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)))
  have hEq : EqOn (radial D r phi) (radial P rP phiP) P := by
    intro q hq
    obtain ⟨_,hr,_,hphi⟩ := hparts q hq
    change partialV D r q = partialV P rP q at hr
    change partialV D phi q = partialV P phiP q at hphi
    simp only [radial,hr,hphi]
  have hdiff :
      DifferentiableWithinAt ℝ (radial D r phi) D p := by
    have hphi := (Calc.contDiffOn_partialV hsolD.2.1
      (hsolD.2.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 phi D)).differentiableOn
        (by norm_num : (1 : WithTop ℕ∞) ≠ 0) p (hsub hp)
    have hr := (Calc.contDiffOn_partialV hsolD.2.1
      (hsolD.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 r D)).differentiableOn
        (by norm_num : (1 : WithTop ℕ∞) ≠ 0) p (hsub hp)
    change DifferentiableWithinAt ℝ (partialV D phi) D p at hphi
    change DifferentiableWithinAt ℝ (partialV D r) D p at hr
    change DifferentiableWithinAt ℝ (fun q => partialV D phi q / partialV D r q) D p
    simp only [div_eq_mul_inv]
    exact hphi.mul (hr.inv (hv.trans_ne hvP.ne'))
  have houter : partialV D (radial D r phi) p = partialV P (radial P rP phiP) p :=
    (Model2.partialV_subset hsub hsolP.2.1 hp hdiff).symm.trans (Calc.partialV_congr hEq hp)
  change |partialV D (radial D r phi) p/partialV D r p| ≤ _
  rw [houter,hv]
  exact hsize uIn huIn p hp hU hU1 hW hW1

-- Calculation from RiiEps/FirstStripBackgroundSecond.lean.
open Set Elem B0 MiscBGB BdBondi

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2): the selected background
has the second radial scalar estimate on the whole literal first
strip. Both regions are evaluated using one common radial operator,
including at the matching curve. -/
private theorem first_strip_background_second_radial_bound {n : ℕ} (hn : 4 ≤ n)
    {L : ℝ} (hL : L < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hL ∧
      ∃ E > 0, E ≤ 1/16 ∧ ∃ C > 0,
    ∀ eps uIn : ℝ, 0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 →
      let D := B0.toUV n '' B0.b0D uIn
      let r := bgCommonRadius hn hL uIn
      let phi := bgCommonScalar hn hL uIn
      ∀ p ∈ firstStripSourceDomain n L uIn eps,
        |radial D r (radial D r phi) p| ≤
          C*(|p.1|^(-(2 : ℝ))+|p.2| * |p.1|^(-(13/2 : ℝ))) := by
  obtain ⟨UI,hUI,hUI1,hUIS,CI,hCI,HI⟩ := first_strip_background_common_regionI_second_size hn hL
  obtain ⟨CII,hCII,HII⟩ := first_strip_background_common_regionII_second_size hn hL
  obtain ⟨US,hUS,_,E,hE,hE16,HS⟩ := iifBg_firstStrip_source_split hn (b0Par_c_sq n hn) hL
  let U := min UI US
  let C := max CI CII
  have hUI' : U ≤ UI := min_le_left _ _
  have hUS' : U ≤ US := min_le_right _ _
  have hU1 := hUI'.trans hUI1
  refine ⟨U,lt_min hUI hUS,hU1,hUI'.trans hUIS,E,hE,hE16,C,
    hCI.trans_le (le_max_left _ _),?_⟩
  intro eps uIn he heE huIn D r phi p hp
  have huI : uIn ∈ Ico (-UI) 0 := ⟨(neg_le_neg hUI').trans huIn.1,huIn.2⟩
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hL) 0 := ⟨(neg_le_neg hUIS).trans huI.1,huI.2⟩
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  rw [first_strip_source_eq_image (by omega : 1 ≤ n) hL] at hp
  obtain ⟨z,⟨hz,hEnd⟩,rfl⟩ := hp
  have hs := HS eps uIn z.1 z.2 he heE (hcut.trans hUS') ⟨hz.1,hz.2.1⟩ hz.2.2.1 hEnd
  rcases hs.1 with hI | hII
  · exact (HI uIn huI z (hs.2 hI)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hc : 0 < b0c n^2 := sq_pos_of_pos (b0Par_c_pos n hn)
    have hexp : 1+alphaC (b0c n)/b0c n^2 = b0c n^2+2 := by
      rw [alphaC,mul_div_cancel_left₀ _ hc.ne']
      ring
    have hreg : B0.regionII n L uIn = CriticalCollapse.regionII (b0c n) L uIn := by
      simp only [B0.regionII,CriticalCollapse.regionII,b0vC,b0K,b0z,zC,hexp,neg_mul]
    have hzII : z ∈ B0.regionII n L uIn := by rwa [hreg]
    have hT := bgSource_regionII_subset hn hL uIn huS hzII
    have hU0 := abs_pos.mpr hII.2.1.ne
    have hU1p : |z.1| ≤ 1 := by
      have hcut1 := hcut.trans hU1
      rw [abs_of_neg huIn.2] at hcut1
      rw [abs_of_neg hII.2.1]
      linarith only [hcut1,hT.1]
    have hV0 := abs_pos.mpr (B0.b0Vchart_neg (n := n) hT.2.2).ne
    have hV1 : |B0.b0Vchart n z.2| ≤ 1 := by
      have hz1 : |z.2| ≤ 1 := by
        rw [abs_of_neg hT.2.2]
        rw [abs_of_neg hII.2.1] at hU1p
        linarith only [hT.2.1,hU1p]
      unfold B0.b0Vchart
      rw [abs_neg,abs_of_nonneg (by positivity)]
      exact Real.rpow_le_one (abs_nonneg _) hz1 (by positivity)
    exact (HII uIn huS (B0.toUV n z) ⟨z,hzII,rfl⟩ hU0 hU1p hV0 hV1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

open B0x287

private theorem radial_common_pullback {n : ℕ} (hn : 4 ≤ n) {Λ a : ℝ} (hΛ : Λ < 0)
    (ha : a ∈ Ico (-bgSourceCutoff hn hΛ) 0)
    {r f R F : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 1 r (b0D a))
    (hf : ContDiffOn ℝ 1 f (b0D a))
    (hR : EqOn (R ∘ toUV n) r (b0D a)) (hF : EqOn (F ∘ toUV n) f (b0D a)) :
    let E := toUV n '' b0D a
    EqOn (radial E R F ∘ toUV n) (radial (b0D a) r f) (b0D a) := by
  intro E
  let inv := fun q : ℝ × ℝ => (q.1,b0vOfV n q.2)
  have agree {g G : ℝ × ℝ → ℝ} (h : EqOn (G ∘ toUV n) g (b0D a)) :
      EqOn G (g ∘ inv) E := by
    rintro _ ⟨z,hz,rfl⟩
    have hinv : inv (toUV n z) = z := Prod.ext rfl ((background_power_chart 2 hn).leftInvOn hz.2.2)
    rw [Function.comp_apply,hinv]
    exact h hz
  intro z hz
  have hq : toUV n z ∈ E := mem_image_of_mem _ hz
  have deriv {g G : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (b0D a))
      (h : EqOn (G ∘ toUV n) g (b0D a)) :
      partialV E G (toUV n z) =
        (2*(n:ℝ)*|(toUV n z).2|^(2*(n:ℝ)-1)) * partialV (b0D a) g z :=
    (Calc.partialV_congr (agree h) hq).trans ((bgCommon_pullback_partials hn hΛ a ha hg z hz).2)
  have hJ : 2*(n:ℝ)*|(toUV n z).2|^(2*(n:ℝ)-1) ≠ 0 := by
    have hW := abs_pos.mpr (b0Vchart_neg (n := n) hz.2.2).ne
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (mul_pos (mul_pos two_pos hnR) (Real.rpow_pos_of_pos hW _)).ne'
  change partialV E F (toUV n z) / partialV E R (toUV n z) = _
  rw [deriv hf hF,deriv hr hR,mul_div_mul_left _ _ hJ]
  rfl

/-- The standing background supplies the second radial scalar coefficient of
the Bondi difference interface on the entire perturbed first strip. -/
theorem firstStrip_backgroundSecondRadial {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ U > 0, ∃ E > 0, ∃ B > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb,
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb →
      HasCenterData (b0D a) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo (0:ℝ) E, ∀ p ∈ RrChainC.firstStrip c Λ a ε,
        let Dr := radial (b0D a) (rb ∘ toUV n)
        |Dr (Dr (φb ∘ toUV n)) p| ≤ B*(|p.1|^(-2:ℝ) +
          |b0Vchart n p.2| * |p.1|^(-(13/2:ℝ))) := by
  intro c
  obtain ⟨UB,hUB,_,hUS,EB,hEB,_,B,hB,HB⟩ := first_strip_background_second_radial_bound hn hΛ
  obtain ⟨_,_,UA,hUA,EA,hEA,HA⟩ := firstStrip_c1BackgroundCoefficients hn hΛ
  refine ⟨min UB UA,lt_min hUB hUA,min EB EA,lt_min hEB hEA,B,hB,?_⟩
  intro a ha V₀ hV₀ Ωb rb φb hs hc ε he p hp Dr
  have haB : a ∈ Ico (-UB) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  have haA : a ∈ Ico (-UA) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans ha.1,ha.2⟩
  have haS : a ∈ Ico (-bgSourceCutoff hn hΛ) 0 := ⟨(neg_le_neg hUS).trans haB.1,ha.2⟩
  have hpDb := (HA a haA V₀ hV₀ Ωb rb φb hs hc ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩ p hp).1
  let r := rb ∘ toUV n
  let φ := φb ∘ toUV n
  let D := b0D a
  let T := toUV n '' D
  let R := bgCommonRadius hn hΛ a
  let F := bgCommonScalar hn hΛ a
  have hpT : toUV n p ∈ firstStripSourceDomain n Λ a ε := by
    rw [first_strip_source_eq_image (by omega : 1 ≤ n) hΛ]
    exact ⟨p,hp,rfl⟩
  have canon := HB ε a he.1 (he.2.trans_le (min_le_left _ _)).le haB (toUV n p) hpT
  have hphys := (B0ChainB.paperChart_solutionAndPartialV hn ha.2 hV₀ hs).1
  have heq := Prio12.rr64A_standingBackgroundNegative hn hΛ haS hV₀ hs hc
  have hR : EqOn (R ∘ toUV n) r D := by
    intro z hz
    change bgSourceRadius hn hΛ a (z.1,b0vOfV n (b0Vchart n z.2)) = r z
    rw [b0vOfV_b0Vchart hn hz.2.2]
    exact (heq z hz).2.1.symm
  have hF : EqOn (F ∘ toUV n) φ D := by
    intro z hz
    change bgSourceScalar hn hΛ a (z.1,b0vOfV n (b0Vchart n z.2)) = φ z
    rw [b0vOfV_b0Vchart hn hz.2.2]
    exact (heq z hz).2.2.symm
  have hMono := b0Mono hΛ (hphys.2.2.2.1.of_le (by norm_num))
    hphys.2.2.2.2.2.1 (fun z hz => (hphys.2.2.2.2.2.2 z hz).2.1)
    (fun u hu => (hc.1 (u,u) ⟨hu.1,le_rfl,hu.2⟩).2.mpr rfl)
    (fun u hu => (hc.2 (u,u) ⟨hu.1,le_rfl,hu.2⟩ rfl).1)
  have hv (z : ℝ × ℝ) (hz : z ∈ D) : partialV D r z ≠ 0 := by
    have hl := (hMono z hz).2.1
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hl)
  have hr : ContDiffOn ℝ 1 r D := hphys.2.2.2.1.of_le (by norm_num)
  have hf : ContDiffOn ℝ 1 φ D := hphys.2.2.2.2.1.of_le (by norm_num)
  have hDr : ContDiffOn ℝ 1 (Dr φ) D := radial_operator_contDiffOn hphys.2.1
    (hphys.2.2.2.1.of_le (by norm_num)) (hphys.2.2.2.2.1.of_le (by norm_num)) hv
  have hfirst := radial_common_pullback hn hΛ haS hr hf hR hF
  have hsecond := radial_common_pullback hn hΛ haS hr hDr hR hfirst hpDb
  change radial T R (radial T R F) (toUV n p) = Dr (Dr φ) p at hsecond
  rw [← hsecond]
  exact canon

open O2Chain NCData

/-- The full coefficient premise for the Bondi C² estimates follows from
the two weak logarithmic comparisons and the perturbed structural bounds. -/
theorem firstStrip_bondiCoefficients_of_weakLogs {n : ℕ} (hn : 4 ≤ n) {Λ B M : ℝ}
    (hΛ : Λ < 0) (hB : 0 < B) (hM : 0 < M) :
    let c := b0c n
    ∃ C > 0, ∃ U > 0, ∃ E > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo (0:ℝ) E,
        let d := cEps c ε
        let DB := b0D uIn
        let r := rb ∘ toUV n
        let φ := φb ∘ toUV n
        let γ := Gt36.bondiGamma DB (paperLapse n Ωb) r
        let dv := chartVPartial n (c^2) DB
        let Dr := BdBondi.radial DB r
        ∀ (D : Set (ℝ × ℝ)) (Ωe re : ℝ × ℝ → ℝ),
        let γε := Gt36.bondiGamma D Ωe re
        let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) D
        ∀ p ∈ RrChainC.firstStrip c Λ uIn ε,
          let x := |p.1|
          let y := |b0Vchart n p.2|
          let ℓ := 1 + Real.log (1/x)
          let δm := Real.log (dve re p) - Real.log (dv r p)
          B⁻¹*x ≤ re p → re p ≤ B*x → 0 < partialV D re p →
          |Gt36.bondiGammabar D re p| ≤ B →
          |Real.log (γε p / γ p)| ≤ M*ε*ℓ → |δm| ≤ M*ε*ℓ →
          x / C ≤ r p ∧ r p ≤ C * x ∧ x / C ≤ re p ∧ re p ≤ C * x ∧
          0 < dv r p ∧ 0 < dve re p ∧
          (x^(c^2+2) + y^(2*(n:ℝ)-1)) / C ≤ dv r p ∧
          0 < γ p ∧ γ p ≤ C * x^(-2 : ℝ) ∧
          |Gt36.bondiGammabar DB r p| ≤ C ∧ |Gt36.bondiGammabar D re p| ≤ C ∧
          |partialU DB φ p| ≤ C * x^(-1 : ℝ) ∧
          |dv φ p| ≤ C * (y^((n:ℝ)-1)*x^(-(1/2:ℝ)) + x^(c^2+1)) ∧
          |Dr (Dr φ) p| ≤ C*(x^(-2:ℝ)+y*x^(-(13/2:ℝ))) ∧
          |Real.log (γε p / γ p)| ≤ C*ε*ℓ ∧ |δm| ≤ C*ε*ℓ := by
  intro c
  obtain ⟨U₁,hU₁,E₁,hE₁,A,hA,HA⟩ := firstStrip_backgroundSecondRadial hn hΛ
  let K := max B A
  have hBK : B ≤ K := le_max_left _ _
  have hAK : A ≤ K := le_max_right _ _
  obtain ⟨C,hC,U₂,hU₂,E₂,hE₂,HC⟩ := firstStrip_prescribedBondiCoefficients hn hΛ (hB.trans_le hBK) hM
  refine ⟨C,hC,min U₁ U₂,lt_min hU₁ hU₂,min E₁ E₂,lt_min hE₁ hE₂,?_⟩
  intro a ha V₀ hV₀ Ωb rb φb hs hc ε he d DB r φ γ dv Dr D Ωe re γε dve p hp x y ℓ δm
    rlo rhi hv hg hlog hm
  have cone {z : ℝ} (h : min U₁ U₂ ≤ z) : a ∈ Ico (-z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have cut {z : ℝ} (h : min E₁ E₂ ≤ z) : ε ∈ Ioo (0:ℝ) z := ⟨he.1,he.2.trans_le h⟩
  have h₂ := HA a (cone (min_le_left _ _)) V₀ hV₀ Ωb rb φb hs hc ε (cut (min_le_left _ _)) p hp
  apply HC a (cone (min_le_right _ _)) V₀ hV₀ Ωb rb φb hs hc ε (cut (min_le_right _ _))
    D Ωe re p hp _ _ hv (hg.trans hBK) _ hlog hm
  · exact (mul_le_mul_of_nonneg_right (inv_anti₀ hB hBK) (abs_nonneg _)).trans rlo
  · exact rhi.trans (mul_le_mul_of_nonneg_right hBK (abs_nonneg _))
  · exact h₂.trans (mul_le_mul_of_nonneg_right hAK (by positivity))

end CriticalCollapse.Cond
