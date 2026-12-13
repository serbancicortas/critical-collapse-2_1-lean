module

public import CriticalCollapse.Proofs.O2Chain.BoundaryCurve
public import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange
public import CriticalCollapse.Proofs.GT03.Triangle
public import CriticalCollapse.Proofs.Mono.Monotone
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Proofs.RiiEps.ModelBondi
public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import Mathlib
public import CriticalCollapse.Proofs.RiiEps.Weights
public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.RiiEps.FirstPhysicalChart
public import CriticalCollapse.Proofs.O2Chain.D2MatchingSegment
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

/- Adapted from CriticalCollapse.Proofs.O2Chain.D2BackgroundSegment. -/
namespace CriticalCollapse.O2Chain.FirstStripD2

open Set B0

/-- Graph node O2-D2 (RR-O2 §8.2): the whole first strip is in the
interior closure of the background negative domain, including its
initial outgoing edge. The radius and its outgoing derivative satisfy
positive lower bounds there by the landed B0 monotonicity theorem.
The estimate is for each solution with the prescribed centre data. -/
theorem o2D2_backgroundSegment
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ (Ω2 r φ : ℝ × ℝ → ℝ),
        IsDoubleNullSolution 3 Λ (b0D uIn) Ω2 r φ →
        HasCenterData (b0D uIn) (phiCenterLog c) Ω2 r φ →
        ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ p ∈ firstStrip c Λ uIn ε,
          p ∈ b0D uIn ∩ closure (interior (b0D uIn)) ∧
          |p.1| / 4 ≤ r p ∧ 1 / 2 ≤ partialV (b0D uIn) r p := by
  obtain ⟨U0,hU0,hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  obtain ⟨_,_,K,hK,hcurve⟩ := o2RiL1_matchingComparability n hn c Λ hΛ hc
  let U := min U0 (1 / (2 * K))
  refine ⟨U, lt_min hU0 (by positivity), ?_⟩
  intro uIn huIn Ω2 r φ hs hcentre ε hε p hp
  have hcone : uIn ∈ Ico (-U0) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1, huIn.2⟩
  obtain ⟨hu,hv,_,hu1⟩ := hgeom uIn hcone ε hε p hp
  have hu0 : p.1 < 0 := hu.2.trans_lt (Elem.uEps_neg hε.1)
  have hpu : 0 < |p.1| := abs_pos.mpr hu0.ne
  have hcap : |p.1| ≤ 1 / (2 * K) := by
    have hpU : |p.1| ≤ U := by rw [abs_of_neg hu0]; linarith only [hu.1, huIn.1]
    exact hpU.trans (min_le_right _ _)
  have hmul : K * |p.1| ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hcap hK.le
    have hk : K * (1 / (2 * K)) = 1 / 2 := by field_simp
    rwa [hk] at h
  have hwidth : |p.2| ≤ |p.1| / 2 := by
    have hcv : vCurve ((1 - ε) * c) Λ p.1 < 0 := hp.2.2.1.trans_lt hv
    have hpow := Real.rpow_le_rpow_of_exponent_ge hpu hu1
      (show (2 : ℝ) ≤ c ^ 2 + 2 from le_add_of_nonneg_left (sq_nonneg c))
    rw [Real.rpow_two] at hpow
    calc
      _ ≤ |vCurve ((1 - ε) * c) Λ p.1| := by
        rw [abs_of_neg hv, abs_of_neg hcv]
        exact neg_le_neg hp.2.2.1
      _ ≤ K * |p.1| ^ (c ^ 2 + 2) := (hcurve ε hε p.1 hu0 hu.2 hu1).2
      _ ≤ K * |p.1| ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hpow hK.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hmul hpu.le]
  have hgap : |p.1| / 2 ≤ p.2 - p.1 := by
    rw [abs_of_neg hv, abs_of_neg hu0] at hwidth
    rw [abs_of_neg hu0]
    linarith only [hwidth]
  have hpD : p ∈ b0D uIn := ⟨hu.1, by linarith only [hgap, hpu], hv⟩
  have hint : (interior (b0D uIn)).Nonempty := by
    have hO : IsOpen {q : ℝ × ℝ | uIn < q.1 ∧ q.1 < q.2 ∧ q.2 < 0} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    have hsub : {q : ℝ × ℝ | uIn < q.1 ∧ q.1 < q.2 ∧ q.2 < 0} ⊆ b0D uIn :=
      fun _ hq => ⟨hq.1.le, hq.2.1.le, hq.2.2⟩
    refine ⟨(uIn / 2, uIn / 4), interior_maximal hsub hO ?_⟩
    change uIn < uIn / 2 ∧ uIn / 2 < uIn / 4 ∧ uIn / 4 < 0
    exact ⟨by linarith only [huIn.2], by linarith only [huIn.2], by linarith only [huIn.2]⟩
  have hmono := b0Mono hΛ (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.2.1
    (fun q hq => (hs.2.2.2.2.2.2 q hq).2.1)
    (fun u hu => (hcentre.1 (u, u) ⟨hu.1, le_rfl, hu.2⟩).2.mpr rfl)
    (fun u hu => (hcentre.2 (u, u) ⟨hu.1, le_rfl, hu.2⟩ rfl).1) p hpD
  exact ⟨⟨hpD, GT03.mem_closure_interior_of_convex (convex_b0D uIn) hint hpD⟩,
    by linarith only [hmono.2.2, hgap], hmono.2.1⟩

/-- Graph node O2-D2 (RR-O2 §8.2): the actual first strip is
contained in the closure of its interior, including the matching corner.
Hence a solution domain that covers the strip provides all the interior
accumulation points required for the within-domain transport identities. -/
theorem o2D2_firstStripClosure
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ U > 0, U ≤ 1 / 2 ∧
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo 0 (min (1 / 2 : ℝ) (Elem.eps1 uIn)),
        firstStrip c Λ uIn ε ⊆ closure (interior (firstStrip c Λ uIn ε)) := by
  obtain ⟨U0,hU0,hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  refine ⟨min U0 (1 / 2), lt_min hU0 (by norm_num), min_le_right _ _, ?_⟩
  intro uIn huIn ε hε p hp
  have hu0 : -1 < uIn := by
    have hcap : min U0 (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
    linarith only [huIn.1, hcap]
  have hcone : uIn ∈ Ico (-U0) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1, huIn.2⟩
  have hεhalf := hε.2.trans_le (min_le_left _ _)
  have heps : ε ∈ Ioc 0 (1 / 2 : ℝ) := ⟨hε.1, hεhalf.le⟩
  have hq := o2J2_positiveGap n hn c hc
  have hce : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith only [hεhalf])) (by linarith only [hq.1])
  let uE := Elem.uEps ε
  let g := vCurve ((1 - ε) * c) Λ
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, g q.1 + q.2 * (g uE - g q.1))
  have hE : uE < 0 := Elem.uEps_neg hε.1
  have huE : uIn < uE :=
    ((Elem.bn01_between_iff huIn.2 hu0 hε.1).mpr (hε.2.trans_le (min_le_right _ _))).1
  have hgc : Continuous g := by
    change Continuous (vCurve ((1 - ε) * c) Λ)
    rw [show vCurve ((1 - ε) * c) Λ = fun u =>
      -(Riid288.curveK ((1 - ε) * c) Λ * |u| ^ (((1 - ε) * c) ^ 2 + 2)) from
      funext (Riid288.vCurve_eq hce)]
    exact (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))).neg
  have hF : Continuous F :=
    continuous_fst.prodMk ((hgc.comp continuous_fst).add
      (continuous_snd.mul (continuous_const.sub (hgc.comp continuous_fst))))
  have hmaps : MapsTo F (Ioo uIn uE ×ˢ Ioo 0 1) (interior (firstStrip c Λ uIn ε)) := by
    intro q hq
    let O : Set (ℝ × ℝ) := {z | uIn < z.1 ∧ z.1 < 0 ∧ g z.1 < z.2 ∧ z.2 < g uE}
    have hO : IsOpen O :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt (hgc.comp continuous_fst) continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)))
    have hsub : O ⊆ firstStrip c Λ uIn ε :=
      fun _ hz => ⟨hz.1.le, hz.2.1, hz.2.2.1.le, hz.2.2.2.le⟩
    have hq0 : q.1 < 0 := hq.1.2.trans hE
    have hglt := o2Mj_curveMonotone hce hΛ hq0.le hE.le hq.1.2
    change g q.1 < g uE at hglt
    apply interior_maximal hsub hO
    change uIn < q.1 ∧ q.1 < 0 ∧ g q.1 < g q.1 + q.2 * (g uE - g q.1) ∧
      g q.1 + q.2 * (g uE - g q.1) < g uE
    have hg : 0 < g uE - g q.1 := sub_pos.mpr hglt
    exact ⟨hq.1.1, hq0, lt_add_of_pos_right _ (mul_pos hq.2.1 hg),
      by linarith only [mul_lt_mul_of_pos_right hq.2.2 hg]⟩
  have hpU : p.1 ∈ Icc uIn uE := (hgeom uIn hcone ε heps p hp).1
  have hbot : g p.1 ≤ p.2 := hp.2.2.1
  have htop : p.2 ≤ g uE := hp.2.2.2
  have hrepr : ∃ s ∈ Icc (0 : ℝ) 1, F (p.1,s) = p := by
    by_cases hwidth : g p.1 = g uE
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, Prod.ext rfl ?_⟩
      change g p.1 + 0 * (g uE - g p.1) = p.2
      rw [zero_mul, add_zero]
      exact le_antisymm hbot (htop.trans_eq hwidth.symm)
    · have hd : 0 < g uE - g p.1 := sub_pos.mpr (lt_of_le_of_ne (hbot.trans htop) hwidth)
      refine ⟨(p.2 - g p.1) / (g uE - g p.1), ⟨div_nonneg (sub_nonneg.mpr hbot) hd.le, ?_⟩,
        Prod.ext rfl ?_⟩
      · exact (div_le_one hd).mpr (sub_le_sub_right htop _)
      · change g p.1 + (p.2 - g p.1) / (g uE - g p.1) * (g uE - g p.1) = p.2
        rw [div_mul_cancel₀ _ hd.ne']
        ring
  obtain ⟨s, hs, hFs⟩ := hrepr
  have hpoint : (p.1,s) ∈ closure (Ioo uIn uE ×ˢ Ioo 0 1) := by
    rw [closure_prod_eq, closure_Ioo huE.ne, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact ⟨hpU, hs⟩
  exact hFs ▸ hF.continuousAt.continuousWithinAt.mem_closure hpoint hmaps

end CriticalCollapse.O2Chain.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.FirstStripBondiOperators. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
open CriticalCollapse.O2Chain.FirstStripD2
open Set Gt36 BdBondi

/-- RIIE1-BD (RIIE1-CLOSE §6.2), the polynomials for the Bondi
derivatives used by the six paired estimates. The frozen derivatives
are taken in the physical double-null domain. -/
theorem first_strip_bondi_operator_identities
    {L : ℝ} {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hclosed : D ⊆ closure (interior D))
    (hrv : ∀ p ∈ D, 0 < partialV D r p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : r p ≠ 0) :
    let R := radial D r
    let G := bondiGamma D O r
    let b := bondiGammabar D r
    let N := partialU D phi
    let P := R phi
    let Q := R P
    R G p = G p*r p*P p^2 ∧
    R (R G) p = G p*(r p^2*P p^4+P p^2+2*r p*P p*Q p) ∧
    R b p = -L*G p*r p ∧
    R (R b) p = -L*(G p+G p*r p^2*P p^2) ∧
    R N p = b p*P p*(r p)⁻¹/4-N p*(r p)⁻¹/2 := by
  intro R G b N P Q
  have hD := hsol.2.1
  have hregR : ContDiffOn ℝ 4 r D := hsol.2.2.2.1
  have hregG : ContDiffOn ℝ 3 G D := hsol.2.2.1.div
    (Calc.contDiffOn_partialV hD hregR) (fun z hz => (hrv z hz).ne')
  have hregP : ContDiffOn ℝ 2 P D := radial_operator_contDiffOn hD
    (hregR.of_le (by norm_num)) hsol.2.2.2.2.1 (fun z hz => (hrv z hz).ne')
  have hG1 (z : ℝ × ℝ) (hz : z ∈ D) : R G z = G z*r z*P z^2 := by
    have hG0 : 0 < G z := div_pos (hsol.2.2.2.2.2.1 z hz) (hrv z hz)
    have hx := bdBondi_logGamma hsol hz (hrv z hz).ne'
    unfold radial at hx
    rw [model_partialV_log (hD z hz) (hregG.differentiableOn (by norm_num) z hz) hG0.ne'] at hx
    change partialV D G z/G z/partialV D r z = r z*P z^2 at hx
    change partialV D G z/partialV D r z = G z*r z*P z^2
    field_simp [hG0.ne',(hrv z hz).ne'] at hx ⊢
    linear_combination hx
  have dG := hregG.differentiableOn (by norm_num) p hp
  have dP := hregP.differentiableOn (by norm_num) p hp
  have dr := hregR.differentiableOn (by norm_num) p hp
  have hrr : R r p = 1 := div_self (hrv p hp).ne'
  have hG2 : R (R G) p = G p*(r p^2*P p^4+P p^2+2*r p*P p*Q p) := by
    change radial D r (R G) p = _
    rw [radial_congr (f := R G) (g := fun z => G z*r z*(P z*P z))
      (fun z hz => by simpa only [pow_two] using hG1 z hz) hp,
      radial_mul (r := r) (f := fun z => G z*r z) (g := fun z => P z*P z)
        (hD p hp) (dG.mul dr) (dP.mul dP),
      radial_mul (r := r) (f := G) (g := r) (hD p hp) dG dr,
      radial_mul (r := r) (f := P) (g := P) (hD p hp) dP dP]
    change (R G p*r p+G p*R r p)*(P p*P p)+
      G p*r p*(Q p*P p+P p*Q p) = _
    rw [hG1 p hp,hrr]
    ring
  have hb2 := bdBondi_gammabar_radial_two hsol hclosed (fun z hz => (hrv z hz).ne') hp
  change R (R b) p = -L*(G p+r p*R G p) at hb2
  rw [hG1 p hp] at hb2
  have hN1 : R N p = b p*P p*(r p)⁻¹/4-N p*(r p)⁻¹/2 := by
    change partialV D (partialU D phi) p / partialV D r p =
      (-2*partialU D r p)*(partialV D phi p/partialV D r p)*(r p)⁻¹/4 -
        partialU D phi p*(r p)⁻¹/2
    rw [bdBondi_nullPhi_w hsol hp (hclosed hp) hr]
    field_simp [hr,(hrv p hp).ne']
    ring
  refine ⟨hG1 p hp,hG2,bdBondi_gammabar_radial hsol hp (hclosed hp),?_,hN1⟩
  rw [hb2]
  ring

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedModelTransport. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
open CriticalCollapse.O2Chain.FirstStripD2
open Set Gt36 BdBondi

private theorem partial_quotient {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {p v : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (df : DifferentiableWithinAt ℝ f D p)
    (dg : DifferentiableWithinAt ℝ g D p) (hg : g p ≠ 0) :
    fderivWithin ℝ (fun z => f z/g z) D p v =
      (fderivWithin ℝ f D p v*g p-f p*fderivWithin ℝ g D p v)/(g p)^2 := by
  have hi := (hasFDerivAt_inv' hg).comp_hasFDerivWithinAt p dg.hasFDerivWithinAt
  have hd := (df.hasFDerivWithinAt.mul hi).fderivWithin hD
  have he := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T v) hd
  change (fderivWithin ℝ (fun z => f z*(g z)⁻¹) D p) v = _ at he
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
    neg_apply, ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul] at he
  rw [show (fun z => f z/g z) = (fun z => f z*(g z)⁻¹) by
    funext z
    exact div_eq_mul_inv _ _, he]
  field_simp [hg]
  ring

private theorem radial_quotient {D : Set (ℝ × ℝ)} {r f g : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (df : DifferentiableWithinAt ℝ f D p)
    (dg : DifferentiableWithinAt ℝ g D p) (hg : g p ≠ 0) (hr : partialV D r p ≠ 0) :
    radial D r (fun z => f z/g z) p =
      (radial D r f p*g p-f p*radial D r g p)/(g p)^2 := by
  unfold radial
  rw [show partialV D (fun z => f z/g z) p =
    (partialV D f p*g p-f p*partialV D g p)/(g p)^2 from partial_quotient hD df dg hg]
  field_simp [hg,hr]

private theorem incoming_radial_commutator {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosed : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D) (hr : ContDiffOn ℝ 2 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hV : partialV D r p ≠ 0) :
    partialU D (radial D r f) p = radial D r (partialU D f) p -
      partialU D (partialV D r) p/partialV D r p*radial D r f p := by
  have dq := (Calc.contDiffOn_partialV hD (n := 1) hf).differentiableOn one_ne_zero p hp
  have dr := (Calc.contDiffOn_partialV hD (n := 1) hr).differentiableOn one_ne_zero p hp
  unfold radial
  rw [show partialU D (fun z => partialV D f z/partialV D r z) p =
    (partialU D (partialV D f) p*partialV D r p-
      partialV D f p*partialU D (partialV D r) p)/(partialV D r p)^2 from
      partial_quotient (hD p hp) dq dr hV,
    Calc.partialV_partialU_comm hD hclosed hf hp]
  field_simp [hV]

/-- RIIE1-D2SHARP (RR-O2 §8.2), the second radial scalar equation in
the source double-null fields. The commutator with the incoming partial
contributes the second half of the lapse coefficient. -/
theorem second_radial_scalar_model_transport
    {L : ℝ} {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hclosed : D ⊆ closure (interior D))
    (hV : ∀ p ∈ D, 0 < partialV D r p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 < r p) :
    let R := radial D r
    let G := bondiGamma D O r
    let P := R phi
    let Q := R P
    let N := partialU D phi
    let ru := partialU D r
    partialU D Q p =
      -(ru p/(2*r p)+L*G p*r p)*Q p
      -(3*L/4)*G p*P p-(L/2)*G p*r p^2*P p^3
      +3*(ru p*P p+N p)/(4*r p^2) := by
  intro R G P Q N ru
  have hD := hsol.2.1
  have hR := hsol.2.2.2.1
  have hPhi := hsol.2.2.2.2.1
  have hP : ContDiffOn ℝ 2 P D := radial_operator_contDiffOn hD
    (hR.of_le (by norm_num)) hPhi (fun z hz => (hV z hz).ne')
  have hG : ContDiffOn ℝ 3 G D := hsol.2.2.1.div
    (Calc.contDiffOn_partialV hD hR) (fun z hz => (hV z hz).ne')
  have hru : ContDiffOn ℝ 3 ru D := Calc.contDiffOn_partialU hD hR
  have hN : ContDiffOn ℝ 2 N D := Calc.contDiffOn_partialU hD hPhi
  have hr0 := hr.ne'
  have hv0 := (hV p hp).ne'
  have dP := hP.differentiableOn (by norm_num) p hp
  have dr := hR.differentiableOn (by norm_num) p hp
  have dG := hG.differentiableOn (by norm_num) p hp
  have dru := hru.differentiableOn (by norm_num) p hp
  have dN := hN.differentiableOn (by norm_num) p hp
  have hRv (z : ℝ × ℝ) (hz : z ∈ D) :
      partialU D (partialV D r) z = (L/2)*G z*r z*partialV D r z := by
    have h := (hsol.2.2.2.2.2.2 z hz).2.1
    change 2*partialU D (partialV D r) z = L*O z*r z at h
    change _ = (L/2)*(O z/partialV D r z)*r z*partialV D r z
    field_simp [(hV z hz).ne']
    linarith only [h]
  let rhs := fun z => (-L/2)*(G z*r z*P z)+(-1/2)*((ru z*P z+N z)/r z)
  have hP1 (z : ℝ × ℝ) (hz : z ∈ D) (hrz : 0 < r z) : partialU D P z = rhs z := by
    have h := (hsol.2.2.2.2.2.2 z hz).1
    change 2*r z*partialU D (partialV D phi) z =
      -(ru z*partialV D phi z)-partialV D r z*N z at h
    have dq := (Calc.contDiffOn_partialV hD (n := 2) hPhi).differentiableOn
      (by norm_num) z hz
    have dvr := (Calc.contDiffOn_partialV hD (n := 3) hR).differentiableOn
      (by norm_num) z hz
    change partialU D (fun z => partialV D phi z/partialV D r z) z = _
    rw [show partialU D (fun w => partialV D phi w/partialV D r w) z =
      (partialU D (partialV D phi) z*partialV D r z-
        partialV D phi z*partialU D (partialV D r) z)/(partialV D r z)^2 from
      partial_quotient (hD z hz) dq dvr (hV z hz).ne', hRv z hz]
    change _ = (-L/2)*(G z*r z*(partialV D phi z/partialV D r z))+
      (-1/2)*((ru z*(partialV D phi z/partialV D r z)+N z)/r z)
    field_simp [(hV z hz).ne',hrz.ne']
    linear_combination h
  obtain ⟨hG1,_,_,_,hN1⟩ := first_strip_bondi_operator_identities hsol hclosed hV hp hr0
  change R G p = G p*r p*P p^2 at hG1
  change R N p = (-2*ru p)*P p*(r p)⁻¹/4-N p*(r p)⁻¹/2 at hN1
  have hru1 : R ru p = (L/2)*G p*r p := by
    change partialV D (partialU D r) p/partialV D r p = _
    rw [Calc.partialV_partialU_comm hD hclosed (hR.of_le (by norm_num)) hp, hRv p hp]
    field_simp [hv0]
  have hRad : R r p = 1 := div_self hv0
  have hcomm := incoming_radial_commutator hD hclosed hP (hR.of_le (by norm_num)) hp hv0
  change partialU D Q p = R (partialU D P) p-
    partialU D (partialV D r) p/partialV D r p*Q p at hcomm
  dsimp only [R] at hcomm hG1 hN1 hru1 hRad
  have hevent : partialU D P =ᶠ[nhdsWithin p D] rhs := by
    have hpos : ∀ᶠ z in nhdsWithin p D, 0 < r z :=
      (hR.continuousOn p hp).eventually (lt_mem_nhds hr)
    filter_upwards [self_mem_nhdsWithin,hpos] with z hz hrz
    exact hP1 z hz hrz
  have heq : radial D r (partialU D P) p = radial D r rhs p := by
    unfold radial partialV
    rw [hevent.fderivWithin_eq_of_mem hp]
  rw [hcomm,heq,hRv p hp]
  dsimp only [rhs]
  have dProd : DifferentiableWithinAt ℝ (fun z => G z*r z*P z) D p :=
    (dG.mul dr).mul dP
  have dSum : DifferentiableWithinAt ℝ (fun z => ru z*P z+N z) D p :=
    (dru.mul dP).add dN
  have dQuot : DifferentiableWithinAt ℝ (fun z => (ru z*P z+N z)/r z) D p :=
    by
      rw [show (fun z => (ru z*P z+N z)/r z) = (fun z => ru z*P z+N z)*r⁻¹ by
        funext z
        exact div_eq_mul_inv _ _]
      exact dSum.mul (dr.inv hr0)
  rw [radial_add (f := fun z => (-L/2)*(G z*r z*P z))
      (g := fun z => (-1/2)*((ru z*P z+N z)/r z)) (hD p hp)
      (dProd.const_mul _) (dQuot.const_mul _),
    radial_const_mul (f := fun z => G z*r z*P z) _ (hD p hp) dProd,
    radial_const_mul (f := fun z => (ru z*P z+N z)/r z) _ (hD p hp)
      dQuot,
    radial_mul (f := fun z => G z*r z) (g := P) (hD p hp) (dG.mul dr) dP,
    radial_mul (f := G) (g := r) (hD p hp) dG dr,
    radial_quotient (f := fun z => ru z*P z+N z) (g := r)
      (hD p hp) dSum dr hr0 hv0,
    radial_add (f := fun z => ru z*P z) (g := N) (hD p hp) (dru.mul dP) dN,
    radial_mul (f := ru) (g := P) (hD p hp) dru dP]
  change (-L/2)*((R G p*r p+G p*R r p)*P p+G p*r p*Q p)+
    (-1/2)*(((R ru p*P p+ru p*Q p+R N p)*r p-(ru p*P p+N p)*R r p)/(r p)^2)
    - ((L/2)*G p*r p*partialV D r p)/partialV D r p*Q p = _
  dsimp only [R]
  rw [hG1,hru1,hN1,hRad]
  field_simp [hr0,hv0]
  ring

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedTransportKernel. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
open CriticalCollapse.O2Chain.FirstStripD2
open Set MeasureTheory

/-- RIIE1-D2SHARP (RR-O2 §8.2), the characteristic integral and
its kernel bound for the second radial scalar transport. The two
factors in the integrating factor are the radius and the outgoing
radius derivative along the characteristic. The sign assumptions
give a propagator between zero and one in the backward integration. -/
theorem retained_second_scalar_transport {L u uC : ℝ}
    {radius radiusV radiusU gamma theta source : ℝ → ℝ}
    (hu : u ≤ uC) (hL : L ≤ 0)
    (hr : ∀ s ∈ Icc u uC, 0 < radius s)
    (hrV : ∀ s ∈ Icc u uC, 0 < radiusV s)
    (hrU : ∀ s ∈ Icc u uC, radiusU s ≤ 0)
    (hg : ∀ s ∈ Icc u uC, 0 ≤ gamma s)
    (hR : ∀ s ∈ Icc u uC, HasDerivWithinAt radius (radiusU s) (Icc u uC) s)
    (hRV : ∀ s ∈ Icc u uC,
      HasDerivWithinAt radiusV (L/2 * gamma s * radius s * radiusV s) (Icc u uC) s)
    (hsource : ContinuousOn source (Icc u uC))
    (htheta : ∀ s ∈ Icc u uC, HasDerivWithinAt theta
      (-(radiusU s/(2*radius s) + L*gamma s*radius s)*theta s + source s)
      (Icc u uC) s) :
    let K := fun s => Real.sqrt (radius s/radius u)*(radiusV s/radiusV u)^2
    (∀ s ∈ Icc u uC, 0 ≤ K s ∧ K s ≤ 1) ∧
    theta u = K uC*theta uC - ∫ s in u..uC, K s*source s := by
  intro K
  have huI : u ∈ Icc u uC := ⟨le_rfl,hu⟩
  have hantiR : AntitoneOn radius (Icc u uC) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hR s hs).continuousWithinAt)
      (fun s hs => (hR s (interior_subset hs)).mono interior_subset)
      (fun s hs => hrU s (interior_subset hs))
  have hantiV : AntitoneOn radiusV (Icc u uC) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hRV s hs).continuousWithinAt)
      (fun s hs => (hRV s (interior_subset hs)).mono interior_subset)
    intro s hs
    have h := interior_subset hs
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hL (by norm_num))
          (hg s h)) (hr s h).le) (hrV s h).le
  refine ⟨?_,?_⟩
  · intro s hs
    have hratioR : radius s/radius u ≤ 1 :=
      (div_le_one (hr u huI)).mpr (hantiR huI hs hs.1)
    have hratioV : radiusV s/radiusV u ≤ 1 :=
      (div_le_one (hrV u huI)).mpr (hantiV huI hs hs.1)
    have hratioV0 : 0 ≤ radiusV s/radiusV u := div_nonneg (hrV s hs).le (hrV u huI).le
    have hroot : Real.sqrt (radius s/radius u) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hratioR
    have hsquare : (radiusV s/radiusV u)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hratioV0 hratioV 2
    refine ⟨by dsimp only [K]; positivity,?_⟩
    exact (mul_le_of_le_one_left (sq_nonneg _) hroot).trans hsquare
  let m := fun s => Real.sqrt (radius s)*radiusV s^2
  have hM : 0 < m u := mul_pos (Real.sqrt_pos.2 (hr u huI)) (sq_pos_of_pos (hrV u huI))
  have hm (s : ℝ) (hs : s ∈ Icc u uC) : HasDerivWithinAt m
      ((radiusU s/(2*radius s) + L*gamma s*radius s)*m s) (Icc u uC) s := by
    have hh := ((hR s hs).sqrt (hr s hs).ne').mul ((hRV s hs).pow 2)
    convert hh using 1
    dsimp only [m, Pi.pow_apply]
    have ht := Real.sqrt_pos.2 (hr s hs)
    field_simp [(hr s hs).ne',ht.ne']
    rw [pow_two (Real.sqrt (radius s)),Real.mul_self_sqrt (hr s hs).le]
    ring
  have hprod (s : ℝ) (hs : s ∈ Icc u uC) :
      HasDerivWithinAt (fun t => m t*theta t) (m s*source s) (Icc u uC) s := by
    convert (hm s hs).mul (htheta s hs) using 1
    ring
  have hINT : IntervalIntegrable (fun s => m s*source s) volume u uC := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    exact (show ContinuousOn m (Icc u uC) from fun s hs =>
      (hm s hs).continuousWithinAt).mul hsource
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu
    (fun s hs => (hprod s hs).continuousWithinAt)
    (fun s hs => ((hprod s ⟨hs.1.le,hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt) hINT
  have hK (s : ℝ) : K s = m s/m u := by
    dsimp only [K,m]
    rw [Real.sqrt_div' (radius s) (hr u huI).le,div_pow, mul_div_mul_comm]
  simp only [hK]
  have hI :
      (∫ s in u..uC, m s/m u*source s) = (∫ s in u..uC, m s*source s)/m u := by
    simp_rw [div_mul_eq_mul_div]
    exact intervalIntegral.integral_div (m u) (fun s => m s*source s)
  rw [hI,hFTC]
  field_simp [hM.ne']
  ring

/-- RIIE1-D2SHARP (RR-O2 §8.2 and review C-AQ): the exact
paired characteristic formula. The difference of transport coefficients
multiplies the background second derivative, with `1-eps` retained.
This gives the integral whose source terms enter the retained-weight estimates. -/
theorem retained_paired_second_scalar_transport {L u uC eps : ℝ}
    {radius radiusV radiusU gamma thetaE thetaB sourceE sourceB coeffB : ℝ → ℝ}
    (hu : u ≤ uC) (hL : L ≤ 0)
    (hr : ∀ s ∈ Icc u uC, 0 < radius s)
    (hrV : ∀ s ∈ Icc u uC, 0 < radiusV s)
    (hrU : ∀ s ∈ Icc u uC, radiusU s ≤ 0)
    (hg : ∀ s ∈ Icc u uC, 0 ≤ gamma s)
    (hR : ∀ s ∈ Icc u uC, HasDerivWithinAt radius (radiusU s) (Icc u uC) s)
    (hRV : ∀ s ∈ Icc u uC,
      HasDerivWithinAt radiusV (L/2 * gamma s * radius s * radiusV s) (Icc u uC) s) :
    let coeffE := fun s => radiusU s/(2*radius s) + L*gamma s*radius s
    let diff := fun s => thetaE s-(1-eps)*thetaB s
    let source := fun s =>
      sourceE s-(1-eps)*sourceB s-(1-eps)*(coeffE s-coeffB s)*thetaB s
    let K := fun s => Real.sqrt (radius s/radius u)*(radiusV s/radiusV u)^2
    ContinuousOn source (Icc u uC) →
    (∀ s ∈ Icc u uC, HasDerivWithinAt thetaE
      (-coeffE s*thetaE s + sourceE s) (Icc u uC) s) →
    (∀ s ∈ Icc u uC, HasDerivWithinAt thetaB
      (-coeffB s*thetaB s + sourceB s) (Icc u uC) s) →
    (∀ s ∈ Icc u uC, 0 ≤ K s ∧ K s ≤ 1) ∧
    diff u = K uC*diff uC - ∫ s in u..uC, K s*source s := by
  intro coeffE diff source K hsource hE hB
  apply retained_second_scalar_transport hu hL hr hrV hrU hg hR hRV hsource
  intro s hs
  change HasDerivWithinAt diff (-coeffE s*diff s+source s) (Icc u uC) s
  convert (hE s hs).sub ((hB s hs).const_mul (1-eps)) using 1
  dsimp only [diff,source]
  ring

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedWeights. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
open CriticalCollapse.O2Chain.FirstStripD2

/-- Graph node RIIE1-D2SHARP (review C-AQ): the saturated retained
middle envelope yields the uniform 377/64 cost after extracting one |V|. -/
theorem retained_saturated_bound {n U W : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hWU : W ≤ U^((3-1/(2*n))/(2*n))) :
    W^(n-2)*U^(-2*(1-1/(2*n))-9/2) ≤ W*U^(-(377/64 : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hid : ((3-1/(2*n))/(2*n))*(n-3)-2*(1-1/(2*n))-9/2 =
      -(5+15/(4*n)-3/(4*n^2)) := by field_simp; ring
  have hp : W^(n-2) = W*W^(n-3) := by
    calc
      W^(n-2) = W^((1 : ℝ)+(n-3)) := by congr 1; ring
      _ = W^((1 : ℝ))*W^(n-3) := Real.rpow_add hW _ _
      _ = _ := by rw [Real.rpow_one]
  calc
    _ = W*(W^(n-3)*U^(-2*(1-1/(2*n))-9/2)) := by rw [hp]; ring
    _ ≤ W*((U^((3-1/(2*n))/(2*n)))^(n-3)*U^(-2*(1-1/(2*n))-9/2)) := by
      gcongr
      linarith
    _ = W*U^(-(5+15/(4*n)-3/(4*n^2))) := by
      rw [← Real.rpow_mul hU.le,← Real.rpow_add hU]
      congr 2
      linarith only [hid]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith [saturated_exponent hn])) hW.le

/-- Graph node RIIE1-D2SHARP (review C-AQ): the nonsaturated middle
term uses the lower W threshold, with uniform cost 327/56. -/
theorem retained_nonsaturated_bound {n U W : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hWU : U^((3-1/(2*n))/(2*n-1)) ≤ W) :
    U^(1-1/(2*n)+3/2)*W^(-5*n+1) ≤ W*U^(-(327/56 : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have ha : (7/8 : ℝ) ≤ 1-1/(2*n) := by
    have hh : 1/(2*n) ≤ (1/8 : ℝ) := (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by nlinarith)
    linarith
  have hid : 1-1/(2*n)+3/2+((3-1/(2*n))/(2*n-1))*(-5*n) =
      -(1+5/(1-1/(2*n))-(1-1/(2*n))) := by
    field_simp
    ring
  have hp : W^(-5*n+1) = W*W^(-5*n) := by
    calc
      W^(-5*n+1) = W^((1 : ℝ)+(-5*n)) := by congr 1; ring
      _ = W^((1 : ℝ))*W^(-5*n) := Real.rpow_add hW _ _
      _ = _ := by rw [Real.rpow_one]
  calc
    _ = W*(U^(1-1/(2*n)+3/2)*W^(-5*n)) := by rw [hp]; ring
    _ ≤ W*(U^(1-1/(2*n)+3/2)*(U^((3-1/(2*n))/(2*n-1)))^(-5*n)) := by
      apply mul_le_mul_of_nonneg_left _ hW.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hWU (by linarith)
    _ = W*U^(-(1+5/(1-1/(2*n))-(1-1/(2*n)))) := by
      rw [← Real.rpow_mul hU.le,← Real.rpow_add hU,hid]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith [nonsaturated_exponent ha])) hW.le

/-- Graph node RIIE1-D2SHARP (review C-AQ): any fixed polynomial in
the logarithmic loss is bounded by an arbitrarily small power loss, with
an explicit coefficient independent of U and epsilon. -/
theorem logarithmic_power_loss {U delta : ℝ} (k : ℕ)
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 < delta) :
    (1+|Real.log U|)^k ≤ (1+1/delta)^k*U^(-delta*(k : ℝ)) := by
  have hl : Real.log U ≤ 0 := Real.log_nonpos hU.le hU1
  have hp1 : 1 ≤ U^(-delta) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hU hU1
      (by linarith : -delta ≤ 0)
  have hx := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hU (-delta))
  rw [Real.log_rpow hU] at hx
  have hbase : 1+|Real.log U| ≤ (1+1/delta)*U^(-delta) := by
    rw [abs_of_nonpos hl]
    apply (mul_le_mul_iff_right₀ hd).mp
    have hh := mul_le_mul_of_nonneg_left hp1 hd.le
    field_simp [hd.ne']
    nlinarith only [hx,hh]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|Real.log U|) hbase k
  have hhpow : (U^(-delta))^k = U^(-delta*(k : ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]
  rw [mul_pow,hhpow] at hh
  exact hh

/-- Graph node RIIE1-D2SHARP (review C-AQ): all fixed logarithmic
powers and any loss smaller than the strict 23/64 margin are absorbed into
the printed sharp remainder exponent 25/4. No transport envelope is assumed. -/
theorem retained_log_absorption {q loss : ℝ} (k : ℕ)
    (hq : q ≤ (377/64 : ℝ)) (hloss : loss < (23/64 : ℝ)) :
    ∃ C > 0, ∀ U : ℝ, 0 < U → U ≤ 1 →
      U^(-q-loss)*(1+|Real.log U|)^k ≤ C*U^(-(25/4 : ℝ)) := by
  let delta := (23/64-loss)/((k : ℝ)+1)
  have hd : 0 < delta := by dsimp [delta]; positivity
  have htotal : q+loss+delta*(k : ℝ) ≤ (25/4 : ℝ) := by
    have hid : delta*((k : ℝ)+1) = 23/64-loss := by dsimp [delta]; field_simp
    nlinarith only [hid,hq,hd]
  refine ⟨(1+1/delta)^k,by positivity,?_⟩
  intro U hU hU1
  calc
    _ ≤ U^(-q-loss)*((1+1/delta)^k*U^(-delta*(k : ℝ))) :=
      mul_le_mul_of_nonneg_left (logarithmic_power_loss k hU hU1 hd) (by positivity)
    _ = (1+1/delta)^k*U^(-(q+loss+delta*(k : ℝ))) := by
      rw [mul_left_comm,← Real.rpow_add hU]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) (by positivity)

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedCharacteristic. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
open CriticalCollapse.O2Chain.FirstStripD2
open Set Gt36 BdBondi MeasureTheory

private theorem along_incoming_hasDeriv {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {a b V t : ℝ} (hmap : MapsTo (fun s => (s,V)) (Icc a b) D)
    (df : DifferentiableOn ℝ f D) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => f (s,V)) (partialU D f (t,V)) (Icc a b) t := by
  exact (df _ (hmap ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivAt_id t).hasDerivWithinAt.prodMk (hasDerivWithinAt_const t _ V)) hmap

private theorem characteristic_scalar_inputs
    {L a b V : ℝ} {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hclosed : D ⊆ closure (interior D))
    (hrV : ∀ p ∈ D, 0 < partialV D r p)
    (hmap : MapsTo (fun s => (s,V)) (Icc a b) D)
    (hr : ∀ s ∈ Icc a b, 0 < r (s,V)) :
    let radius := fun s => r (s,V)
    let radiusV := fun s => partialV D r (s,V)
    let radiusU := fun s => partialU D r (s,V)
    let gamma := fun s => bondiGamma D O r (s,V)
    let P := fun s => radial D r phi (s,V)
    let Q := fun s => radial D r (radial D r phi) (s,V)
    let N := fun s => partialU D phi (s,V)
    let coeff := fun s => radiusU s/(2*radius s)+L*gamma s*radius s
    let source := fun s => -(3*L/4)*gamma s*P s-
      (L/2)*gamma s*(radius s)^2*(P s)^3+3*(radiusU s*P s+N s)/(4*(radius s)^2)
    ContinuousOn coeff (Icc a b) ∧ ContinuousOn source (Icc a b) ∧
    ContinuousOn Q (Icc a b) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt radius (radiusU s) (Icc a b) s) ∧
      (∀ s ∈ Icc a b,
        HasDerivWithinAt radiusV (L/2*gamma s*radius s*radiusV s) (Icc a b) s) ∧
      (∀ s ∈ Icc a b,
        HasDerivWithinAt Q (-coeff s*Q s+source s) (Icc a b) s) := by
  intro radius radiusV radiusU gamma P Q N coeff source
  have hD := hsol.2.1
  have hR := hsol.2.2.2.1
  have hF := hsol.2.2.2.2.1
  have hRV : ContDiffOn ℝ 3 (partialV D r) D := Calc.contDiffOn_partialV hD hR
  have hRU : ContDiffOn ℝ 3 (partialU D r) D := Calc.contDiffOn_partialU hD hR
  have hN : ContDiffOn ℝ 2 (partialU D phi) D := Calc.contDiffOn_partialU hD hF
  have hG : ContDiffOn ℝ 3 (bondiGamma D O r) D :=
    hsol.2.2.1.div hRV (fun z hz => (hrV z hz).ne')
  have hP : ContDiffOn ℝ 2 (radial D r phi) D :=
    radial_operator_contDiffOn hD (hR.of_le (by norm_num)) hF (fun z hz => (hrV z hz).ne')
  have hQ : ContDiffOn ℝ 1 (radial D r (radial D r phi)) D :=
    radial_operator_contDiffOn hD (hR.of_le (by norm_num)) hP (fun z hz => (hrV z hz).ne')
  have c (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f D) :
      ContinuousOn (fun s => f (s,V)) (Icc a b) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have cR : ContinuousOn radius (Icc a b) := c r hR.continuousOn
  have cRU : ContinuousOn radiusU (Icc a b) := c _ hRU.continuousOn
  have cN : ContinuousOn N (Icc a b) := c _ hN.continuousOn
  have cP : ContinuousOn P (Icc a b) := c _ hP.continuousOn
  have cG : ContinuousOn gamma (Icc a b) := c _ hG.continuousOn
  have hR0 (s : ℝ) (hs : s ∈ Icc a b) : radius s ≠ 0 := (hr s hs).ne'
  have cCoeff : ContinuousOn coeff (Icc a b) :=
    (cRU.div (continuousOn_const.mul cR) (fun s hs => mul_ne_zero (by norm_num) (hR0 s hs))).add
      ((continuousOn_const.mul cG).mul cR)
  have cSource : ContinuousOn source (Icc a b) :=
    (((continuousOn_const.mul cG).mul cP).sub
      (((continuousOn_const.mul cG).mul (cR.pow 2)).mul (cP.pow 3))).add
      ((continuousOn_const.mul ((cRU.mul cP).add cN)).div
        (continuousOn_const.mul (cR.pow 2))
        (fun s hs => mul_ne_zero (by norm_num) (pow_ne_zero _ (hR0 s hs))))
  refine ⟨cCoeff,cSource,c _ hQ.continuousOn,?_,?_,?_⟩
  · exact fun s hs => along_incoming_hasDeriv hmap (hR.differentiableOn (by norm_num)) hs
  · intro s hs
    have h := (hsol.2.2.2.2.2.2 _ (hmap hs)).2.1
    change 2*partialU D (partialV D r) (s,V) = L*O (s,V)*radius s at h
    have he : partialU D (partialV D r) (s,V) = L/2*gamma s*radius s*radiusV s := by
      change _ = L/2*(O (s,V)/radiusV s)*radius s*radiusV s
      have hV0 : radiusV s ≠ 0 := (hrV _ (hmap hs)).ne'
      field_simp [hV0]
      linarith only [h]
    rw [← he]
    exact along_incoming_hasDeriv hmap (hRV.differentiableOn (by norm_num)) hs
  · intro s hs
    have he :
        partialU D (radial D r (radial D r phi)) (s,V) = -coeff s*Q s+source s := by
      have h := second_radial_scalar_model_transport hsol hclosed hrV (hmap hs) (hr s hs)
      dsimp only at h
      dsimp only [coeff,Q,source,radiusU,radius,gamma,P,N]
      rw [h]
      ring
    rw [← he]
    exact along_incoming_hasDeriv hmap (hQ.differentiableOn (by norm_num)) hs

/-- RIIE1-D2SHARP (RR-O2 §8.2 and review C-AQ), the normalization and
backward integral for the paired second radial scalar derivative of two
actual solutions. Both outgoing chart coordinates stay fixed along their
respective incoming segments. All transport coefficients are evaluated
from those solutions. -/
theorem retained_paired_model_characteristic
    {L a b V Veps eps : ℝ} {D De : Set (ℝ × ℝ)}
    {O r phi Oe re phie : ℝ × ℝ → ℝ}
    (hL : L ≤ 0) (hab : a ≤ b)
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hsolE : IsDoubleNullSolution 3 L De Oe re phie)
    (hclosed : D ⊆ closure (interior D)) (hclosedE : De ⊆ closure (interior De))
    (hV : ∀ p ∈ D, 0 < partialV D r p)
    (hVE : ∀ p ∈ De, 0 < partialV De re p)
    (hmap : MapsTo (fun s => (s,V)) (Icc a b) D)
    (hmapE : MapsTo (fun s => (s,Veps)) (Icc a b) De)
    (hr : ∀ s ∈ Icc a b, 0 < r (s,V))
    (hrE : ∀ s ∈ Icc a b, 0 < re (s,Veps))
    (hUE : ∀ s ∈ Icc a b, partialU De re (s,Veps) ≤ 0) :
    let force := fun (D : Set (ℝ × ℝ)) (O r phi : ℝ × ℝ → ℝ) (z : ℝ × ℝ) =>
      let G := bondiGamma D O r z
      let P := radial D r phi z
      let N := partialU D phi z
      let ru := partialU D r z
      (-(3*L/4)*G*P-(L/2)*G*(r z)^2*P^3+3*(ru*P+N)/(4*(r z)^2))
    let coeff := fun (D : Set (ℝ × ℝ)) (O r : ℝ × ℝ → ℝ) (z : ℝ × ℝ) =>
      partialU D r z/(2*r z)+L*bondiGamma D O r z*r z
    let Q := fun s => radial D r (radial D r phi) (s,V)
    let Qe := fun s => radial De re (radial De re phie) (s,Veps)
    let diff := fun s => Qe s-(1-eps)*Q s
    let source := fun s =>
      force De Oe re phie (s,Veps)-(1-eps)*force D O r phi (s,V)-
      (1-eps)*(coeff De Oe re (s,Veps)-coeff D O r (s,V))*Q s
    let K := fun s => Real.sqrt (re (s,Veps)/re (a,Veps))*
      (partialV De re (s,Veps)/partialV De re (a,Veps))^2
    (∀ s ∈ Icc a b, 0 ≤ K s ∧ K s ≤ 1) ∧
      diff a = K b*diff b - intervalIntegral (fun s => K s*source s) a b volume := by
  intro force coeff Q Qe diff source K
  obtain ⟨cB,fB,qB,_,_,eB⟩ := characteristic_scalar_inputs hsol hclosed hV hmap hr
  obtain ⟨cE,fE,_,derE,derVE,eE⟩ :=
    characteristic_scalar_inputs hsolE hclosedE hVE hmapE hrE
  have hsource : ContinuousOn source (Icc a b) :=
    (fE.sub (continuousOn_const.mul fB)).sub
      ((continuousOn_const.mul (cE.sub cB)).mul qB)
  exact retained_paired_second_scalar_transport hab hL
    hrE (fun s hs => hVE _ (hmapE hs)) hUE
    (fun s hs => (div_pos (hsolE.2.2.2.2.2.1 _ (hmapE hs)) (hVE _ (hmapE hs))).le)
    derE derVE (coeffB := fun s => coeff D O r (s,V)) hsource eE eB

/-- RIIE1-D2SHARP (RR-O2 §8.2), the incoming characteristic through
a point of the literal first strip reaches the matching curve before
the source cutoff. Its fixed outgoing coordinate in the perturbed
chart is the image of the background coordinate along the segment. -/
theorem first_strip_matching_characteristic (n : ℕ) (hn : 4 ≤ n)
    {L uIn eps u V : ℝ} (hL : L < 0) (he1 : eps < 1)
    (hp : (u,V) ∈ firstStripSourceDomain n L uIn eps) :
    let edge := fun s => B0.b0Vchart n (vCurve ((1-eps)*Elem.b0c n) L s)
    let S := firstStripSourceDomain n L uIn eps
    let Se := (fun p : ℝ × ℝ => (p.1, firstChartCoordinate (n : ℝ) eps p.2)) '' S
    ∃ uC ∈ Icc u (sourceConeCutoff eps), edge uC = V ∧
      MapsTo (fun s => (s,V)) (Icc u uC) S ∧
      MapsTo (fun s => (s,firstChartCoordinate (n : ℝ) eps V)) (Icc u uC) Se := by
  intro edge S Se
  let c := (1-eps)*Elem.b0c n
  have hn1 : 1 ≤ n := by omega
  have hc : 0 < c := mul_pos (sub_pos.mpr he1) (Elem.b0Par_c_pos n hn)
  have hcut : sourceConeCutoff eps < 0 := by
    unfold sourceConeCutoff
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hVneg (s : ℝ) (hs : s < 0) : vCurve c L s < 0 := by
    unfold vCurve
    exact neg_neg_of_pos (by positivity [abs_pos.mpr hL.ne, abs_pos.mpr hs.ne])
  have hcont : Continuous edge := by
    have hcurve : Continuous (vCurve c L) := by
      have hp : 1+alphaC c/c^2 = c^2+2 := by
        rw [alphaC,mul_div_cancel_left₀ _ (sq_pos_of_pos hc).ne']
        ring
      unfold vCurve
      rw [hp]
      exact (continuous_const.mul
        (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))).neg
    exact (show Continuous (B0.b0Vchart n) from by
      unfold B0.b0Vchart
      exact (continuous_abs.rpow_const (fun _ => Or.inr (by positivity))).neg).comp hcurve
  have hmono : MonotoneOn edge (Icc u (sourceConeCutoff eps)) := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hst
    · exact le_rfl
    have hs0 := hs.2.trans_lt hcut
    have ht0 := ht.2.trans_lt hcut
    exact ((B0.b0Vchart_lt_iff hn1 (hVneg s hs0) (hVneg t ht0)).2
      (source_curve_strictMono hc hL hs0 ht0 hst)).le
  have hV : V ∈ Icc (edge u) (edge (sourceConeCutoff eps)) := ⟨hp.2.2.1,hp.2.2.2⟩
  obtain ⟨uC,hC,heq⟩ := intermediate_value_Icc hp.2.1 hcont.continuousOn hV
  have hmap : MapsTo (fun s => (s,V)) (Icc u uC) S := by
    intro s hs
    have hsu : s ∈ Icc u (sourceConeCutoff eps) := ⟨hs.1,hs.2.trans hC.2⟩
    refine ⟨hp.1.trans hs.1,hsu.2,?_,hp.2.2.2⟩
    exact (hmono hsu hC hs.2).trans_eq heq
  exact ⟨uC,hC,heq,hmap,fun s hs => mem_image_of_mem _ (hmap hs)⟩

/-- RIIE1-D2SHARP (RR-O2 §8.3(i), review C-AQ), the contribution of
the matching-curve scalar datum. The squared outgoing-radius ratio
retains enough of the outgoing-coordinate power to absorb the small
curve-datum loss before the final estimate. -/
theorem retained_matching_boundary_bound {n U W s eps loss C K B kernel data : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U)
    (hW : 0 < W) (hW1 : W ≤ 1) (hs : 0 < s)
    (he : 0 ≤ eps) (hloss : 0 ≤ loss)
    (hC : 0 < C) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    let a := 1-1/(2*n)
    let beta := (a+2)/(2*n)
    let q := a^2+5*a/2+1+loss
    loss ≤ beta →
    W ≤ C*s^beta →
    |kernel| ≤ K*s^(1/2 : ℝ)*(W^(4*n-2)*U^(-2*a-9/2)) →
    |data| ≤ B*eps*s^(-q-1/2) →
    |kernel*data| ≤ K*B*C^(q/beta)*eps*W^(n-2)*U^(-2*a-9/2) := by
  intro a beta q hl hcurve hkernel hdata
  have hn0 : 0 < n := by linarith
  have ha : 7/8 ≤ a := by
    have hx : 1/(2*n) ≤ (1/8 : ℝ) := (div_le_iff₀ (by positivity : 0 < 2*n)).2
      (by nlinarith)
    dsimp [a]
    linarith
  have hb : 0 < beta := div_pos (by linarith) (by positivity)
  have hq : 0 ≤ q := by dsimp [q]; positivity [show 0 ≤ a by linarith]
  have hx : a^2+5*a/2+1 = beta*(3*n-1) := by
    dsimp [a,beta]
    field_simp [hn0.ne']
    ring
  have hexp : 4*n-2-q/beta = n-1-loss/beta := by
    rw [show q = (a^2+5*a/2+1)+loss by rfl,hx,add_div,mul_div_cancel_left₀ _ hb.ne']
    ring
  have hsp : s^(-q) ≤ C^(q/beta)*W^(-q/beta) := by
    have hCW := (div_le_iff₀ hC).2 (show W ≤ s^beta*C from by simpa [mul_comm] using hcurve)
    have h := Real.rpow_le_rpow_of_nonpos (div_pos hW hC) hCW
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hb.le)
    rw [← Real.rpow_mul hs.le,show beta*(-q/beta) = -q by field_simp [hb.ne'],
      Real.div_rpow hW.le hC.le,div_eq_mul_inv,← Real.rpow_neg hC.le,
      show -(-q/beta) = q/beta by ring, mul_comm (W^(-q/beta))] at h
    exact h
  have hp : n-2 ≤ 4*n-2-q/beta := by
    have hlb : loss/beta ≤ 1 := (div_le_one hb).2 hl
    rw [hexp]
    linarith
  have hw : W^(4*n-2-q/beta) ≤ W^(n-2) := Real.rpow_le_rpow_of_exponent_ge hW hW1 hp
  calc
    |kernel*data| = |kernel| * |data| := abs_mul _ _
    _ ≤ (K*s^(1/2 : ℝ)*(W^(4*n-2)*U^(-2*a-9/2)))*(B*eps*s^(-q-1/2)) :=
      mul_le_mul hkernel hdata (abs_nonneg _) (by positivity)
    _ = K*B*eps*(W^(4*n-2)*U^(-2*a-9/2))*s^(-q) := by
      rw [show -q = (1/2 : ℝ)+(-q-1/2) by ring, Real.rpow_add hs]
      ring
    _ ≤ K*B*eps*(W^(4*n-2)*U^(-2*a-9/2))*(C^(q/beta)*W^(-q/beta)) :=
      mul_le_mul_of_nonneg_left hsp (by positivity)
    _ = K*B*C^(q/beta)*eps*W^(4*n-2-q/beta)*U^(-2*a-9/2) := by
      rw [show 4*n-2-q/beta = (4*n-2)+(-q/beta) by ring,
        Real.rpow_add hW (4*n-2) (-q/beta)]
      ring
    _ ≤ K*B*C^(q/beta)*eps*W^(n-2)*U^(-2*a-9/2) := by
      gcongr

/-- RIIE1-D2SHARP (review C-AQ), the strip-width estimate converts
the retained matching-boundary envelope to the sharp outgoing
remainder with the actual width coefficient. -/
theorem retained_matching_boundary_width {n U W Cw : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W) (hCw : 0 < Cw) :
    let a := 1-1/(2*n)
    let beta := (a+2)/(2*n)
    W ≤ Cw*U^beta →
    W^(n-2)*U^(-2*a-9/2) ≤ Cw^(n-3)*W*U^(-(25/4 : ℝ)) := by
  intro a beta hwidth
  let w := W/Cw
  have hw : 0 < w := div_pos hW hCw
  have hwU : w ≤ U^((3-1/(2*n))/(2*n)) := by
    have hf : a+2 = 3-1/(2*n) := by dsimp only [a]; ring
    apply (div_le_iff₀ hCw).2
    simpa only [beta,hf,mul_comm Cw] using hwidth
  have hbound := retained_saturated_bound hn hU hU1 hw hwU
  change w^(n-2)*U^(-2*a-9/2) ≤ w*U^(-(377/64 : ℝ)) at hbound
  have hWw : Cw*w = W := mul_div_cancel₀ W hCw.ne'
  calc
    W^(n-2)*U^(-2*a-9/2) = Cw^(n-2)*(w^(n-2)*U^(-2*a-9/2)) := by
      rw [← mul_assoc,← Real.mul_rpow hCw.le hw.le,hWw]
    _ ≤ Cw^(n-2)*(w*U^(-(377/64 : ℝ))) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hCw.le _)
    _ = Cw^(n-3)*W*U^(-(377/64 : ℝ)) := by
      rw [show n-2 = (n-3)+1 by ring,Real.rpow_add hCw,Real.rpow_one,← hWw]
      ring
    _ ≤ Cw^(n-3)*W*U^(-(25/4 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)) (by positivity)

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Geometry. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.O2Chain.FirstStripD2 CriticalCollapse.RiiEps.FirstStripD2

open Set Elem NCData B0 O2Chain

private theorem d2sharp_strip_eq {c L uIn e : ℝ}
    (hL : L < 0) (he : 0 < e) (hc : cEps c e ≠ 0) :
    RrChainC.firstStrip c L uIn e = O2Chain.firstStrip c L uIn e := by
  have hcurve (u : ℝ) : vCurveEps c L e u = vCurve ((1-e)*c) L u := by
    simp only [vCurveEps, zEps, alphaEps, cEps, vCurve, zC, alphaC, neg_mul,
      Real.rpow_eq_pow]
  have hcap : vCurveEps c L e (uEps e) < 0 :=
    vCurveEps_neg c L e _ hL hc (uEps_neg he)
  ext p
  change (uIn ≤ p.1 ∧ p.1 ≤ uEps e ∧ vCurveEps c L e p.1 ≤ p.2 ∧ p.2 ≤ 0) ∧
      p.2 ≤ vCurveEps c L e (uEps e) ↔ _
  constructor
  · rintro ⟨⟨hIn, hu, hlo, _⟩, hhi⟩
    exact ⟨hIn, hu.trans_lt (uEps_neg he),
      by simpa only [hcurve] using hlo, by simpa only [hcurve] using hhi⟩
  · rintro ⟨hIn, hu, hlo, hhi⟩
    rw [← hcurve] at hlo hhi
    have hce : 0 < ((1-e)*c)^2 := sq_pos_of_ne_zero hc
    have hEnd : p.1 ≤ uEps e := by
      by_contra! hlt
      have hh := o2Mj_curveMonotone hce hL (uEps_neg he).le hu.le hlt
      change vCurve ((1-e)*c) L (uEps e) < vCurve ((1-e)*c) L p.1 at hh
      rw [← hcurve, ← hcurve] at hh
      exact hh.not_ge (hlo.trans hhi)
    exact ⟨⟨hIn,hEnd,hlo,(hhi.trans_lt hcap).le⟩,hhi⟩

/-- Fixed characteristic, endpoint power comparisons, and interior approximation on
the same first strip that occurs in the D2SHARP contract. -/
theorem d2sharp_characteristic {n : ℕ} (hn : 4 ≤ n) {L : ℝ} (hL : L < 0) :
    ∃ U > 0, ∃ K > 0, ∃ k > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ e ∈ Ioo 0 (min (1/2 : ℝ) (eps1 uIn)),
      let c := b0c n
      let S := RrChainC.firstStrip c L uIn e
      let β := (c^2+2)/(2*(n : ℝ))
      S ⊆ closure (interior S) ∧
      ∀ p ∈ S,
        let b := uCurve (cEps c e) L p.2
        let W := |b0Vchart n p.2|
        p ∈ b0D uIn ∧ p.1 < 0 ∧ |p.1| ≤ 1 ∧
        b ∈ Icc p.1 (uEps e) ∧ b < 0 ∧
        vCurve (cEps c e) L b = p.2 ∧
        (∀ t ∈ Icc p.1 b, (t,p.2) ∈ S) ∧ 0 < W ∧ W ≤ 1 ∧
        W ≤ K*|b|^β ∧ W ≤ K*|p.1|^β ∧
        k*W^(2*(n : ℝ)/(c^2+2)) ≤ |b| := by
  let c := b0c n
  have hc := b0Par_c_sq n hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨UG,hUG,HG⟩ := o2C2w_stripGeometry n hn c L hL hc
  obtain ⟨US,hUS,k,hk,HS⟩ := o2D2_matchingSegment n hn c L hL hc
  obtain ⟨UI,hUI,_,HI⟩ := o2D2_firstStripClosure n hn c L hL hc
  obtain ⟨_,_,C,hC,HC⟩ := o2RiL1_matchingComparability n hn c L hL hc
  let U := min UG (min US UI)
  let K := C^(1/(2*(n : ℝ)))
  refine ⟨U,lt_min hUG (lt_min hUS hUI),K,Real.rpow_pos_of_pos hC _,k,hk,?_⟩
  intro uIn huIn e he c' S β
  have cone {Z : ℝ} (hZ : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg hZ).trans huIn.1,huIn.2⟩
  have heHalf : e ∈ Ioc 0 (1/2 : ℝ) := ⟨he.1,
    (he.2.trans_le (min_le_left _ _)).le⟩
  have hcE : cEps c e ≠ 0 :=
    mul_ne_zero (by linarith only [heHalf.2]) (b0Par_c_pos n hn).ne'
  have hS : S = O2Chain.firstStrip c L uIn e := d2sharp_strip_eq hL he.1 hcE
  refine ⟨by rw [hS]; exact HI uIn (cone (by dsimp [U]; simp)) e he,?_⟩
  intro p hp b W
  have hp' := hS ▸ hp
  obtain ⟨hu,hv,hvu,hx⟩ := HG uIn (cone (min_le_left _ _)) e heHalf p hp'
  obtain ⟨hb,hb0,hInv,hSeg,hW,hW1,hLower⟩ :=
    HS uIn (cone (by dsimp [U]; simp)) e heHalf p hp'
  change b ∈ Icc p.1 (uEps e) at hb
  change b < 0 at hb0
  change vCurve ((1-e)*c) L b = p.2 at hInv
  have hu0 : p.1 < 0 := hu.2.trans_lt (uEps_neg he.1)
  have hb1 : |b| ≤ |p.1| := by
    rw [abs_of_neg hb0,abs_of_neg hu0]
    exact neg_le_neg hb.1
  have hvu' : p.1 ≤ p.2 := by
    rw [abs_of_neg hv, abs_of_neg hu0] at hvu
    linarith only [hvu]
  have hComp := (HC e heHalf b hb0 hb.2 (hb1.trans hx)).2
  change |vCurve ((1-e)*c) L b| ≤ _ at hComp
  rw [hInv] at hComp
  have hWb : W ≤ K*|b|^β := by
    change |- |p.2|^(1/(2*(n : ℝ)))| ≤ _
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hh := Real.rpow_le_rpow (abs_nonneg _) hComp
      (by positivity : 0 ≤ 1/(2*(n : ℝ)))
    rwa [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (abs_nonneg b),
      mul_one_div] at hh
  exact ⟨⟨hu.1,hvu',hv⟩,hu0,hx,hb,hb0,hInv,
    fun t ht => hS.symm ▸ hSeg t ht,hW,hW1,hWb,
    hWb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg b) hb1 (by dsimp [β]; positivity))
      (Real.rpow_nonneg hC.le _)),hLower⟩

end CriticalCollapse.Cond.FirstStripD2
