module

public import CriticalCollapse.Proofs.RrChainB.DeltaSystem
public import CriticalCollapse.Proofs.Ri211.PowerKernels
public import CriticalCollapse.Proofs.Rij276.NullMajorants
public import CriticalCollapse.Proofs.Alg30.RR63DC2J0
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section
namespace CriticalCollapse.Prio7
open Set MeasureTheory DoubleNull RiEps

/-- Graph node RR-63-DC2, D2uu-r (RR-63D-C2, section 5.2):
the outgoing derivative of the actual pure incoming radius difference
is the incoming derivative of the radius wave source. All commutations
use within-domain derivatives, including boundary points. -/
theorem rr63Dc2_incomingRadiusCommuted {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hpi : ∀ q ∈ D, q ∈ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialU D (partialU D (radiusDifference r rE))) p =
      (L/2)*partialU D (fun q => OE q*rE q-O q*r q) p := by
  let f := radiusDifference r rE
  have hf : ContDiffOn ℝ 3 f D :=
    (he.2.2.2.1.of_le (by norm_num)).sub (hs.2.2.2.1.of_le (by norm_num))
  have hD := hs.2.1
  have hcomm : EqOn (partialV D (partialU D f)) (partialU D (partialV D f)) D :=
    fun q hq => (partialU_partialV_comm (hf.of_le (by norm_num)) hD hq (hpi q hq)).symm
  have hwave : EqOn (partialU D (partialV D f))
      (fun q => (L/2)*(OE q*rE q-O q*r q)) D := by
    intro q hq
    have hdiff : EqOn (partialV D f)
        (fun z => partialV D rE z-partialV D r z) D := by
      intro z hz
      exact partialV_sub (hD z hz)
        (he.2.2.2.1.differentiableOn (by norm_num) z hz)
        (hs.2.2.2.1.differentiableOn (by norm_num) z hz)
    rw [partialU_congr hdiff hq,partialU_sub (hD q hq)
      (differentiableWithinAt_partialV (he.2.2.2.1.of_le (by norm_num)) hD hq)
      (differentiableWithinAt_partialV (hs.2.2.2.1.of_le (by norm_num)) hD hq)]
    have hB := (hs.2.2.2.2.2.2 q hq).2.1
    have hE := (he.2.2.2.2.2.2 q hq).2.1
    linarith only [hB,hE]
  rw [← partialU_partialV_comm (contDiffOn_partialU hf hD) hD hp (hpi p hp),
    partialU_congr hcomm hp,partialU_congr hwave hp]
  exact GT03.partialU_const_mul _ (hD p hp)
    ((he.2.2.1.differentiableOn (by norm_num) p hp).mul
      (he.2.2.2.1.differentiableOn (by norm_num) p hp) |>.sub
    ((hs.2.2.1.differentiableOn (by norm_num) p hp).mul
      (hs.2.2.2.1.differentiableOn (by norm_num) p hp)))

/-- Graph node RR-63-DC2, D2uu-r (RR-63D-C2, section 5.2):
the wave-source difference has exactly the five terms displayed in the
source. Logarithmic lapse derivatives are derived from positive source
lapses rather than supplied as differentiation identities. -/
theorem rr63Dc2_incomingRadiusFiveTerms {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let dr := radiusDifference r rE
    let lE := partialU D (fun q => Real.log (OE q)) p
    let dl := lE-partialU D (fun q => Real.log (O q)) p
    partialU D (fun q => OE q*rE q-O q*r q) p =
      (OE p-O p)*partialU D rE p+O p*partialU D dr p+
      dr p*OE p*lE+r p*(OE p-O p)*lE+r p*O p*dl := by
  intro dr lE dl
  have hD := hs.2.1 p hp
  have dO := hs.2.2.1.differentiableOn (by norm_num) p hp
  have dOE := he.2.2.1.differentiableOn (by norm_num) p hp
  have drB := hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have drE := he.2.2.2.1.differentiableOn (by norm_num) p hp
  have hO : O p ≠ 0 := (hs.2.2.2.2.2.1 p hp).ne'
  have hOE : OE p ≠ 0 := (he.2.2.2.2.2.1 p hp).ne'
  dsimp only [dr,lE,dl,radiusDifference]
  rw [show radiusDifference r rE = (fun q => rE q-r q) from rfl]
  rw [partialU_sub (f := fun q => OE q*rE q) (g := fun q => O q*r q)
      hD (dOE.mul drE) (dO.mul drB),
    partialU_mul hD dOE drE,partialU_mul hD dO drB,
    partialU_sub hD drE drB,GT03.partialU_log hD dOE hOE,
    GT03.partialU_log hD dO hO]
  field_simp
  ring

/-- Graph node RR-63-DC2, D2uu-r (RR-63D-C2, section 5.2):
all five wave-source terms obey a common majorant. The variables here
are the actual lapse/radius jets in the following application; these
numerical hypotheses are explicit analytic suppliers. -/
theorem rr63Dc2_incomingSourceMajorant
    {r U O OE ruE dr dru lE dl E B S P : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hr : 0 ≤ r) (hrU : r ≤ U)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hS : 0 ≤ S) (hSP : S ≤ P)
    (hO : |O| ≤ B*S) (hOE : |OE| ≤ B*S)
    (hOD : |OE-O| ≤ B*E*P) (hruE : |ruE| ≤ 1)
    (hdr : |dr| ≤ B*E*r^2*U) (hdru : |dru| ≤ B*E*r*U)
    (hlE : |lE| ≤ B/U) (hdl : |dl| ≤ B*E/U) :
    |(OE-O)*ruE+O*dru+dr*OE*lE+r*(OE-O)*lE+r*O*dl| ≤
      (B+3*B^2+B^3)*E*P := by
  have hP : 0 ≤ P := hS.trans hSP
  have hr1 : r ≤ 1 := hrU.trans hU1
  have hru : r*U ≤ 1 := (mul_le_mul hr1 hU1 hU.le (by norm_num)).trans_eq (one_mul 1)
  have t1 : |(OE-O)*ruE| ≤ B*E*P := by
    rw [abs_mul]
    exact (mul_le_mul hOD hruE (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have t2 : |O*dru| ≤ B^2*E*P := by
    rw [abs_mul]
    calc
      _ ≤ (B*S)*(B*E*r*U) := mul_le_mul hO hdru (abs_nonneg _) (by positivity)
      _ = B^2*E*S*(r*U) := by ring
      _ ≤ B^2*E*P*1 := by gcongr
      _ = _ := mul_one _
  have t3 : |dr*OE*lE| ≤ B^3*E*P := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (B*E*r^2*U)*(B*S)*(B/U) := by gcongr
      _ = B^3*E*S*r^2 := by field_simp
      _ ≤ B^3*E*P*1^2 := by gcongr
      _ = _ := by ring
  have t4 : |r*(OE-O)*lE| ≤ B^2*E*P := by
    rw [abs_mul,abs_mul,abs_of_nonneg hr]
    calc
      _ ≤ r*(B*E*P)*(B/U) := by gcongr
      _ ≤ U*(B*E*P)*(B/U) := by gcongr
      _ = _ := by field_simp
  have t5 : |r*O*dl| ≤ B^2*E*P := by
    rw [abs_mul,abs_mul,abs_of_nonneg hr]
    calc
      _ ≤ r*(B*S)*(B*E/U) := by gcongr
      _ ≤ U*(B*P)*(B*E/U) := by gcongr
      _ = _ := by field_simp
  have H1 := abs_add_le ((OE-O)*ruE+O*dru+dr*OE*lE+r*(OE-O)*lE) (r*O*dl)
  have H2 := abs_add_le ((OE-O)*ruE+O*dru+dr*OE*lE) (r*(OE-O)*lE)
  have H3 := abs_add_le ((OE-O)*ruE+O*dru) (dr*OE*lE)
  have H4 := abs_add_le ((OE-O)*ruE) (O*dru)
  nlinarith only [H1,H2,H3,H4,t1,t2,t3,t4,t5]

/-- Graph node RR-63-DC2, D2uu-r (RR-63D-C2, sections 5.1–5.2):
the exact subcritical outgoing power integral. This retains the constant
1/(1-a), which is at most 4n for the source exponent a=c^2+theta. -/
theorem rr63Dc2_subcriticalOutgoingIntegral {u v a : ℝ}
    (huv : u ≤ v) (hv : v < 0) (ha : a < 1) :
    (∫ t in u..v, |u/t|^a) ≤ |u|/(1-a) := by
  have hu : u < 0 := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hi : (∫ t in u..v, |u/t|^a) =
      |u|^a*(∫ t in u..v, |t|^(-a)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le huv] at ht
    have ht0 : 0 < |t| := abs_pos.mpr (ht.2.trans_lt hv).ne
    dsimp only
    rw [abs_div,Real.div_rpow hU.le ht0.le,Real.rpow_neg ht0.le,div_eq_mul_inv]
  rw [hi]
  have hk := Ri211.riaEs_positive_power_integral huv hv (by linarith : 0 < 1-a)
  rw [show 1-a-1 = -a by ring] at hk
  calc
    _ ≤ |u|^a*(|u|^(1-a)/(1-a)) :=
      mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hU.le _)
    _ = |u|/(1-a) := by
      rw [← mul_div_assoc,← Real.rpow_add hU]
      simp only [add_sub_cancel,Real.rpow_one]

/-- Graph node RR-63-DC2, D2uu-r (RR-63D-C2, section 5.2):
the centre value of the pure incoming radius difference vanishes,
by the landed radius-jet theorem and the full centre-data predicates. -/
theorem rr63Dc2_incomingRadiusCenter {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L u : ℝ}
    {gB gE : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hdB : HasCenterData D gB O r phi)
    (hdE : HasCenterData D gE OE rE phiE)
    (hdiag : ∀ s : ℝ, (s,s) ∈ D →
      UniqueDiffWithinAt ℝ {t : ℝ | (t,t) ∈ D} s)
    (hpi : (u,u) ∈ closure (interior D)) (hp : (u,u) ∈ D) :
    partialU D (partialU D (radiusDifference r rE)) (u,u) = 0 := by
  have jets {O r phi : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
      (h : IsDoubleNullSolution 3 L D O r phi)
      (hd : HasCenterData D g O r phi) :
      partialU D (partialU D r) (u,u) = 0 := by
    exact (Alg30.rr63Dc2J0_radiusJet h.2.1
      (h.2.2.2.1.of_le (by norm_num)) hdiag hpi hp
      (fun t ht => (hd.1 (t,t) ht).2.mpr rfl)
      (fun t ht => (hd.2 (t,t) ht rfl).1)
      (h.2.2.2.2.2.2 (u,u) hp).2.1).2.2.2
  have hfun : EqOn (partialU D (radiusDifference r rE))
      (fun q => partialU D rE q-partialU D r q) D := by
    intro q hq
    exact partialU_sub (hs.2.1 q hq)
      (he.2.2.2.1.differentiableOn (by norm_num) q hq)
      (hs.2.2.2.1.differentiableOn (by norm_num) q hq)
  rw [partialU_congr hfun hp,partialU_sub (hs.2.1 (u,u) hp)
    (differentiableWithinAt_partialU (he.2.2.2.1.of_le (by norm_num)) hs.2.1 hp)
    (differentiableWithinAt_partialU (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hp),
    jets he hdE,jets hs hdB,sub_self]

/-- Graph node RR-63-DC2, D2uu-r (RR-63D-C2, section 5.2):
derive the commuted equation, bound its five terms, and integrate from
the regular centre. The remaining analytic inputs are the source lapse
and radius difference estimates; neither a third radius derivative bound
nor an integration identity is assumed. The factor E is eps/theta in
the source application. -/
theorem rr63Dc2_incomingRadiusSecondOnSegment {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L u v s a E B : ℝ}
    {gB gE : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hdB : HasCenterData D gB O r phi)
    (hdE : HasCenterData D gE OE rE phiE)
    (hdiag : ∀ t : ℝ, (t,t) ∈ D →
      UniqueDiffWithinAt ℝ {z : ℝ | (z,z) ∈ D} t)
    (hpi : ∀ q ∈ D, q ∈ closure (interior D))
    (huv : u ≤ v) (hv : v < 0) (hU1 : |u| ≤ 1)
    (ha : a < 1) (hsa : s ≤ a) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hbounds : ∀ t ∈ Ioo u v,
      let q : ℝ × ℝ := (u,t)
      let dr := radiusDifference r rE
      let lE := partialU D (fun z => Real.log (OE z)) q
      let dl := lE-partialU D (fun z => Real.log (O z)) q
      0 ≤ r q ∧ r q ≤ |u| ∧
      |O q| ≤ B*|u/t|^s ∧ |OE q| ≤ B*|u/t|^s ∧
      |OE q-O q| ≤ B*E*|u/t|^a ∧ |partialU D rE q| ≤ 1 ∧
      |dr q| ≤ B*E*(r q)^2*|u| ∧
      |partialU D dr q| ≤ B*E*r q*|u| ∧
      |lE| ≤ B/|u| ∧ |dl| ≤ B*E/|u|) :
    |partialU D (partialU D (radiusDifference r rE)) (u,v)| ≤
      (|L|/2)*(B+3*B^2+B^3)*E*|u|/(1-a) := by
  let f := radiusDifference r rE
  let fUU := partialU D (partialU D f)
  let K := (|L|/2)*(B+3*B^2+B^3)*E
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hu : u < 0 := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hf : ContDiffOn ℝ 3 f D :=
    (he.2.2.2.1.of_le (by norm_num)).sub (hs.2.2.2.1.of_le (by norm_num))
  have hUU : ContDiffOn ℝ 1 fUU D :=
    contDiffOn_partialU (contDiffOn_partialU hf hs.2.1) hs.2.1
  have hC : ContinuousOn (fun t : ℝ => |u/t|^a) (Icc u v) :=
    ((continuousOn_const.div continuousOn_id
      (fun t ht => (ht.2.trans_lt hv).ne)).abs).rpow_const
      (fun t ht => Or.inl (abs_pos.mpr
        (div_ne_zero hu.ne (ht.2.trans_lt hv).ne)).ne')
  have hI : IntervalIntegrable (fun t : ℝ => K*|u/t|^a) volume u v :=
    (continuousOn_const.mul hC).intervalIntegrable_of_Icc huv
  have hder (t : ℝ) (ht : t ∈ Ioo u v) :
      |partialV D fUU (u,t)| ≤ K*|u/t|^a := by
    have htD := hseg t ⟨ht.1.le,ht.2.le⟩
    have htneg : t < 0 := ht.2.trans hv
    have hX : 1 ≤ |u/t| := by
      rw [abs_div,abs_of_neg hu,abs_of_neg htneg]
      apply (le_div_iff₀ (neg_pos.mpr htneg)).2
      linarith only [ht.1]
    have hSP : |u/t|^s ≤ |u/t|^a :=
      Real.rpow_le_rpow_of_exponent_le hX hsa
    obtain ⟨hr,hrU,hO,hOE,hOD,hruE,hdr,hdru,hlE,hdl⟩ := hbounds t ht
    have H := rr63Dc2_incomingSourceMajorant hU hU1 hr hrU hE hB
      (Real.rpow_nonneg (abs_nonneg _) s) hSP hO hOE hOD hruE hdr hdru hlE hdl
    have heq := rr63Dc2_incomingRadiusFiveTerms hs he htD
    dsimp only at heq
    change |partialV D (partialU D (partialU D f)) (u,t)| ≤ _
    rw [rr63Dc2_incomingRadiusCommuted hs he hpi htD,heq,abs_mul,
      abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by dsimp [K]; ring)
  have H := Rij276.outgoing_null_majorant huv
    (hUU.continuousOn.comp (by fun_prop) hseg) hseg
    (fun t ht => hUU.differentiableOn (by norm_num) (u,t)
      (hseg t ⟨ht.1.le,ht.2.le⟩)) hder hI
  have hz := rr63Dc2_incomingRadiusCenter hs he hdB hdE hdiag
    (hpi (u,u) (hseg u ⟨le_rfl,huv⟩)) (hseg u ⟨le_rfl,huv⟩)
  change fUU (u,u) = 0 at hz
  rw [hz,sub_zero,intervalIntegral.integral_const_mul] at H
  have hp := mul_le_mul_of_nonneg_left
    (rr63Dc2_subcriticalOutgoingIntegral huv hv ha) hK
  exact H.trans (hp.trans_eq (by dsimp [K]; ring))

end CriticalCollapse.Prio7
