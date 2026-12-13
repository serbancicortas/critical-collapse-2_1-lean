module

public import CriticalCollapse.Proofs.Prio7.IncomingRadius

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull RiEps MeasureTheory

/-- Graph node RR-63-DC2 (RR-63D-C2, section 5.1): the incoming
log-lapse difference obeys the exact scalar difference transport equation.
This is derived from the two lapse wave equations and contains no anomaly
input or assumed log-lapse difference identity. -/
theorem rr63Dc2_incomingLapseTransport {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L eps : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    let f := scalarDifference phi phiE eps
    let dl := fun q => partialU D (fun z => Real.log (OE z)) q-
      partialU D (fun z => Real.log (O z)) q
    partialV D dl p =
      -partialU D f p*partialV D phiE p-
      (1-eps)*partialU D phi p*partialV D f p+
      eps*(2-eps)*partialU D phi p*partialV D phi p+(L/2)*(OE p-O p) := by
  intro f dl
  have hO : ContDiffOn ℝ 3 (fun q => Real.log (O q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hOE : ContDiffOn ℝ 3 (fun q => Real.log (OE q)) D :=
    he.2.2.1.log (fun q hq => (he.2.2.2.2.2.1 q hq).ne')
  have hdu : partialU D f p = partialU D phiE p-(1-eps)*partialU D phi p := by
    exact (partialU_sub (hs.2.1 p hp)
      (he.2.2.2.2.1.differentiableOn (by norm_num) p hp)
      ((hs.2.2.2.2.1.differentiableOn (by norm_num) p hp).const_mul _)).trans
      (by rw [GT03.partialU_const_mul _ (hs.2.1 p hp)
        (hs.2.2.2.2.1.differentiableOn (by norm_num) p hp)])
  have hdv : partialV D f p = partialV D phiE p-(1-eps)*partialV D phi p := by
    exact (partialV_sub (hs.2.1 p hp)
      (he.2.2.2.2.1.differentiableOn (by norm_num) p hp)
      ((hs.2.2.2.2.1.differentiableOn (by norm_num) p hp).const_mul _)).trans
      (by rw [GT03.partialV_const_mul _ (hs.2.1 p hp)
        (hs.2.2.2.2.1.differentiableOn (by norm_num) p hp)])
  change partialV D (fun q => partialU D (fun z => Real.log (OE z)) q-
    partialU D (fun z => Real.log (O z)) q) p = _
  rw [partialV_sub (hs.2.1 p hp)
    (differentiableWithinAt_partialU (hOE.of_le (by norm_num)) hs.2.1 hp)
    (differentiableWithinAt_partialU (hO.of_le (by norm_num)) hs.2.1 hp),
    ← partialU_partialV_comm (hOE.of_le (by norm_num)) hs.2.1 hp hpi,
    ← partialU_partialV_comm (hO.of_le (by norm_num)) hs.2.1 hp hpi,hdu,hdv]
  have hw := (hs.2.2.2.2.2.2 p hp).2.2.1
  have hwe := (he.2.2.2.2.2.2 p hp).2.2.1
  linear_combination (1/2)*hwe-(1/2)*hw

/-- Graph node RR-63-DC2 (RR-63D-C2, section 5.1): actual incoming
log-lapse difference vanishes at the regular centre. -/
theorem rr63Dc2_incomingLapseCenter {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L u : ℝ}
    {gB gE : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hdB : HasCenterData D gB O r phi)
    (hdE : HasCenterData D gE OE rE phiE) (hp : (u,u) ∈ D) :
    partialU D (fun q => Real.log (OE q)) (u,u)-
      partialU D (fun q => Real.log (O q)) (u,u) = 0 := by
  rw [GT03.partialU_log (hs.2.1 (u,u) hp)
    (he.2.2.1.differentiableOn (by norm_num) (u,u) hp)
    (he.2.2.2.2.2.1 (u,u) hp).ne',
    GT03.partialU_log (hs.2.1 (u,u) hp)
    (hs.2.2.1.differentiableOn (by norm_num) (u,u) hp)
    (hs.2.2.2.2.2.1 (u,u) hp).ne',
    (hdE.2 (u,u) hp rfl).2.2.2.2.2.1,
    (hdB.2 (u,u) hp rfl).2.2.2.2.2.1]
  simp

/-- Graph node RR-63-DC2 (RR-63D-C2, section 5.1): all four
incoming lapse forcing terms have integrable majorants. The source
exponents d=delta_1-4 theta and a=c^2+theta are left explicit. -/
theorem rr63Dc2_incomingLapseSourceMajorant
    {U W X d a B E eps L fu fv fEu du dv OD T : ℝ}
    (hU : 0 < U) (_hW : 0 ≤ W) (hX : 0 ≤ X)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (heE : eps ≤ E)
    (hfu : |fu| ≤ B/U) (hfv : |fv| ≤ B*U^(-1/2 : ℝ)*W)
    (hfEu : |fEu| ≤ B*U^(-1/2 : ℝ)*W)
    (hdu : |du| ≤ B*E*U^d)
    (hdv : |dv| ≤ B*E*(U*X^a+U^d))
    (hOD : |OD| ≤ B*E*X^a)
    (heq : T = -du*fEu-(1-eps)*fu*dv+eps*(2-eps)*fu*fv+(L/2)*OD) :
    |T| ≤ B^2*E*(U^(d-1/2)+2*U^(-3/2 : ℝ))*W+
      (B^2+|L|/2*B)*E*X^a+B^2*E*U^(d-1) := by
  have hsc : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hsc2 : |eps*(2-eps)| ≤ 2*E := by
    rw [abs_of_nonneg (mul_nonneg he0 (by linarith only [he1]))]
    nlinarith only [he0,he1,heE]
  have hpow1 : U^d*U^(-1/2 : ℝ) = U^(d-1/2) := by
    rw [← Real.rpow_add hU]; congr 1; ring
  have hpow2 : U^(-1/2 : ℝ)/U = U^(-3/2 : ℝ) := by
    rw [← Real.rpow_sub_one hU.ne']
    congr 1
    ring
  have t1 : |du*fEu| ≤ B^2*E*U^(d-1/2)*W := by
    rw [abs_mul]
    calc
      _ ≤ (B*E*U^d)*(B*U^(-1/2 : ℝ)*W) := by gcongr
      _ = B^2*E*(U^d*U^(-1/2 : ℝ))*W := by ring
      _ = _ := by rw [hpow1]
  have t2 : |(1-eps)*fu*dv| ≤ B^2*E*X^a+B^2*E*U^(d-1) := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*(B/U)*(B*E*(U*X^a+U^d)) := by gcongr
      _ = B^2*E*X^a+B^2*E*(U^d/U) := by field_simp
      _ = _ := by rw [Real.rpow_sub_one hU.ne']
  have t3 : |eps*(2-eps)*fu*fv| ≤ 2*B^2*E*U^(-3/2 : ℝ)*W := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (2*E)*(B/U)*(B*U^(-1/2 : ℝ)*W) := by gcongr
      _ = 2*B^2*E*(U^(-1/2 : ℝ)/U)*W := by ring
      _ = _ := by rw [hpow2]
  have t4 : |(L/2)*OD| ≤ (|L|/2*B)*E*X^a := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left hOD (by positivity)).trans_eq (by ring)
  have H0 := abs_add_le (-du*fEu-(1-eps)*fu*dv+eps*(2-eps)*fu*fv) ((L/2)*OD)
  have H1 := abs_add_le (-du*fEu-(1-eps)*fu*dv) (eps*(2-eps)*fu*fv)
  have H2 := abs_sub (-du*fEu) ((1-eps)*fu*dv)
  rw [← heq] at H0
  rw [neg_mul,abs_neg] at H2
  rw [neg_mul] at H0 H1
  nlinarith only [H0,H1,H2,t1,t2,t3,t4]

/-- Graph node RR-63-DC2 (RR-63D-C2, section 5.1): integrate the
incoming lapse forcing with exact subcritical constant. The coefficient
is independent of both outgoing endpoints. The majorant is integrable
on the closed negative interval; no derivative estimate at v=0 is used. -/
theorem rr63Dc2_incomingLapseKernelBound
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u v d a K N : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hU1 : |u| ≤ 1)
    (hd : -1 ≤ d) (ha : a < 1) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hcont : ContinuousOn (fun t => f (u,t)) (Icc u v))
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hdiff : ∀ t ∈ Ioo u v, DifferentiableWithinAt ℝ f D (u,t))
    (hz : f (u,u) = 0)
    (hbound : ∀ t ∈ Ioo u v,
      |partialV D f (u,t)| ≤
        K*(|u|^(d-1/2)+2*|u|^(-3/2 : ℝ))*|t|^(-1/2 : ℝ)+
        N*|u/t|^a+K*|u|^(d-1)) :
    |f (u,v)| ≤ (7*K+N/(1-a))/|u| := by
  have hu : u < 0 := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hcW : ContinuousOn (fun t : ℝ => |t|^(-1/2 : ℝ)) (Icc u v) :=
    continuous_abs.continuousOn.rpow_const
      (fun t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')
  have hcX : ContinuousOn (fun t : ℝ => |u/t|^a) (Icc u v) :=
    ((continuousOn_const.div continuousOn_id
      (fun t ht => (ht.2.trans_lt hv).ne)).abs).rpow_const
      (fun t ht => Or.inl (abs_pos.mpr
        (div_ne_zero hu.ne (ht.2.trans_lt hv).ne)).ne')
  have hIW := hcW.intervalIntegrable_of_Icc (μ := volume) huv
  have hIX := hcX.intervalIntegrable_of_Icc (μ := volume) huv
  have hI := ((hIW.const_mul (K*(|u|^(d-1/2)+2*|u|^(-3/2 : ℝ)))).add
    (hIX.const_mul N)).add (intervalIntegrable_const (c := K*|u|^(d-1)))
  have H := Rij276.outgoing_null_majorant huv hcont hseg hdiff hbound hI
  rw [hz,sub_zero,intervalIntegral.integral_add
      ((hIW.const_mul _).add (hIX.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_add (hIW.const_mul _) (hIX.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at H
  simp only [smul_eq_mul] at H
  have hW := Ri211.riaEs_positive_power_integral (d := 1/2) huv hv (by norm_num)
  norm_num only [show (1/2 : ℝ)-1 = -1/2 by norm_num] at hW
  have hX := rr63Dc2_subcriticalOutgoingIntegral huv hv ha
  have hlen : v-u ≤ |u| := by rw [abs_of_neg hu]; linarith only [hv]
  have hW' := mul_le_mul_of_nonneg_left hW
    (show 0 ≤ K*(|u|^(d-1/2)+2*|u|^(-3/2 : ℝ)) by positivity)
  have hX' := mul_le_mul_of_nonneg_left hX hN
  have hlen' := mul_le_mul_of_nonneg_right hlen
    (show 0 ≤ K*|u|^(d-1) by positivity)
  have he1 : (|u|^(d-1/2)+2*|u|^(-3/2 : ℝ))*(|u|^(1/2 : ℝ)/(1/2)) =
      2*|u|^d+4/|u| := by
    have hp1 : |u|^(d-1/2)*|u|^(1/2 : ℝ) = |u|^d := by
      rw [← Real.rpow_add hU,show d-1/2+1/2 = d by ring]
    have hp2 : |u|^(-3/2 : ℝ)*|u|^(1/2 : ℝ) = 1/|u| := by
      rw [← Real.rpow_add hU,show (-3/2 : ℝ)+1/2 = -1 by norm_num,
        Real.rpow_neg_one,one_div]
    calc
      _ = 2*(|u|^(d-1/2)*|u|^(1/2 : ℝ))+
          4*(|u|^(-3/2 : ℝ)*|u|^(1/2 : ℝ)) := by ring
      _ = _ := by rw [hp1,hp2]; ring
  have he2 : (v-u)*(K*|u|^(d-1)) ≤ K*|u|^d := by
    calc
      _ ≤ |u| *(K*|u|^(d-1)) := hlen'
      _ = K*|u|^d := by
        rw [Real.rpow_sub_one hU.ne']
        field_simp
  have hdU : |u|^d ≤ 1/|u| := by
    simpa only [Real.rpow_neg_one,one_div] using
      Real.rpow_le_rpow_of_exponent_ge hU hU1 hd
  have hUU : |u| ≤ 1/|u| := by
    apply (le_div_iff₀ hU).2
    nlinarith only [hU1,hU]
  have he3 : N*(|u|/(1-a)) ≤ (N/(1-a))/|u| := by
    have hm := mul_le_mul_of_nonneg_left hUU
      (show 0 ≤ N/(1-a) by positivity)
    convert hm using 1 <;> ring
  have he4 := mul_le_mul_of_nonneg_left hdU (show 0 ≤ 3*K by positivity)
  have hh : |f (u,v)| ≤ 3*K*|u|^d+4*K/|u|+N*(|u|/(1-a)) := by
    have hW'' : K*(|u|^(d-1/2)+2*|u|^(-3/2 : ℝ))*
        (|u|^(1/2 : ℝ)/(1/2)) = K*(2*|u|^d+4/|u|) := by
      rw [mul_assoc,he1]
    rw [hW''] at hW'
    norm_num at H hW'
    exact H.trans ((add_le_add (add_le_add hW' hX') he2).trans_eq (by ring))
  exact hh.trans (by
    calc
      _ ≤ 3*K*(1/|u|)+4*K/|u|+(N/(1-a))/|u| := by linarith only [he3,he4]
      _ = _ := by ring)

/-- Graph node RR-63-DC2 (RR-63D-C2, section 5.1): the actual
incoming log-lapse difference is controlled by the non-improved scalar
first jets and the absolute lapse difference. Its transport equation,
zero centre value and integration are all proved internally. No incoming
log-lapse difference bound is an input. E is epsilon/theta in the source
application; d=delta_1-4 theta, a=c^2+theta. -/
theorem rr63Dc2_incomingLapseBoundOnSegment {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L eps u v d a E B : ℝ}
    {gB gE : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hdB : HasCenterData D gB O r phi)
    (hdE : HasCenterData D gE OE rE phiE)
    (huv : u ≤ v) (hv : v < 0) (hU1 : |u| ≤ 1)
    (hd : -1 ≤ d) (ha : a < 1) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (heE : eps ≤ E)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hpi : ∀ t ∈ Ioo u v, (u,t) ∈ closure (interior D))
    (hbounds : ∀ t ∈ Ioo u v,
      let q : ℝ × ℝ := (u,t)
      let f := scalarDifference phi phiE eps
      |partialU D phi q| ≤ B/|u| ∧
      |partialV D phi q| ≤ B*|u|^(-1/2 : ℝ)*|t|^(-1/2 : ℝ) ∧
      |partialV D phiE q| ≤ B*|u|^(-1/2 : ℝ)*|t|^(-1/2 : ℝ) ∧
      |partialU D f q| ≤ B*E*|u|^d ∧
      |partialV D f q| ≤ B*E*(|u| *|u/t|^a+|u|^d) ∧
      |OE q-O q| ≤ B*E*|u/t|^a) :
    |partialU D (fun q => Real.log (OE q)) (u,v)-
      partialU D (fun q => Real.log (O q)) (u,v)| ≤
      (7*B^2+(B^2+|L|/2*B)/(1-a))*E/|u| := by
  let dl := fun q => partialU D (fun z => Real.log (OE z)) q-
    partialU D (fun z => Real.log (O z)) q
  have hO : ContDiffOn ℝ 3 (fun q => Real.log (O q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hOE : ContDiffOn ℝ 3 (fun q => Real.log (OE q)) D :=
    he.2.2.1.log (fun q hq => (he.2.2.2.2.2.1 q hq).ne')
  have hdl : ContDiffOn ℝ 2 dl D :=
    (contDiffOn_partialU (n := 2) hOE hs.2.1).sub
      (contDiffOn_partialU (n := 2) hO hs.2.1)
  have hu : u < 0 := huv.trans_lt hv
  have H := rr63Dc2_incomingLapseKernelBound huv hv hU1 hd ha
    (show 0 ≤ B^2*E by positivity)
    (show 0 ≤ (B^2+|L|/2*B)*E by positivity)
    (hdl.continuousOn.comp (by fun_prop) hseg) hseg
    (fun t ht => hdl.differentiableOn (by norm_num) (u,t)
      (hseg t ⟨ht.1.le,ht.2.le⟩))
    (rr63Dc2_incomingLapseCenter hs he hdB hdE (hseg u ⟨le_rfl,huv⟩))
    (by
      intro t ht
      obtain ⟨bu,bv,bev,bdu,bdv,bO⟩ := hbounds t ht
      exact rr63Dc2_incomingLapseSourceMajorant (abs_pos.mpr hu.ne)
        (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _) hB hE he0 he1 heE
        bu bv bev bdu bdv bO
        (rr63Dc2_incomingLapseTransport hs he (eps := eps)
          (hseg t ⟨ht.1.le,ht.2.le⟩) (hpi t ht)))
  exact H.trans_eq (by ring)

/-- Graph node RR-63-DC2 (RR-63D-C2, section 5.1): gamma and radius
first differences give the actual absolute lapse difference. This avoids
an assumed logarithmic lapse comparison or anomalous lapse derivative.
The source small weight r^2 X^s is kept explicitly. -/
theorem rr63Dc2_lapseDifferenceGammaBound {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L B E S Y CS : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hv : partialV D r p ≠ 0) (hve : partialV D rE p ≠ 0)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hS : 0 ≤ S) (hY : 0 ≤ Y)
    (hCS : 0 ≤ CS) (hsmall : (r p)^2*S ≤ CS)
    (hrv : |partialV D rE p| ≤ 1) :
    let g := fun q => O q/partialV D r q
    let ge := fun q => OE q/partialV D rE q
    |g p| ≤ B*S → |ge p-g p| ≤ B*E*Y →
    |partialV D (radiusDifference r rE) p| ≤ B*E*(r p)^2*Y →
    |OE p-O p| ≤ (B+B^2*CS)*E*Y := by
  intro g ge hg hdg hdrv
  have hdv : partialV D (radiusDifference r rE) p =
      partialV D rE p-partialV D r p :=
    partialV_sub (hs.2.1 p hp)
      (he.2.2.2.1.differentiableOn (by norm_num) p hp)
      (hs.2.2.2.1.differentiableOn (by norm_num) p hp)
  have hid : OE p-O p = (ge p-g p)*partialV D rE p+
      g p*partialV D (radiusDifference r rE) p := by
    rw [hdv]
    dsimp [g,ge]
    field_simp
    ring
  rw [hid]
  have h1 : |(ge p-g p)*partialV D rE p| ≤ B*E*Y := by
    rw [abs_mul]
    exact (mul_le_mul hdg hrv (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have h2 : |g p*partialV D (radiusDifference r rE) p| ≤ B^2*CS*E*Y := by
    rw [abs_mul]
    calc
      _ ≤ (B*S)*(B*E*(r p)^2*Y) := by gcongr
      _ = B^2*E*Y*((r p)^2*S) := by ring
      _ ≤ B^2*E*Y*CS := by gcongr
      _ = _ := by ring
  exact (abs_add_le _ _).trans (by nlinarith only [h1,h2])

end CriticalCollapse.Prio7
