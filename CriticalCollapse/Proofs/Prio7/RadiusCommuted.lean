module

public import CriticalCollapse.Proofs.RrChainB.DeltaSystemOnDomain

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull RiEps

/-- Graph node RR-63-DB, identity (1.5.1), and RR-63-DC2, D3r
(RR-63D-64C1, section 1.5): differentiate the radius wave equation.
The third radius difference is derived from the two actual solutions. -/
theorem rr63Dc2_outgoingRadiusCommuted {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    partialU D (partialV D (partialV D (radiusDifference r rE))) p =
      (L/2)*partialV D (fun q => OE q*rE q-O q*r q) p := by
  let f := radiusDifference r rE
  have hf : ContDiffOn ℝ 3 f D :=
    (he.2.2.2.1.of_le (by norm_num)).sub (hs.2.2.2.1.of_le (by norm_num))
  have hD := hs.2.1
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
  rw [partialU_partialV_comm (contDiffOn_partialV hf hD) hD hp hpi,
    partialV_congr hwave hp]
  exact GT03.partialV_const_mul _ (hD p hp)
    ((he.2.2.1.differentiableOn (by norm_num) p hp).mul
      (he.2.2.2.1.differentiableOn (by norm_num) p hp) |>.sub
    ((hs.2.2.1.differentiableOn (by norm_num) p hp).mul
      (hs.2.2.2.1.differentiableOn (by norm_num) p hp)))

/-- Graph node RR-63-DB, identity (1.5.1) (RR-63D-64C1,
section 1.5): the full source commuted gamma-form identity off the
regular centre. Only the background lapse is differentiated on the
right-hand side. No identity from RR-63-DB is assumed. -/
theorem rr63Db_radiusCommutedIdentityOffCenter {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hr : r p ≠ 0) (hv : partialV D r p ≠ 0) (hve : partialV D rE p ≠ 0) :
    let g := fun q => O q/partialV D r q
    let ge := fun q => OE q/partialV D rE q
    let dr := radiusDifference r rE
    let aa := relativeGamma g ge
    let bb := relativeRadiusV D r rE
    let cc := relativeRadius r rE
    let Pi := radiusDifferenceProduct D r rE g ge
    partialU D (partialV D (partialV D dr)) p-
        (L/2)*g p*r p*(1+aa p)*(1+cc p)*partialV D (partialV D dr) p =
      (L/2)*(partialV D (fun q => O q*r q) p*Pi p+
        O p*r p*((1+bb p)*(1+cc p)*partialV D aa p-
          (1+aa p)*(1+cc p)*bb p*partialV D (partialV D r) p/partialV D r p+
          (1+aa p)*(1+bb p)*partialV D cc p)) := by
  intro g ge dr aa bb cc Pi
  have hD := hs.2.1 p hp
  have dO := hs.2.2.1.differentiableOn (by norm_num) p hp
  have dOE := he.2.2.1.differentiableOn (by norm_num) p hp
  have drB := hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have drE := he.2.2.2.1.differentiableOn (by norm_num) p hp
  have drv := differentiableWithinAt_partialV
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hp
  have drve := differentiableWithinAt_partialV
    (he.2.2.2.1.of_le (by norm_num)) hs.2.1 hp
  have dg := Cont180.dwa_div dO drv hv
  have dge := Cont180.dwa_div dOE drve hve
  have hO : O p ≠ 0 := (hs.2.2.2.2.2.1 p hp).ne'
  have hg : g p ≠ 0 := div_ne_zero hO hv
  have da : partialV D aa p =
      (partialV D ge p*g p-ge p*partialV D g p)/(g p)^2 := by
    change partialV D (fun q => ge q/g q-1) p = _
    rw [partialV_sub hD (Cont180.dwa_div dge dg hg) (differentiableWithinAt_const _),
      Cont180.partialV_div' hD hg dge dg]
    have hc : partialV D (fun _ : ℝ × ℝ => (1 : ℝ)) p = 0 := by simp [partialV]
    rw [hc,sub_zero]
  have dc : partialV D cc p =
      (partialV D dr p*r p-dr p*partialV D r p)/(r p)^2 := by
    exact Cont180.partialV_div' hD hr (drE.sub drB) drB
  have hdv : EqOn (partialV D dr)
      (fun q => partialV D rE q-partialV D r q) D := by
    intro q hq
    exact partialV_sub (hs.2.1 q hq)
      (he.2.2.2.1.differentiableOn (by norm_num) q hq)
      (hs.2.2.2.1.differentiableOn (by norm_num) q hq)
  have hdvv : partialV D (partialV D dr) p =
      partialV D (partialV D rE) p-partialV D (partialV D r) p := by
    rw [partialV_congr hdv hp,partialV_sub hD drve drv]
  rw [rr63Dc2_outgoingRadiusCommuted hs he hp hpi,
    partialV_sub (f := fun q => OE q*rE q) (g := fun q => O q*r q)
      hD (dOE.mul drE) (dO.mul drB),partialV_mul hD dOE drE,
    partialV_mul hD dO drB,da,dc,hdvv,hdv hp]
  have dgamma : partialV D g p =
      (partialV D O p*partialV D r p-O p*partialV D (partialV D r) p)/
        (partialV D r p)^2 := Cont180.partialV_div' hD hv dO drv
  have dgammae : partialV D ge p =
      (partialV D OE p*partialV D rE p-OE p*partialV D (partialV D rE) p)/
        (partialV D rE p)^2 := Cont180.partialV_div' hD hve dOE drve
  rw [dgamma,dgammae]
  dsimp only [g,ge,aa,bb,cc,Pi,radiusDifferenceProduct,relativeGamma,
    relativeRadiusV,relativeRadius,dr,radiusDifference]
  rw [hdv hp]
  field_simp
  ring

/-- Graph node RR-63-DB, identity (1.5.1) (RR-63D-64C1,
section 1.5): the complete source commuted identity, including the
regular centre. The zero-radius case follows from the actual wave
source and full centre-data predicates, rather than division by r. -/
theorem rr63Db_radiusCommutedIdentity {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    {gB gE : ℝ → ℝ}
    (hdB : HasCenterData D gB O r phi)
    (hdE : HasCenterData D gE OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hv : partialV D r p ≠ 0) (hve : partialV D rE p ≠ 0) :
    let g := fun q => O q/partialV D r q
    let ge := fun q => OE q/partialV D rE q
    let dr := radiusDifference r rE
    let aa := relativeGamma g ge
    let bb := relativeRadiusV D r rE
    let cc := relativeRadius r rE
    let Pi := radiusDifferenceProduct D r rE g ge
    partialU D (partialV D (partialV D dr)) p-
        (L/2)*g p*r p*(1+aa p)*(1+cc p)*partialV D (partialV D dr) p =
      (L/2)*(partialV D (fun q => O q*r q) p*Pi p+
        O p*r p*((1+bb p)*(1+cc p)*partialV D aa p-
          (1+aa p)*(1+cc p)*bb p*partialV D (partialV D r) p/partialV D r p+
          (1+aa p)*(1+bb p)*partialV D cc p)) := by
  by_cases hr : r p = 0
  · intro g ge dr aa bb cc Pi
    have hpdiag : p.1 = p.2 := (hdB.1 p hp).2.mp hr
    have hrE : rE p = 0 := (hdE.1 p hp).2.mpr hpdiag
    have hb := hdB.2 p hp hpdiag
    have he' := hdE.2 p hp hpdiag
    have hvB : partialV D r p = 1/2 := hb.1
    have hvE : partialV D rE p = 1/2 := he'.1
    have hO : O p = 1 := hb.2.2.2.2.1
    have hOE : OE p = 1 := he'.2.2.2.2.1
    have hdr : partialV D dr p = 0 := by
      rw [show dr = (fun q => rE q-r q) from rfl,
        partialV_sub (hs.2.1 p hp)
          (he.2.2.2.1.differentiableOn (by norm_num) p hp)
          (hs.2.2.2.1.differentiableOn (by norm_num) p hp),hvB,hvE,sub_self]
    have hPi : Pi p = 0 := by
      dsimp only [Pi,aa,bb,cc,g,ge,radiusDifferenceProduct,relativeGamma,
        relativeRadiusV,relativeRadius,radiusDifference]
      rw [hdr,hr,hrE,hvB,hvE,hO,hOE]
      norm_num
    have hthird : partialU D (partialV D (partialV D dr)) p = 0 := by
      rw [rr63Dc2_outgoingRadiusCommuted hs he hp hpi,
        partialV_sub (f := fun q => OE q*rE q) (g := fun q => O q*r q)
          (hs.2.1 p hp)
          ((he.2.2.1.differentiableOn (by norm_num) p hp).mul
            (he.2.2.2.1.differentiableOn (by norm_num) p hp))
          ((hs.2.2.1.differentiableOn (by norm_num) p hp).mul
            (hs.2.2.2.1.differentiableOn (by norm_num) p hp)),
        partialV_mul (hs.2.1 p hp)
          (he.2.2.1.differentiableOn (by norm_num) p hp)
          (he.2.2.2.1.differentiableOn (by norm_num) p hp),
        partialV_mul (hs.2.1 p hp)
          (hs.2.2.1.differentiableOn (by norm_num) p hp)
          (hs.2.2.2.1.differentiableOn (by norm_num) p hp),
        hr,hrE,hO,hOE,hvB,hvE]
      ring
    rw [hthird,hPi,hr]
    ring
  · exact rr63Db_radiusCommutedIdentityOffCenter hs he hp hpi hr hv hve

/-- Graph node RR-63-DC2, D3r (RR-63D-C2, section 3.8):
bound the eight terms obtained by differentiating the gamma/radius
product difference. Only first gamma jets and second radius jets occur.
The similarity smallness input is U^2 S <= CS. -/
theorem rr63Dc2_radiusThirdSourceMajorant
    {r re U V X S Y E B CS g ge gv dG dGV dr drv drvv rv rvE rvv : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hUX : U = V*X) (hX : 1 ≤ X)
    (hr : 0 ≤ r) (hrU : r ≤ U) (hS : 0 ≤ S) (hY : 1 ≤ Y)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hCS : 0 ≤ CS)
    (hsmall : U^2*S ≤ CS)
    (hre : |re| ≤ 3*r) (hrv : |rv| ≤ 1) (hrvE : |rvE| ≤ 1)
    (hg : |g| ≤ B*S) (hge : |ge| ≤ B*S)
    (hgv : |gv| ≤ B*S/V) (hdG : |dG| ≤ B*E*Y)
    (hdGV : |dGV| ≤ B*E*Y/V)
    (hdr : |dr| ≤ B*E*r^2*U) (hdrv : |drv| ≤ B*E*r^2*Y)
    (hdrvv : |drvv| ≤ B*E*r*X*Y) (hrvv : |rvv| ≤ B*r*X*S) :
    |dGV*rvE*re+gv*drv*re+gv*rv*dr+ge*re*drvv+
      dG*re*rvv+g*dr*rvv+dG*rvE^2+g*drv*(rvE+rv)| ≤
      (4*B+12*B^2*CS+B^3*CS^2)*E*X*Y := by
  have hX0 : 0 ≤ X := (by norm_num : (0 : ℝ) ≤ 1).trans hX
  have hY0 : 0 ≤ Y := (by norm_num : (0 : ℝ) ≤ 1).trans hY
  have hrr : r^2*S ≤ CS :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrU 2) hS).trans hsmall
  have hrUS : r*U*S ≤ CS := by
    have H := mul_le_mul_of_nonneg_right hrU hU.le
    nlinarith only [mul_le_mul_of_nonneg_right H hS,hsmall]
  have hrV : r/V ≤ X := by
    apply (div_le_iff₀ hV).2
    rw [hUX] at hrU
    nlinarith only [hrU]
  have t1 : |dGV*rvE*re| ≤ 3*B*E*X*Y := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (B*E*Y/V)*1*(3*r) := by gcongr
      _ = 3*B*E*Y*(r/V) := by ring
      _ ≤ 3*B*E*Y*X := by gcongr
      _ = _ := by ring
  have t2 : |gv*drv*re| ≤ 3*B^2*CS*E*X*Y := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (B*S/V)*(B*E*r^2*Y)*(3*r) := by gcongr
      _ = 3*B^2*E*Y*(r^2*S)*(r/V) := by ring
      _ ≤ 3*B^2*E*Y*CS*X := by gcongr
      _ = _ := by ring
  have t3 : |gv*rv*dr| ≤ B^2*CS*E*X*Y := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (B*S/V)*1*(B*E*r^2*U) := by gcongr
      _ = B^2*E*(r^2*S)*(U/V) := by ring
      _ = B^2*E*(r^2*S)*X := by rw [hUX]; field_simp
      _ ≤ B^2*E*CS*X := by gcongr
      _ ≤ B^2*E*CS*X*Y := le_mul_of_one_le_right (by positivity) hY
      _ = _ := by ring
  have t4 : |ge*re*drvv| ≤ 3*B^2*CS*E*X*Y := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (B*S)*(3*r)*(B*E*r*X*Y) := by gcongr
      _ = 3*B^2*E*X*Y*(r^2*S) := by ring
      _ ≤ 3*B^2*E*X*Y*CS := by gcongr
      _ = _ := by ring
  have t5 : |dG*re*rvv| ≤ 3*B^2*CS*E*X*Y := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (B*E*Y)*(3*r)*(B*r*X*S) := by gcongr
      _ = 3*B^2*E*X*Y*(r^2*S) := by ring
      _ ≤ 3*B^2*E*X*Y*CS := by gcongr
      _ = _ := by ring
  have t6 : |g*dr*rvv| ≤ B^3*CS^2*E*X*Y := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (B*S)*(B*E*r^2*U)*(B*r*X*S) := by gcongr
      _ = B^3*E*X*(r^2*S)*(r*U*S) := by ring
      _ ≤ B^3*E*X*CS*CS := by gcongr
      _ ≤ B^3*E*X*CS*CS*Y := le_mul_of_one_le_right (by positivity) hY
      _ = _ := by ring
  have t7 : |dG*rvE^2| ≤ B*E*X*Y := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ (B*E*Y)*1^2 := by gcongr
      _ ≤ B*E*Y*X := by nlinarith only [mul_nonneg (mul_nonneg hB hE) hY0,hX]
      _ = _ := by ring
  have hvsum : |rvE+rv| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hrv,hrvE])
  have t8 : |g*drv*(rvE+rv)| ≤ 2*B^2*CS*E*X*Y := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (B*S)*(B*E*r^2*Y)*2 := by gcongr
      _ = 2*B^2*E*Y*(r^2*S) := by ring
      _ ≤ 2*B^2*E*Y*CS := by gcongr
      _ ≤ 2*B^2*E*Y*CS*X := le_mul_of_one_le_right (by positivity) hX
      _ = _ := by ring
  have H1 := abs_add_le (dGV*rvE*re+gv*drv*re+gv*rv*dr+ge*re*drvv+dG*re*rvv+g*dr*rvv+dG*rvE^2) (g*drv*(rvE+rv))
  have H2 := abs_add_le (dGV*rvE*re+gv*drv*re+gv*rv*dr+ge*re*drvv+dG*re*rvv+g*dr*rvv) (dG*rvE^2)
  have H3 := abs_add_le (dGV*rvE*re+gv*drv*re+gv*rv*dr+ge*re*drvv+dG*re*rvv) (g*dr*rvv)
  have H4 := abs_add_le (dGV*rvE*re+gv*drv*re+gv*rv*dr+ge*re*drvv) (dG*re*rvv)
  have H5 := abs_add_le (dGV*rvE*re+gv*drv*re+gv*rv*dr) (ge*re*drvv)
  have H6 := abs_add_le (dGV*rvE*re+gv*drv*re) (gv*rv*dr)
  have H7 := abs_add_le (dGV*rvE*re) (gv*drv*re)
  nlinarith only [H1,H2,H3,H4,H5,H6,H7,t1,t2,t3,t4,t5,t6,t7,t8]

/-- Graph node RR-63-DC2, D3r (RR-63D-C2, section 3.8):
the third radius-jet bound for actual frozen solutions. The source
weight and gamma/radius majorants are explicit analytic suppliers;
the third-jet equation and all eight differentiated terms are proved.
This uses no anomalous tilde-lapse estimate. -/
theorem rr63Dc2_radiusThirdBound {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L s theta E B CS : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hv : p.2 ≠ 0) (hX : 1 ≤ |p.1/p.2|) (hsa : 0 ≤ s+theta)
    (hR : 0 ≤ r p) (hrU : r p ≤ |p.1|)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hCS : 0 ≤ CS)
    (hsmall : |p.1|^2*|p.1/p.2|^s ≤ CS)
    (hP : partialV D r p ≠ 0) (hPE : partialV D rE p ≠ 0)
    (hre : |rE p| ≤ 3*r p)
    (hrv : |partialV D r p| ≤ 1) (hrvE : |partialV D rE p| ≤ 1) :
    let g := fun q => O q/partialV D r q
    let ge := fun q => OE q/partialV D rE q
    let dr := radiusDifference r rE
    |g p| ≤ B*|p.1/p.2|^s →
    |ge p| ≤ B*|p.1/p.2|^s →
    |partialV D g p| ≤ B*|p.1/p.2|^s/|p.2| →
    |ge p-g p| ≤ B*E*|p.1/p.2|^(s+theta) →
    |partialV D ge p-partialV D g p| ≤ B*E*|p.1/p.2|^(s+theta)/|p.2| →
    |dr p| ≤ B*E*(r p)^2*|p.1| →
    |partialV D dr p| ≤ B*E*(r p)^2*|p.1/p.2|^(s+theta) →
    |partialV D (partialV D dr) p| ≤ B*E*r p*|p.1/p.2| *|p.1/p.2|^(s+theta) →
    |partialV D (partialV D r) p| ≤ B*r p*|p.1/p.2| *|p.1/p.2|^s →
    |partialU D (partialV D (partialV D dr)) p| ≤
      (|L|/2)*(4*B+12*B^2*CS+B^3*CS^2)*E*|p.1/p.2|^(s+1+theta) := by
  intro g ge dr hg hge hgv hdg hdgv hdr hdrv hdrvv hrvv
  have hD := hs.2.1 p hp
  have dO := hs.2.2.1.differentiableOn (by norm_num) p hp
  have dOE := he.2.2.1.differentiableOn (by norm_num) p hp
  have drB := hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have drE := he.2.2.2.1.differentiableOn (by norm_num) p hp
  have drv := differentiableWithinAt_partialV (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hp
  have drve := differentiableWithinAt_partialV (he.2.2.2.1.of_le (by norm_num)) hs.2.1 hp
  have hdv : EqOn (partialV D dr) (fun q => partialV D rE q-partialV D r q) D := by
    intro q hq
    exact partialV_sub (hs.2.1 q hq)
      (he.2.2.2.1.differentiableOn (by norm_num) q hq)
      (hs.2.2.2.1.differentiableOn (by norm_num) q hq)
  have hdvv : partialV D (partialV D dr) p =
      partialV D (partialV D rE) p-partialV D (partialV D r) p := by
    rw [partialV_congr hdv hp,partialV_sub hD drve drv]
  have hsource : partialV D (fun q => OE q*rE q-O q*r q) p =
      (partialV D ge p-partialV D g p)*partialV D rE p*rE p+
      partialV D g p*partialV D dr p*rE p+
      partialV D g p*partialV D r p*dr p+
      ge p*rE p*partialV D (partialV D dr) p+
      (ge p-g p)*rE p*partialV D (partialV D r) p+
      g p*dr p*partialV D (partialV D r) p+
      (ge p-g p)*(partialV D rE p)^2+
      g p*partialV D dr p*(partialV D rE p+partialV D r p) := by
    rw [partialV_sub (f := fun q => OE q*rE q) (g := fun q => O q*r q)
        hD (dOE.mul drE) (dO.mul drB),partialV_mul hD dOE drE,partialV_mul hD dO drB,
      hdv hp,hdvv,Cont180.partialV_div' hD hP dO drv,
      Cont180.partialV_div' hD hPE dOE drve]
    dsimp only [g,ge,dr,radiusDifference]
    field_simp
    ring
  have hU : 0 < |p.1| := by
    have hneq : p.1 ≠ 0 := by
      intro hz
      simp only [hz,zero_div,abs_zero] at hX
      linarith only [hX]
    exact abs_pos.mpr hneq
  have hUX : |p.1| = |p.2| *|p.1/p.2| := by rw [abs_div]; field_simp
  have H := rr63Dc2_radiusThirdSourceMajorant hU (abs_pos.mpr hv) hUX hX
    hR hrU (Real.rpow_nonneg (abs_nonneg _) s)
    (Real.one_le_rpow hX hsa) hE hB hCS hsmall hre hrv hrvE
    hg hge hgv hdg hdgv hdr hdrv hdrvv hrvv
  rw [rr63Dc2_outgoingRadiusCommuted hs he hp hpi,hsource,abs_mul,
    abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hxpos : 0 < |p.1/p.2| := lt_of_lt_of_le (by norm_num) hX
  have hpow : |p.1/p.2| *|p.1/p.2|^(s+theta) = |p.1/p.2|^(s+1+theta) := by
    nth_rw 1 [← Real.rpow_one |p.1/p.2|]
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  calc
    _ ≤ (|L|/2)*((4*B+12*B^2*CS+B^3*CS^2)*E*|p.1/p.2| *|p.1/p.2|^(s+theta)) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by rw [mul_assoc _ |p.1/p.2| _,hpow]; ring

end CriticalCollapse.Prio7
