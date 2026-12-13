module

public import CriticalCollapse.Proofs.RiEps.DifferenceFields
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.Cont180.DnAlgebra2

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM §2.4): the flagged coefficient
is the sum of the gamma log jet and the radius logarithmic jet. -/
theorem rrF1D_coefficient {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {Λ : ℝ} (hs : IsDoubleNullSolution 3 Λ D O r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : partialV D r p ≠ 0) :
    partialV D (fun q => Real.log (O q)) p =
      partialV D (fun q => Real.log (O q / partialV D r q)) p +
        partialV D (partialV D r) p / partialV D r p := by
  have hdO := hs.2.2.1.differentiableOn (by norm_num) p hp
  have hdr := differentiableWithinAt_partialV (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hp
  have hdg := Cont180.dwa_div hdO hdr hr
  have hO : O p ≠ 0 := (hs.2.2.2.2.2.1 p hp).ne'
  rw [GT03.partialV_log (hs.2.1 p hp) hdO hO,
    GT03.partialV_log (hs.2.1 p hp) hdg (div_ne_zero hO hr)]
  rw [Cont180.partialV_div' (hs.2.1 p hp) hr hdO hdr]
  field_simp
  ring

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM §2.4): differentiating a=gamma_e/gamma-1
gives exactly the source delta-log coefficient, with no lapse derivative. -/
theorem rrF1D_relativeGamma {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {eps : ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hg : DifferentiableWithinAt ℝ g D p) (he : DifferentiableWithinAt ℝ ge D p)
    (hgn : g p ≠ 0) (hen : ge p ≠ 0) :
    partialV D (relativeGamma g ge) p =
      (1 + relativeGamma g ge p) *
        (partialV D (logarithmicGammaDifference g ge eps) p -
          eps*(2-eps)*partialV D (fun q => Real.log (g q)) p) := by
  have hlg := hg.log hgn
  have hle := he.log hen
  have hc : DifferentiableWithinAt ℝ (fun _ : ℝ × ℝ => eps*(2-eps)*Real.log 2) D p :=
    differentiableWithinAt_const _
  unfold relativeGamma logarithmicGammaDifference
  rw [partialV_sub hD (Cont180.dwa_div he hg hgn) (differentiableWithinAt_const _),
    partialV_sub (f := fun q => Real.log (ge q))
      (g := fun q => eps*(2-eps)*Real.log 2+(1-eps)^2*Real.log (g q))
      hD hle (hc.add (hlg.const_mul _)),
    partialV_add (f := fun _ => eps*(2-eps)*Real.log 2)
      (g := fun q => (1-eps)^2*Real.log (g q)) hD hc (hlg.const_mul _),
    GT03.partialV_const_mul _ hD hlg,
    Cont180.partialV_div' hD hgn he hg,
    GT03.partialV_log hD he hen, GT03.partialV_log hD hg hgn]
  have hconst (k : ℝ) : partialV D (fun _ : ℝ × ℝ => k) p = 0 := by simp [partialV]
  simp only [hconst, sub_zero, zero_add]
  field_simp
  ring

/-- Graph node RR-F1-D (P63-65-RERUNS §3.3, D-r): the exact radius
difference equation is expressed using only gamma and radius. -/
theorem rrF1D_radius {D : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    {Λ : ℝ} (hs : IsDoubleNullSolution 3 Λ D O r phi)
    (he : IsDoubleNullSolution 3 Λ D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : r p ≠ 0)
    (hP : partialV D r p ≠ 0) (hPE : partialV D rE p ≠ 0) :
    let g := fun q => O q / partialV D r q
    let ge := fun q => OE q / partialV D rE q
    partialU D (partialV D (radiusDifference r rE)) p =
      (Λ/2)*g p*r p*partialV D r p*radiusDifferenceProduct D r rE g ge p := by
  dsimp only
  have hD := hs.2.1
  have hdr := hs.2.2.2.1.differentiableOn (by norm_num)
  have hdre := he.2.2.2.1.differentiableOn (by norm_num)
  have heq : EqOn (partialV D (radiusDifference r rE))
      (fun q => partialV D rE q - partialV D r q) D := by
    intro q hq
    exact partialV_sub (hD q hq) (hdre q hq) (hdr q hq)
  rw [partialU_congr heq hp,
    partialU_sub (hD p hp)
      (differentiableWithinAt_partialV (he.2.2.2.1.of_le (by norm_num)) hD hp)
      (differentiableWithinAt_partialV (hs.2.2.2.1.of_le (by norm_num)) hD hp)]
  have hdv := heq hp
  have hsR := (hs.2.2.2.2.2.2 p hp).2.1
  have heR := (he.2.2.2.2.2.2 p hp).2.1
  unfold radiusDifferenceProduct relativeGamma relativeRadiusV relativeRadius radiusDifference
  change partialV D (fun q => rE q-r q) p = _ at hdv
  rw [hdv]
  have hO : O p ≠ 0 := (hs.2.2.2.2.2.1 p hp).ne'
  calc
    _ = (Λ/2)*(OE p*rE p-O p*r p) := by linarith only [hsR,heR]
    _ = _ := by field_simp; ring


/-- Graph node RR-F1-D (P63-65-RERUNS §3.3, D-ell): subtracting the
two Ray-v identities leaves exactly the scalar difference terms. -/
theorem rrF1D_logGamma {D : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    {Λ eps : ℝ} (hs : IsDoubleNullSolution 3 Λ D O r phi)
    (he : IsDoubleNullSolution 3 Λ D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hP : partialV D r p ≠ 0) (hPE : partialV D rE p ≠ 0) :
    let g := fun q => O q / partialV D r q
    let ge := fun q => OE q / partialV D rE q
    partialV D (logarithmicGammaDifference g ge eps) p =
      (rE p/partialV D rE p-r p/partialV D r p)*(partialV D phiE p)^2 +
      (r p/partialV D r p)*partialV D (scalarDifference phi phiE eps) p*
        (partialV D phiE p+partialV D (fun q => (1-eps)*phi q) p) := by
  dsimp only
  have hD := hs.2.1 p hp
  have dg := Cont180.dwa_div (hs.2.2.1.differentiableOn (by norm_num) p hp)
    (differentiableWithinAt_partialV (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hp) hP
  have de := Cont180.dwa_div (he.2.2.1.differentiableOn (by norm_num) p hp)
    (differentiableWithinAt_partialV (he.2.2.2.1.of_le (by norm_num)) hs.2.1 hp) hPE
  have dphi := hs.2.2.2.2.1.differentiableOn (by norm_num) p hp
  have dphie := he.2.2.2.2.1.differentiableOn (by norm_num) p hp
  have hlg := dg.log (div_ne_zero (hs.2.2.2.2.2.1 p hp).ne' hP)
  have hle := de.log (div_ne_zero (he.2.2.2.2.2.1 p hp).ne' hPE)
  unfold logarithmicGammaDifference scalarDifference
  rw [partialV_sub (f := fun q => Real.log (OE q/partialV D rE q))
      (g := fun q => eps*(2-eps)*Real.log 2+(1-eps)^2*Real.log (O q/partialV D r q))
      hD hle ((differentiableWithinAt_const _).add (hlg.const_mul _)),
    partialV_add (f := fun _ => eps*(2-eps)*Real.log 2)
      (g := fun q => (1-eps)^2*Real.log (O q/partialV D r q))
      hD (differentiableWithinAt_const _) (hlg.const_mul _),
    GT03.partialV_const_mul _ hD hlg,
    partialV_sub hD dphie (dphi.const_mul _), GT03.partialV_const_mul _ hD dphi]
  have hzero : partialV D (fun _ : ℝ × ℝ => eps*(2-eps)*Real.log 2) p = 0 := by
    simp [partialV]
  have hgs := Ident.pDvLogGamma_fst hs hp hP
  have hges := Ident.pDvLogGamma_fst he hp hPE
  change partialV D (fun q => Real.log (O q/partialV D r q)) p = _ at hgs
  change partialV D (fun q => Real.log (OE q/partialV D rE q)) p = _ at hges
  rw [hzero, zero_add, hgs, hges]
  ring

/-- Graph nodes RR-F1-D and RR-63-DB (P63-65-RERUNS §3.3): the mixed
within-domain jet respects the source scalar scaling and subtraction. -/
theorem scalarDifference_mixed {D : Set (ℝ × ℝ)} {phi phiE : ℝ × ℝ → ℝ}
    {eps : ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 2 phi D) (he : ContDiffOn ℝ 2 phiE D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (scalarDifference phi phiE eps)) p =
      partialU D (partialV D phiE) p -
        (1-eps)*partialU D (partialV D phi) p := by
  have heq : EqOn (partialV D (scalarDifference phi phiE eps))
      (fun q => partialV D phiE q-(1-eps)*partialV D phi q) D := by
    intro q hq
    unfold scalarDifference
    rw [partialV_sub (hD q hq) (he.differentiableOn (by norm_num) q hq)
      ((hf.differentiableOn (by norm_num) q hq).const_mul _),
      GT03.partialV_const_mul _ (hD q hq) (hf.differentiableOn (by norm_num) q hq)]
  have dv := differentiableWithinAt_partialV hf hD hp
  have dve := differentiableWithinAt_partialV he hD hp
  rw [partialU_congr heq hp, partialU_sub (hD p hp) dve (dv.const_mul _),
    GT03.partialU_const_mul _ (hD p hp) dv]

/-- Graph node RR-F1-D (P63-65-RERUNS §3.3, D-phi): subtraction of
the scalar wave equations gives the exact source forcing, with only radius
and scalar coefficients. -/
theorem rrF1D_scalar {D : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    {Λ eps : ℝ} (hs : IsDoubleNullSolution 3 Λ D O r phi)
    (he : IsDoubleNullSolution 3 Λ D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    2*rE p*partialU D (partialV D (scalarDifference phi phiE eps)) p +
      partialU D rE p*partialV D (scalarDifference phi phiE eps) p +
      partialV D rE p*partialU D (scalarDifference phi phiE eps) p =
        scalarDifferenceForcing D r rE phi eps p := by
  have hD := hs.2.1 p hp
  have dphi := hs.2.2.2.2.1.differentiableOn (by norm_num) p hp
  have dphie := he.2.2.2.2.1.differentiableOn (by norm_num) p hp
  have dr := hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have dre := he.2.2.2.1.differentiableOn (by norm_num) p hp
  have dv := differentiableWithinAt_partialV (hs.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hp
  have hscaled : EqOn (partialV D (fun q => (1-eps)*phi q))
      (fun q => (1-eps)*partialV D phi q) D := by
    intro q hq
    exact GT03.partialV_const_mul _ (hs.2.1 q hq)
      (hs.2.2.2.2.1.differentiableOn (by norm_num) q hq)
  rw [scalarDifference_mixed hs.2.1
    (hs.2.2.2.2.1.of_le (by norm_num)) (he.2.2.2.2.1.of_le (by norm_num)) hp]
  unfold scalarDifferenceForcing scalarDifference radiusDifference
  rw [partialV_sub hD dphie (dphi.const_mul _),
    partialU_sub hD dphie (dphi.const_mul _),
    GT03.partialV_const_mul _ hD dphi, GT03.partialU_const_mul _ hD dphi,
    partialU_sub hD dre dr, partialV_sub hD dre dr,
    partialU_congr hscaled hp, GT03.partialU_const_mul _ hD dv]
  have hsW := (hs.2.2.2.2.2.2 p hp).1
  have heW := (he.2.2.2.2.2.2 p hp).1
  linear_combination heW - (1-eps)*hsW

end CriticalCollapse.RrChainB
