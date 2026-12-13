module

public import CriticalCollapse.Proofs.RiEps.DifferenceLogUSource
public import CriticalCollapse.Proofs.RiEps.LapsePureJets
public import CriticalCollapse.Proofs.RiEps.PowerTransport
public import CriticalCollapse.Proofs.RiEps.DifferenceScalarActual

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3): linearity of the four
scalar difference jets used by the lapse source. All operators are
within the same closed domain, with finite C3 regularity. -/
theorem scalarDifference_lapse_jets
    {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {eps : ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hg : ContDiffOn ℝ 3 g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    let dp := scalarDifference f g eps
    partialU D dp p = partialU D g p-(1-eps)*partialU D f p ∧
    partialV D dp p = partialV D g p-(1-eps)*partialV D f p ∧
    partialU D (partialU D dp) p =
      partialU D (partialU D g) p-(1-eps)*partialU D (partialU D f) p ∧
    partialU D (partialV D dp) p =
      partialU D (partialV D g) p-(1-eps)*partialU D (partialV D f) p := by
  intro dp
  have hsf : ContDiffOn ℝ 3 (fun q => (1-eps)*f q) D := contDiffOn_const.mul hf
  have eu : EqOn (partialU D (fun q => (1-eps)*f q))
      (fun q => (1-eps)*partialU D f q) D := fun q hq =>
    GT03.partialU_const_mul _ (hD q hq) (hf.differentiableOn (by norm_num) q hq)
  have ev : EqOn (partialV D (fun q => (1-eps)*f q))
      (fun q => (1-eps)*partialV D f q) D := fun q hq =>
    GT03.partialV_const_mul _ (hD q hq) (hf.differentiableOn (by norm_num) q hq)
  have edu : EqOn (partialU D dp)
      (fun q => partialU D g q-(1-eps)*partialU D f q) D := by
    intro q hq
    change partialU D (fun q => g q-(1-eps)*f q) q = _
    rw [partialU_sub (hD q hq) (hg.differentiableOn (by norm_num) q hq)
      (hsf.differentiableOn (by norm_num) q hq),eu hq]
  have edv : EqOn (partialV D dp)
      (fun q => partialV D g q-(1-eps)*partialV D f q) D := by
    intro q hq
    change partialV D (fun q => g q-(1-eps)*f q) q = _
    rw [partialV_sub (hD q hq) (hg.differentiableOn (by norm_num) q hq)
      (hsf.differentiableOn (by norm_num) q hq),ev hq]
  have hfu := (contDiffOn_partialU (n := 2) hf hD).differentiableOn (by norm_num) p hp
  have hgu := (contDiffOn_partialU (n := 2) hg hD).differentiableOn (by norm_num) p hp
  have hfv := (contDiffOn_partialV (n := 2) hf hD).differentiableOn (by norm_num) p hp
  have hgv := (contDiffOn_partialV (n := 2) hg hD).differentiableOn (by norm_num) p hp
  refine ⟨edu hp,edv hp,?_,?_⟩
  · rw [partialU_congr edu hp,partialU_sub (hD p hp) hgu (hfu.const_mul _),
      GT03.partialU_const_mul _ (hD p hp) hfu]
  · rw [partialU_congr edv hp,partialU_sub (hD p hp) hgv (hfv.const_mul _),
      GT03.partialU_const_mul _ (hD p hp) hfv]

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 3): the squared-lapse
u difference has the exact product difference expansion. -/
theorem squaredLapse_difference_partialU
    {D : Set (ℝ × ℝ)} {O OE : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hO : ContDiffOn ℝ 2 O D)
    (hOE : ContDiffOn ℝ 2 OE D) (hpos : ∀ q ∈ D, 0 < O q)
    (hposE : ∀ q ∈ D, 0 < OE q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let L := fun q => Real.log (O q)
    let LE := fun q => Real.log (OE q)
    let DL := fun q => LE q-L q
    partialU D (fun q => OE q-O q) p =
      (OE p-O p)*partialU D LE p+O p*partialU D DL p := by
  intro L LE DL
  have hL := hO.log (fun q hq => (hpos q hq).ne')
  have hLE := hOE.log (fun q hq => (hposE q hq).ne')
  have h1 := (squaredLapse_pureU_jets hD hO hpos hp).1
  have h2 := (squaredLapse_pureU_jets hD hOE hposE hp).1
  dsimp only [DL]
  rw [partialU_sub (hD p hp) (hOE.differentiableOn (by norm_num) p hp)
      (hO.differentiableOn (by norm_num) p hp),
    partialU_sub (hD p hp) (hLE.differentiableOn (by norm_num) p hp)
      (hL.differentiableOn (by norm_num) p hp),h1,h2]
  ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 3): the actual
second-u log-lapse difference obeys the six-term scalar transport
source and the squared-lapse product difference. The source is derived
from two primitive C3 solutions, without a higher difference equation. -/
theorem lapseDifference_secondU_transport
    {D : Set (ℝ × ℝ)} {Lambda eps : ℝ}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (he : IsDoubleNullSolution 3 Lambda D OE rE phiE)
    (hclosure : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    let L := fun q => Real.log (O q)
    let LE := fun q => Real.log (OE q)
    let DL := fun q => LE q-L q
    let dp := scalarDifference phi phiE eps
    partialV D (partialU D (partialU D DL)) p =
      -(partialU D (partialU D dp) p*partialV D phiE p+
        partialU D dp p*partialU D (partialV D phiE) p+
        (1-eps)*(partialU D (partialU D phi) p*partialV D dp p+
          partialU D phi p*partialU D (partialV D dp) p)-
        eps*(2-eps)*(partialU D (partialU D phi) p*partialV D phi p+
          partialU D phi p*partialU D (partialV D phi) p))+
      (Lambda/2)*((OE p-O p)*partialU D LE p+O p*partialU D DL p) := by
  intro L LE DL dp
  have hL : ContDiffOn ℝ 3 L D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hLE : ContDiffOn ℝ 3 LE D := he.2.2.1.log (fun q hq => (he.2.2.2.2.2.1 q hq).ne')
  have es : EqOn (partialU D (partialU D DL))
      (fun q => partialU D (partialU D LE) q-partialU D (partialU D L) q) D :=
    fun q hq => (partialU_highOrder_sub hs.2.1 hLE hL hq).1
  have hLUU := (contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) hL hs.2.1) hs.2.1).differentiableOn (by norm_num) p hp
  have hLEUU := (contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) hLE hs.2.1) hs.2.1).differentiableOn (by norm_num) p hp
  rw [partialV_congr es hp,partialV_sub (hs.2.1 p hp) hLEUU hLUU,
    lapse_secondU_transport_equation he hclosure hp,
    lapse_secondU_transport_equation hs hclosure hp]
  obtain ⟨e1,e2,e3,e4⟩ := scalarDifference_lapse_jets hs.2.1 hs.2.2.2.2.1 he.2.2.2.2.1 (eps := eps) hp
  change partialU D dp p = _ at e1
  change partialV D dp p = _ at e2
  change partialU D (partialU D dp) p = _ at e3
  change partialU D (partialV D dp) p = _ at e4
  rw [e1,e2,e3,e4]
  have eo := squaredLapse_difference_partialU hs.2.1
    (hs.2.2.1.of_le (by norm_num)) (he.2.2.1.of_le (by norm_num))
    hs.2.2.2.2.2.1 he.2.2.2.2.2.1 hp
  rw [partialU_sub (hs.2.1 p hp) (he.2.2.1.differentiableOn (by norm_num) p hp)
    (hs.2.2.1.differentiableOn (by norm_num) p hp)] at eo
  change partialU D OE p-partialU D O p =
    (OE p-O p)*partialU D LE p+O p*partialU D DL p at eo
  calc
    _ = -(partialU D (partialU D phiE) p*partialV D phiE p+
        partialU D phiE p*partialU D (partialV D phiE) p-
        (partialU D (partialU D phi) p*partialV D phi p+
          partialU D phi p*partialU D (partialV D phi) p))+
        (Lambda/2)*(partialU D OE p-partialU D O p) := by ring
    _ = _ := by rw [eo]; ring

end CriticalCollapse.RiEps
