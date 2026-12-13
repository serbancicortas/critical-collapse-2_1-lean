module

public import CriticalCollapse.Proofs.Ria279.LapseRectangleTransport
public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport
public import CriticalCollapse.Proofs.RiiOwnerB.WaveTransport
public import CriticalCollapse.Proofs.Rij276.SqrtCalculus
public import CriticalCollapse.Proofs.Ria279.OpenRestrictionSix
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3, outgoing third scalar input):
the outgoing commutation of the scalar equation uses only three
derivatives, with the mixed jets ordered on the original domain. -/
private theorem outgoingScalarWave
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (hclosure : D ⊆ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D) :
    2*r p*partialU D (partialV D (partialV D phi)) p+
      partialU D r p*partialV D (partialV D phi) p+
      partialU D (partialV D r) p*partialV D phi p+
      partialV D (partialV D r) p*partialU D phi p+
      3*partialV D r p*partialU D (partialV D phi) p = 0 := by
  have hD := hs.2.1
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hf := hs.2.2.2.2.1
  have dr := hr.differentiableOn (by norm_num) p hp
  have drU := differentiableWithinAt_partialU hr hD hp
  have drV := differentiableWithinAt_partialV hr hD hp
  have dfU := differentiableWithinAt_partialU (hf.of_le (by norm_num)) hD hp
  have dfV := differentiableWithinAt_partialV (hf.of_le (by norm_num)) hD hp
  have hfV : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hf hD
  have dfUV := differentiableWithinAt_partialU hfV hD hp
  let X := fun q => r q*partialU D (partialV D phi) q
  let Y := fun q => partialU D r q*partialV D phi q
  let Z := fun q => partialV D r q*partialU D phi q
  have he : EqOn (fun q => 2*X q) (fun q => -(Y q+Z q)) D := by
    intro q hq
    have h := (hs.2.2.2.2.2.2 q hq).1
    dsimp only [X,Y,Z]
    linarith only [h]
  have hv := partialV_congr he hp
  have hneg : (fun q => -(Y q+Z q)) = (fun q => (-1:ℝ)*(Y q+Z q)) := by
    funext q
    ring
  rw [hneg,GT03.partialV_const_mul (g := X) 2 (hD p hp) (dr.mul dfUV),
    GT03.partialV_const_mul (g := fun q => Y q+Z q) (-1) (hD p hp)
      ((drU.mul dfV).add (drV.mul dfU)),
    partialV_add (f := Y) (g := Z) (hD p hp) (drU.mul dfV) (drV.mul dfU)] at hv
  dsimp only [X,Y,Z] at hv
  rw [partialV_mul (f := r) (g := partialU D (partialV D phi)) (hD p hp) dr dfUV,
    partialV_mul (f := partialU D r) (g := partialV D phi) (hD p hp) drU dfV,
    partialV_mul (f := partialV D r) (g := partialU D phi) (hD p hp) drV dfU,
    ← partialU_partialV_comm hfV hD hp (hclosure hp),
    ← partialU_partialV_comm hr hD hp (hclosure hp),
    ← partialU_partialV_comm (hf.of_le (by norm_num)) hD hp (hclosure hp)] at hv
  linarith only [hv]

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): exact outgoing third
scalar transport on a positive-radius source rectangle. The jet is
weighted by the square root of radius. Differentiating the incoming
transport as a rectangle integral avoids a fourth regularity premise. -/
theorem rieBC3_thirdScalar_radiusWeightedIntegral
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L a b l h v : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (hclosure : D ⊆ closure (interior D))
    (hrpos : ∀ p ∈ D, 0 < r p) (hab : a ≤ b) (hl : l < v) (hh : v < h)
    (hrect : Icc a b ×ˢ Icc l h ⊆ D) :
    let U := partialU D
    let V := partialV D
    let J := fun p => Real.sqrt (r p)*V (V (V phi)) p
    J (b,v)-J (a,v) = ∫ t in a..b,
      -(U (V (V r)) (t,v)*V phi (t,v)+2*U (V r) (t,v)*V (V phi) (t,v)+
        V (V (V r)) (t,v)*U phi (t,v)+4*V (V r) (t,v)*U (V phi) (t,v)+
        5*V r (t,v)*U (V (V phi)) (t,v))/(2*Real.sqrt (r (t,v))) := by
  intro U V J
  let S := fun q => Real.sqrt (r q)
  let A := partialV D (partialV D phi)
  let E := fun q => partialU D (partialV D r) q*partialV D phi q+partialV D (partialV D r) q*partialU D phi q+3*partialV D r q*partialU D (partialV D phi) q
  let F := fun q => S q*A q
  let Q := fun q => -E q/(2*S q)
  let C := fun q => partialV D r q*A q/(2*S q)
  let source := fun q => -(partialU D (partialV D (partialV D r)) q*partialV D phi q+2*partialU D (partialV D r) q*partialV D (partialV D phi) q+
    partialV D (partialV D (partialV D r)) q*partialU D phi q+4*partialV D (partialV D r) q*partialU D (partialV D phi) q+5*partialV D r q*partialU D (partialV D (partialV D phi)) q)/(2*S q)
  have hD := hs.2.1
  have hr := hs.2.2.2.1
  have hf := hs.2.2.2.2.1
  have hsqrt : ContDiffOn ℝ 4 S D := hr.sqrt (fun q hq => (hrpos q hq).ne')
  have hrV : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV hr hD
  have hrVV : ContDiffOn ℝ 2 (partialV D (partialV D r)) D := contDiffOn_partialV hrV hD
  have hrUV : ContDiffOn ℝ 2 (partialU D (partialV D r)) D := contDiffOn_partialU hrV hD
  have hfU : ContDiffOn ℝ 2 (partialU D phi) D := contDiffOn_partialU hf hD
  have hfV : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hf hD
  have hfUV : ContDiffOn ℝ 1 (partialU D (partialV D phi)) D := contDiffOn_partialU hfV hD
  have hA : ContDiffOn ℝ 1 A D := contDiffOn_partialV hfV hD
  have hS (q : ℝ × ℝ) (hq : q ∈ D) : 0 < S q := Real.sqrt_pos.2 (hrpos q hq)
  have hS2 : ContDiffOn ℝ 1 (fun q => 2*S q) D :=
    contDiffOn_const.mul (hsqrt.of_le (by norm_num))
  have hE : ContDiffOn ℝ 1 E D :=
    ((((hrUV.of_le (by norm_num)).mul (hfV.of_le (by norm_num))).add
      ((hrVV.of_le (by norm_num)).mul (hfU.of_le (by norm_num)))).add
        ((contDiffOn_const.mul (hrV.of_le (by norm_num))).mul hfUV))
  have hF : ContDiffOn ℝ 1 F D := (hsqrt.of_le (by norm_num)).mul hA
  have hQ : ContDiffOn ℝ 1 Q D := hE.neg.div hS2 (fun q hq => mul_ne_zero (by norm_num) (hS q hq).ne')
  have hC : ContDiffOn ℝ 1 C D := ((hrV.of_le (by norm_num)).mul hA).div hS2
    (fun q hq => mul_ne_zero (by norm_num) (hS q hq).ne')
  have hSder (q : ℝ × ℝ) (hq : q ∈ D) :
      partialU D S q = partialU D r q/(2*S q) ∧ partialV D S q = partialV D r q/(2*S q) := by
    have dr := hr.differentiableOn (by norm_num) q hq
    exact ⟨Rij276.partialU_sqrt (hD q hq) dr (hrpos q hq).ne',
      Rij276.partialV_sqrt (hD q hq) dr (hrpos q hq).ne'⟩
  have htransport : EqOn (partialU D F) Q D := by
    intro q hq
    have hW := outgoingScalarWave hs hclosure hq
    change 2*r q*partialU D A q+partialU D r q*A q+partialU D (partialV D r) q*partialV D phi q+
      partialV D (partialV D r) q*partialU D phi q+3*partialV D r q*partialU D (partialV D phi) q = 0 at hW
    change partialU D (fun q => S q*A q) q = -E q/(2*S q)
    rw [partialU_mul (hD q hq) (hsqrt.differentiableOn (by norm_num) q hq)
      (hA.differentiableOn (by norm_num) q hq),(hSder q hq).1]
    have hSq : (S q)^2 = r q := Real.sq_sqrt (hrpos q hq).le
    dsimp only [E]
    field_simp [(hS q hq).ne']
    linear_combination hW + 2 * (partialU D A q) * hSq
  have htrace (q : ℝ × ℝ) (hq : q ∈ D) : partialV D F q = J q+C q := by
    change partialV D (fun q => S q*A q) q = _
    rw [partialV_mul (hD q hq) (hsqrt.differentiableOn (by norm_num) q hq)
      (hA.differentiableOn (by norm_num) q hq),(hSder q hq).2]
    dsimp only [J,C,A]
    ring
  have he (q : ℝ × ℝ) (hq : q ∈ D) : partialV D Q q-partialU D C q = source q := by
    have dV := hrV.differentiableOn (by norm_num) q hq
    have dVV := hrVV.differentiableOn (by norm_num) q hq
    have dUV := hrUV.differentiableOn (by norm_num) q hq
    have dfV := hfV.differentiableOn (by norm_num) q hq
    have dfU := hfU.differentiableOn (by norm_num) q hq
    have dfUV := hfUV.differentiableOn (by norm_num) q hq
    have dA := hA.differentiableOn (by norm_num) q hq
    have ds := hsqrt.differentiableOn (by norm_num) q hq
    have esU : partialU D (fun q => 2*S q) q = 2*(partialU D r q/(2*S q)) := by
      rw [GT03.partialU_const_mul (g := S) 2 (hD q hq) ds,(hSder q hq).1]
    have esV : partialV D (fun q => 2*S q) q = 2*(partialV D r q/(2*S q)) := by
      rw [GT03.partialV_const_mul (g := S) 2 (hD q hq) ds,(hSder q hq).2]
    have eE : partialV D E q = partialU D (partialV D (partialV D r)) q*partialV D phi q+partialU D (partialV D r) q*A q+
        partialV D (partialV D (partialV D r)) q*partialU D phi q+4*partialV D (partialV D r) q*partialU D (partialV D phi) q+3*partialV D r q*partialU D A q := by
      let E1 := fun q => partialU D (partialV D r) q*partialV D phi q
      let E2 := fun q => partialV D (partialV D r) q*partialU D phi q
      let E3 := fun q => (3*partialV D r q)*partialU D (partialV D phi) q
      change partialV D (fun q => (E1 q+E2 q)+E3 q) q = _
      rw [partialV_add (f := fun q => E1 q+E2 q) (g := E3) (hD q hq)
        ((dUV.mul dfV).add (dVV.mul dfU)) ((dV.const_mul 3).mul dfUV),
        partialV_add (f := E1) (g := E2) (hD q hq) (dUV.mul dfV) (dVV.mul dfU)]
      dsimp only [E1,E2,E3]
      rw [partialV_mul (f := partialU D (partialV D r)) (g := partialV D phi) (hD q hq) dUV dfV,
        partialV_mul (f := partialV D (partialV D r)) (g := partialU D phi) (hD q hq) dVV dfU,
        partialV_mul (f := fun q => 3*partialV D r q) (g := partialU D (partialV D phi)) (hD q hq) (dV.const_mul 3) dfUV,
        GT03.partialV_const_mul 3 (hD q hq) dV,
        ← partialU_partialV_comm (hrV.of_le (by norm_num)) hD hq (hclosure hq),
        ← partialU_partialV_comm (hf.of_le (by norm_num)) hD hq (hclosure hq),
        ← partialU_partialV_comm hfV hD hq (hclosure hq)]
      dsimp only [A]
      ring
    have hden : 2*S q ≠ 0 := mul_ne_zero (by norm_num) (hS q hq).ne'
    have eNeg : partialV D (fun q => -E q) q = -partialV D E q := by
      have ee := GT03.partialV_const_mul (-1) (hD q hq) (hE.differentiableOn (by norm_num) q hq)
      simpa only [neg_one_mul] using ee
    change partialV D (fun q => -E q/(2*S q)) q-partialU D (fun q => partialV D r q*A q/(2*S q)) q = _
    rw [Cont180.partialV_div' (f := fun q => -E q) (g := fun q => 2*S q)
      (hD q hq) hden (hE.differentiableOn (by norm_num) q hq).neg (ds.const_mul 2),
      Cont180.partialU_div' (f := fun q => partialV D r q*A q) (g := fun q => 2*S q)
        (hD q hq) hden (dV.mul dA) (ds.const_mul 2),esU,esV,eNeg,eE,
      partialU_mul (f := partialV D r) (g := A) (hD q hq) dV dA]
    have hW := outgoingScalarWave hs hclosure hq
    change 2*r q*partialU D A q+partialU D r q*A q+partialU D (partialV D r) q*partialV D phi q+
      partialV D (partialV D r) q*partialU D phi q+3*partialV D r q*partialU D (partialV D phi) q = 0 at hW
    have hSq : (S q)^2 = r q := Real.sq_sqrt (hrpos q hq).le
    dsimp only [source,E]
    field_simp [(hS q hq).ne']
    ring_nf at hW hSq ⊢
    linear_combination (partialV D r q)*hW + 2*(partialV D r q)*(partialU D A q)*hSq
  have hseg (t : ℝ) (ht : t ∈ Icc a b) : (t,v) ∈ D := hrect ⟨ht,⟨hl.le,hh.le⟩⟩
  have hFTC := Ria279.ribLapse2_rectangle_transport hab hl hh hD hF hQ hrect htransport
  rw [htrace _ (hseg b ⟨hab,le_rfl⟩),htrace _ (hseg a ⟨le_rfl,hab⟩)] at hFTC
  have hInt := RiiOwnerB.partialU_integral hD hC hab hseg
  have hVC := (contDiffOn_partialV (n := 0) hQ hD).continuousOn
  have hUC := (contDiffOn_partialU (n := 0) hC hD).continuousOn
  have hvI : IntervalIntegrable (fun t => partialV D Q (t,v)) MeasureTheory.volume a b :=
    (hVC.comp (by fun_prop) hseg).intervalIntegrable_of_Icc hab
  have huI : IntervalIntegrable (fun t => partialU D C (t,v)) MeasureTheory.volume a b :=
    (hUC.comp (by fun_prop) hseg).intervalIntegrable_of_Icc hab
  change J (b,v)-J (a,v) = ∫ t in a..b, source (t,v)
  calc
    _ = (∫ t in a..b, partialV D Q (t,v))-(∫ t in a..b, partialU D C (t,v)) := by
      rw [intervalIntegral.integral_symm a b] at hInt
      exact (by linarith only [hFTC,hInt])
    _ = ∫ t in a..b, partialV D Q (t,v)-partialU D C (t,v) := (intervalIntegral.integral_sub hvI huI).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact he _ (hseg t ht)

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3, BC3-in): a constant
bound for the third scalar transport numerator and its terminal
trace controls the third jet at the initial slice. The incoming
radius equation in square-root form handles the apparent singularity. -/
theorem rieBC3_thirdScalar_bound_onRectangle
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L a b l h v M C : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (hclosure : D ⊆ closure (interior D))
    (hrpos : ∀ p ∈ D, 0 < r p) (hab : a ≤ b) (hl : l < v) (hh : v < h)
    (hrect : Icc a b ×ˢ Icc l h ⊆ D)
    (hrU : ∀ t ∈ Icc a b, partialU D r (t,v) ≤ -1/4)
    (hM : 0 ≤ M)
    (hEnd : |partialV D (partialV D (partialV D phi)) (b,v)| ≤ C)
    (hSource : ∀ t ∈ Icc a b,
      |partialU D (partialV D (partialV D r)) (t,v)*partialV D phi (t,v)+
        2*partialU D (partialV D r) (t,v)*partialV D (partialV D phi) (t,v)+
        partialV D (partialV D (partialV D r)) (t,v)*partialU D phi (t,v)+
        4*partialV D (partialV D r) (t,v)*partialU D (partialV D phi) (t,v)+
        5*partialV D r (t,v)*partialU D (partialV D (partialV D phi)) (t,v)| ≤ M) :
    |partialV D (partialV D (partialV D phi)) (a,v)| ≤ max C (4*M) := by
  let S := fun q => Real.sqrt (r q)
  let Z := partialV D (partialV D (partialV D phi))
  let F := fun q => partialU D (partialV D (partialV D r)) q*partialV D phi q+
    2*partialU D (partialV D r) q*partialV D (partialV D phi) q+
    partialV D (partialV D (partialV D r)) q*partialU D phi q+
    4*partialV D (partialV D r) q*partialU D (partialV D phi) q+
    5*partialV D r q*partialU D (partialV D (partialV D phi)) q
  let G := fun q => -F q/(2*S q)
  have hD := hs.2.1
  have hr := hs.2.2.2.1
  have hf := hs.2.2.2.2.1
  have hS : ContDiffOn ℝ 4 S D := hr.sqrt (fun q hq => (hrpos q hq).ne')
  have hdS : ContDiffOn ℝ 1 S D := hS.of_le (by norm_num)
  have hvR : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV hr hD
  have hvvR : ContDiffOn ℝ 2 (partialV D (partialV D r)) D := contDiffOn_partialV hvR hD
  have huvvR : ContDiffOn ℝ 1 (partialU D (partialV D (partialV D r))) D :=
    contDiffOn_partialU hvvR hD
  have huvR : ContDiffOn ℝ 2 (partialU D (partialV D r)) D := contDiffOn_partialU hvR hD
  have hvvvR : ContDiffOn ℝ 1 (partialV D (partialV D (partialV D r))) D :=
    contDiffOn_partialV hvvR hD
  have hvF : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hf hD
  have huF : ContDiffOn ℝ 2 (partialU D phi) D := contDiffOn_partialU hf hD
  have hvvF : ContDiffOn ℝ 1 (partialV D (partialV D phi)) D := contDiffOn_partialV hvF hD
  have huvF : ContDiffOn ℝ 1 (partialU D (partialV D phi)) D := contDiffOn_partialU hvF hD
  have huvvF : ContDiffOn ℝ 0 (partialU D (partialV D (partialV D phi))) D :=
    contDiffOn_partialU hvvF hD
  have hF : ContinuousOn F D := by
    dsimp only [F]
    exact ((((huvvR.continuousOn.mul hvF.continuousOn).add
      ((continuousOn_const.mul huvR.continuousOn).mul hvvF.continuousOn)).add
        (hvvvR.continuousOn.mul huF.continuousOn)).add
          ((continuousOn_const.mul hvvR.continuousOn).mul huvF.continuousOn)).add
            ((continuousOn_const.mul hvR.continuousOn).mul huvvF.continuousOn)
  have hSpos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < S q := Real.sqrt_pos.2 (hrpos q hq)
  have hG : ContinuousOn G D :=
    hF.neg.div (continuousOn_const.mul hS.continuousOn)
      (fun q hq => mul_ne_zero (by norm_num) (hSpos q hq).ne')
  have hseg (t : ℝ) (ht : t ∈ Icc a b) : (t,v) ∈ D := hrect ⟨ht,⟨hl.le,hh.le⟩⟩
  have ha := hseg a ⟨le_rfl,hab⟩
  have hb := hseg b ⟨hab,le_rfl⟩
  have hFTC := RiiOwnerB.partialU_integral hD hdS hab hseg
  rw [intervalIntegral.integral_symm a b] at hFTC
  have hGI : |∫ t in a..b, G (t,v)| ≤ 4*M*(S (a,v)-S (b,v)) := by
    have hGC := hG.comp (by fun_prop : ContinuousOn (fun t : ℝ => (t,v)) (Icc a b)) hseg
    have hder : ContDiffOn ℝ 0 (partialU D S) D := contDiffOn_partialU hdS hD
    have hCC := hder.continuousOn.comp
      (by fun_prop : ContinuousOn (fun t : ℝ => (t,v)) (Icc a b)) hseg
    calc
      _ ≤ ∫ t in a..b, |G (t,v)| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, -(4*M)*partialU D S (t,v) := by
        apply intervalIntegral.integral_mono_on hab (hGC.abs.intervalIntegrable_of_Icc hab)
          ((hCC.const_mul _).intervalIntegrable_of_Icc hab)
        intro t ht
        have hq := hseg t ht
        have hs' : 0 < 2*S (t,v) := by positivity [hSpos _ hq]
        change |-F (t,v)/(2*S (t,v))| ≤ -(4*M)*partialU D S (t,v)
        rw [abs_div,abs_neg,abs_of_pos hs',Rij276.partialU_sqrt (hD _ hq)
          (hr.differentiableOn (by norm_num) _ hq) (hrpos _ hq).ne']
        change |F (t,v)|/(2*S (t,v)) ≤ -(4*M)*(partialU D r (t,v)/(2*S (t,v)))
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right ((hSource t ht).trans (by
          nlinarith only [mul_nonneg hM (show 0 ≤ -1/4-partialU D r (t,v) by linarith only [hrU t ht])])) hs'.le
      _ = _ := by
        have ee : (∫ t in a..b, partialU D S (t,v)) = S (b,v)-S (a,v) :=
          by linarith only [hFTC]
        rw [intervalIntegral.integral_const_mul,ee]
        ring
  have hmono : S (b,v) ≤ S (a,v) := by
    have hP : (∫ t in a..b, partialU D S (t,v)) ≤ 0 := by
      have hsign (t : ℝ) (ht : t ∈ Icc a b) : partialU D S (t,v) ≤ 0 := by
        have hq := hseg t ht
        rw [Rij276.partialU_sqrt (hD _ hq) (hr.differentiableOn (by norm_num) _ hq) (hrpos _ hq).ne']
        apply div_nonpos_of_nonpos_of_nonneg (by linarith only [hrU t ht])
        change 0 ≤ 2*S (t,v)
        positivity [hSpos _ hq]
      have h := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab
        (fun t ht => neg_nonneg.mpr (hsign t ht))
      rw [intervalIntegral.integral_neg] at h
      exact neg_nonneg.mp h
    linarith only [hP,hFTC]
  have hI := rieBC3_thirdScalar_radiusWeightedIntegral hs hclosure hrpos hab hl hh hrect
  change S (b,v)*Z (b,v)-S (a,v)*Z (a,v) = ∫ t in a..b, G (t,v) at hI
  have hZ : S (a,v)*Z (a,v) = S (b,v)*Z (b,v) - ∫ t in a..b, G (t,v) := by
    linarith only [hI]
  have hA : S (a,v)*|Z (a,v)| ≤ (max C (4*M))*S (a,v) := by
    calc
      _ = |S (a,v)*Z (a,v)| := by rw [abs_mul,abs_of_pos (hSpos _ ha)]
      _ ≤ |S (b,v)*Z (b,v)|+|∫ t in a..b, G (t,v)| := by rw [hZ]; exact abs_sub _ _
      _ ≤ S (b,v)*C+4*M*(S (a,v)-S (b,v)) := by
        rw [abs_mul,abs_of_pos (hSpos _ hb)]
        exact add_le_add (mul_le_mul_of_nonneg_left hEnd (hSpos _ hb).le) hGI
      _ ≤ S (b,v)*max C (4*M)+max C (4*M)*(S (a,v)-S (b,v)) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (hSpos _ hb).le)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hmono))
      _ = _ := by ring
  have hA' : S (a,v)*|Z (a,v)| ≤ S (a,v)*max C (4*M) :=
    hA.trans_eq (mul_comm _ _)
  exact (mul_le_mul_iff_right₀ (hSpos _ ha)).mp hA'

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3, initial-cone transport):
above the prescribed characteristic and below the upper graph, the
rectangle for third scalar transport lies in Region I. The restriction
to positive radius preserves each derivative in the estimate. -/
theorem rieBC3_thirdScalar_aboveCharacteristic_of_rows
    {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U ∈ Ioc (0:ℝ) (1/2),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (Elem.eps1 uIn)),
      let b := Elem.uEps eps
      let D := NCData.regionIEps uIn b c L eps
      ∀ {O r phi : ℝ × ℝ → ℝ}, IsDoubleNullSolution 3 L D O r phi →
      HasCenterData D (phiCenterLog (NCData.cEps c eps)) O r phi →
      ∀ {u v : ℝ}, u ∈ Icc uIn b → b < v → v < NCData.vCurveEps c L eps u →
      ∀ {M C : ℝ}, 0 ≤ M →
      (∀ t ∈ Icc u b, partialU D r (t,v) ≤ -1/4) →
      |partialV D (partialV D (partialV D phi)) (b,v)| ≤ C →
      (∀ t ∈ Icc u b,
        |partialU D (partialV D (partialV D r)) (t,v)*partialV D phi (t,v)+
          2*partialU D (partialV D r) (t,v)*partialV D (partialV D phi) (t,v)+
          partialV D (partialV D (partialV D r)) (t,v)*partialU D phi (t,v)+
          4*partialV D (partialV D r) (t,v)*partialU D (partialV D phi) (t,v)+
          5*partialV D r (t,v)*partialU D (partialV D (partialV D phi)) (t,v)| ≤ M) →
      |partialV D (partialV D (partialV D phi)) (u,v)| ≤ max C (4*M) := by
  obtain ⟨U,hU,HU⟩ := epsilonRegion_uniform_order hn hL
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn eps he b D O r phi hs hd u v hu hv hcap M C hM hR hEnd hRows
  have hcl : D ⊆ closure (interior D) := (HU c hc uIn huIn eps he).2.2
  let A : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let E := D ∩ A
  have hA : IsOpen A := isOpen_lt continuous_fst continuous_snd
  have hED : E ⊆ D := inter_subset_left
  have hE : UniqueDiffOn ℝ E := hs.2.1.inter hA
  have hsol := Model2.isDoubleNullSolution_mono hs hED hE
  have hecl : E ⊆ closure (interior E) := Ria279.closureInterior_inter_open6 hA hcl
  have hr (q : ℝ × ℝ) (hq : q ∈ E) : 0 < r q :=
    lt_of_le_of_ne (hd.1 q hq.1).1 (fun hz => (ne_of_lt hq.2) ((hd.1 q hq.1).2.mp hz.symm))
  let l := (b+v)/2
  let h := (v+NCData.vCurveEps c L eps u)/2
  have hl : l < v := by dsimp [l]; linarith only [hv]
  have hh : v < h := by dsimp [h]; linarith only [hcap]
  have hrect : Icc u b ×ˢ Icc l h ⊆ E := by
    intro p hp
    have hb0 : b < 0 := Elem.uEps_neg he.1
    have hs0 := hp.1.2.trans_lt hb0
    have hu0 := hu.2.trans_lt hb0
    have hmon : |p.1| ≤ |u| := by rw [abs_of_neg hs0,abs_of_neg hu0]; exact neg_le_neg hp.1.1
    have hpow : 0 ≤ 1 + NCData.alphaEps c eps/(NCData.cEps c eps)^2 := by
      unfold NCData.alphaEps
      positivity
    have hk : 0 ≤ NCData.curveCoeffEps c L eps :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hcurve : NCData.vCurveEps c L eps u ≤ NCData.vCurveEps c L eps p.1 := by
      have H := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hmon hpow) hk
      unfold NCData.vCurveEps
      unfold NCData.curveCoeffEps at H
      linarith only [H]
    have hlt : p.1 < p.2 := hp.1.2.trans_lt ((show b < l by dsimp [l]; linarith only [hv]).trans_le hp.2.1)
    have hle : p.2 ≤ NCData.vCurveEps c L eps u :=
      hp.2.2.trans (by dsimp [h]; linarith only [hcap])
    exact ⟨⟨hu.1.trans hp.1.1,hp.1.2,hlt.le,hle.trans hcurve⟩,hlt⟩
  have hseg (t : ℝ) (ht : t ∈ Icc u b) : (t,v) ∈ E := hrect ⟨ht,⟨hl.le,hh.le⟩⟩
  have v1 (f : ℝ × ℝ → ℝ) : EqOn (partialV E f) (partialV D f) E :=
    fun q hq => (Ria279.partials_inter_open6 hA hq.2 f).2
  have u1 (f : ℝ × ℝ → ℝ) : EqOn (partialU E f) (partialU D f) E :=
    fun q hq => (Ria279.partials_inter_open6 hA hq.2 f).1
  have v2 (f : ℝ × ℝ → ℝ) : EqOn (partialV E (partialV E f)) (partialV D (partialV D f)) E :=
    fun q hq => (partialV_congr (v1 f) hq).trans (v1 (partialV D f) hq)
  have v3 (f : ℝ × ℝ → ℝ) :
      EqOn (partialV E (partialV E (partialV E f))) (partialV D (partialV D (partialV D f))) E :=
    fun q hq => (partialV_congr (v2 f) hq).trans (v1 (partialV D (partialV D f)) hq)
  have uv (f : ℝ × ℝ → ℝ) : EqOn (partialU E (partialV E f)) (partialU D (partialV D f)) E :=
    fun q hq => (partialU_congr (v1 f) hq).trans (u1 (partialV D f) hq)
  have uvv (f : ℝ × ℝ → ℝ) :
      EqOn (partialU E (partialV E (partialV E f))) (partialU D (partialV D (partialV D f))) E :=
    fun q hq => (partialU_congr (v2 f) hq).trans (u1 (partialV D (partialV D f)) hq)
  have h := rieBC3_thirdScalar_bound_onRectangle (C := C) hsol hecl hr hu.2 hl hh hrect
    (fun t ht => (u1 r (hseg t ht)).trans_le (hR t ht)) hM
    (by rwa [v3 phi (hseg b ⟨hu.2,le_rfl⟩)])
    (by
      intro t ht
      have hq := hseg t ht
      simpa only [v1 phi hq,v1 r hq,v2 phi hq,v2 r hq,v3 r hq,uv r hq,uv phi hq,
        uvv r hq,uvv phi hq,u1 phi hq] using hRows t ht)
  rwa [v3 phi (hseg u ⟨le_rfl,hu.2⟩)] at h

end CriticalCollapse.RiEps
