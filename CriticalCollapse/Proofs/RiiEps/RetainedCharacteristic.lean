module

public import CriticalCollapse.Proofs.RiiEps.RetainedModelTransport
public import CriticalCollapse.Proofs.RiiEps.RetainedTransportKernel
public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.RiiEps.FirstPhysicalChart
public import CriticalCollapse.Proofs.RiiEps.RetainedWeights

@[expose] public section

namespace CriticalCollapse.RiiEps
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

end CriticalCollapse.RiiEps
