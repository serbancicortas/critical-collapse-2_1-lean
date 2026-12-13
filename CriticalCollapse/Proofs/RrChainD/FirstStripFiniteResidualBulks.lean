module

public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteApproximateInputs
public import CriticalCollapse.Proofs.EpsChainB.FirstStripOutgoingResidual
public import CriticalCollapse.Proofs.EpsChainB.FirstStripResidualChart
public import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set NCData DoubleNull Elem EpsChainB RrChainC

/-- RR64B-CLOSE §§3.2–3.3, rows 3 and 9. The weighted physical
residual of the finite matching approximation supplies both signed
power-chart energy integrals. -/
theorem rr64b1_finiteResidualBulks
    (n c Λ T L : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*n))
    (hΛ : Λ < 0) (hT : 0 ≤ T) (hL : 0 ≤ L) :
    ∃ U > 0, ∃ E > 0, ∃ B > 0,
      ∀ eps ∈ Ioo (0:ℝ) E,
      let ce := cEps c eps
      let a := ce^2
      let m := 1/(2*(1-a))
      let α := alphaC ce
      let β := 2-α
      let K := (curveCoeffEps c Λ eps)^(1-a)
      let VC := fun t : ℝ => -(K*|t|^β)
      let s := fun W : ℝ => -(|W|/K)^(1/β)
      ∀ uIn ∈ Ico (-U) 0, ∀ θC φC : ℝ → ℝ,
      let t := uEps eps
      let I := Icc uIn t
      let Iout := Icc (vCurve ce Λ uIn) (vCurve ce Λ t)
      ContDiffOn ℝ 1 θC Iout → ContDiffOn ℝ 2 φC I →
      (∀ v ∈ Iout, |θC v| ≤ T*|v|^(-(1/2):ℝ)) →
      (∀ u ∈ I, |derivWithin φC I u| ≤ L*|u|⁻¹) →
      let Φ := phiA ce Λ θC φC
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart (1-a)⁻¹ q.2)
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ t ∧ VC p.1 ≤ p.2 ∧ p.2 ≤ VC t}
      let J := fun q : ℝ × ℝ => 2*m*|q.2|^(2*m-1)
      let κ := m*(4 : ℝ)^(-2*a)*|Λ| *(a+2)⁻¹
      let Fa := fun q : ℝ × ℝ =>
        2*partialU D (partialV D (Φ ∘ w)) q-|q.1|⁻¹*partialV D (Φ ∘ w) q+
          (|q.1|⁻¹*J q+κ*|q.1|^(a+1))*partialU D (Φ ∘ w) q
      ∀ f g : ℝ × ℝ → ℝ, ContinuousOn f D → ContinuousOn g D →
      ∀ u V δ₁ δ₂ : ℝ, (u,V) ∈ D →
      (∫ x in u..s V, ∫ W in VC x..V, |x|⁻¹*g (x,W)^2) ≤ |u|^δ₁ →
      (∀ W ∈ Icc (VC u) V, (∫ x in u..s W, |x|^a*f (x,W)^2) ≤ |u|^δ₂) →
      (∫ W in VC u..V, ∫ x in u..s W, |Fa (x,W)*g (x,W)|) ≤
        (2*n*B) * |u|^(δ₁/2+1+(4*m-1)/(8*m^2)) ∧
      (∫ x in u..s V, ∫ W in VC x..V, |x|^a*|Fa (x,W)*f (x,W)|) ≤
        (2*n*B) * |u|^(δ₂/2+a+2-α) := by
  have hc₁ : c^2 < 1 := by
    rw [hc]
    linarith only [one_div_pos.mpr (show 0 < 2*n by positivity)]
  obtain ⟨UP,hUP,P,hP,HP⟩ := rr64b1_finiteApproximateInputs c Λ T L hc₁ hΛ hT hL
  obtain ⟨EW,hEW,hEW₁,HW⟩ := firstStrip_perturbedIndexWindow n hn
  let U := min UP 1
  let E := EW
  let H := max 1 (|Λ|^2)
  let B₁ := Real.sqrt (2*P*max 1 (H^(2*n-1)))
  let B₂ := Real.sqrt (8*P)*(max 1 H)^(2*n)+Real.sqrt P*(max 1 H)^(2*n)
  have hB : 0 < max B₁ B₂ := lt_of_lt_of_le
    (by dsimp [B₁]; positivity) (le_max_left _ _)
  refine ⟨U,lt_min hUP one_pos,E,hEW,max B₁ B₂,hB,?_⟩
  intro eps he ce a m α β K VC s uIn huIn θC φC t I Iout hθ hφ hθbound hφbound Φ w
    D J κ Fa f g hf hg u V δ₁ δ₂ hp h₁ h₂
  let S := firstStrip c Λ uIn eps
  let F := fun q : ℝ × ℝ =>
    2 * partialU S (partialV S Φ) (w q) +
      (-q.1/2)⁻¹ * (-(1/2)) * partialV S Φ (w q) +
      (-q.1/2)⁻¹ * dvRA ce Λ (w q) * partialU S Φ (w q)
  have heW : eps ∈ Icc (0:ℝ) EW := ⟨he.1.le,he.2.le⟩
  have he₁ : eps ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.le.trans hEW₁⟩
  have huP : uIn ∈ Ico (-UP) 0 :=
    ⟨(neg_le_neg (min_le_left UP 1)).trans huIn.1,huIn.2⟩
  have hu1 : -1 ≤ uIn := (neg_le_neg (min_le_right UP 1)).trans huIn.1
  obtain ⟨ha,ha1,hml,hmn,hsquare⟩ := HW c hc eps heW
  change 3/4 ≤ a at ha
  change a < 1 at ha1
  change n-0.02 ≤ m at hml
  change m ≤ n at hmn
  change RiiEps.squareParameter m = a at hsquare
  have hα : RiiEps.alphaParameter m = α := by
    dsimp [RiiEps.alphaParameter,α,alphaC]
    rw [hsquare]
  have ht := uEps_neg he.1
  have ha0 : 0 < ce^2 := by change 0 < a; linarith
  have hce := sq_pos_iff.mp ha0
  have hb := sub_pos.mpr ha1
  have hk := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha ha1
  have hneg (q : ℝ × ℝ) (hq : q ∈ D) : q.1 < 0 ∧ q.2 < 0 :=
    ⟨hq.2.1.trans_lt ht,hq.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hk.1 (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) β)))⟩
  let chart := negativePowerChart (1-a)
  have hforward (q : ℝ × ℝ) (hq : q ∈ D) : chart (w q).2 = q.2 := by
    simpa only [chart,w,inv_inv] using
      negativePowerChart_inverse (inv_ne_zero hb.ne') (hneg q hq).2
  have hw : ContinuousOn w D :=
    continuousOn_fst.prodMk (((negativePowerChart_diffeomorphism hb 1).contDiffOn_inv.continuousOn).comp continuousOn_snd (fun q hq => (hneg q hq).2))
  have hβ : 0 < β := by
    change 0 < 2-a*(a+1)
    nlinarith only [mul_pos hb (show 0 < a+2 by linarith)]
  have hDir : (fun q : ℝ × ℝ => (q.1,chart q.2)) '' S = D :=
    firstStripPower_eq_realFirstStrip hΛ hce ha1 ht
  have hnegS (q : ℝ × ℝ) (hq : q ∈ S) : q.1 < 0 ∧ q.2 < 0 :=
    ⟨hq.1.2.1.trans_lt ht,hq.2.trans_lt (vCurveEps_neg c Λ eps t hΛ hce ht)⟩
  have hβ₁ : β ≤ 1 := by
    change 2-a*(a+1) ≤ 1
    nlinarith only [ha,sq_nonneg (a-3/4)]
  obtain hne | hsame := lt_or_eq_of_le (hp.1.trans hp.2.1)
  swap
  · have hu : u = t := le_antisymm hp.2.1 (hsame ▸ hp.1)
    have hV : V = VC t := le_antisymm hp.2.2.2 (hu ▸ hp.2.2.1)
    have hst : s (VC t) = t :=
      Prio12.strip2B_realFirstStripMatchingTime hk.1 hβ ht rfl
    subst u
    simp only [hV,hst,intervalIntegral.integral_same]
    exact ⟨by positivity,by positivity⟩
  have hDiffD : UniqueDiffOn ℝ D :=
    (realFirstStrip_calculus hne ht hk.1 hβ hβ₁).2.2.1
  have hInvImage : w '' D = S := by
    rw [← hDir,Set.image_image]
    have hwEq : EqOn (w ∘ fun q : ℝ × ℝ => (q.1,chart q.2)) id S := by
      intro q hq
      change w (q.1,chart q.2) = q
      simp only [w,chart,negativePowerChart_inverse hb.ne' (hnegS q hq).2,Prod.eta]
    change (w ∘ fun q : ℝ × ℝ => (q.1,chart q.2)) '' S = S
    rw [hwEq.image_eq,image_id]
  have hS : UniqueDiffOn ℝ S := by
    rw [← hInvImage]
    exact (negativePowerChart_nullReparam (inv_pos.mpr hb)
      (fun q hq => (hneg q hq).2) 2).uniqueDiffOn_image (by norm_num) hDiffD
  have hmap : MapsTo w D S := fun _ hq => hInvImage ▸ mem_image_of_mem w hq
  obtain ⟨hΦ,hRows⟩ := HP eps he₁ uIn huP ha hne hS θC φC hθ hφ hθbound hφbound
  have hDv := contDiffOn_partialV (n := 1) hΦ hS
  have hDu := (contDiffOn_partialU (n := 1) hΦ hS).continuousOn.comp hw hmap
  have hMix := (contDiffOn_partialU (n := 0) hDv hS).continuousOn.comp hw hmap
  have hDv' := hDv.continuousOn.comp hw hmap
  have hi : ContinuousOn (fun q : ℝ × ℝ => (-q.1/2)⁻¹) D :=
    (continuousOn_fst.neg.div_const 2).inv₀ (fun q hq =>
      div_ne_zero (neg_ne_zero.mpr (hneg q hq).1.ne) (by norm_num))
  have hdv : ContinuousOn (dvRA ce Λ ∘ w) D := by
    change ContinuousOn (fun q : ℝ × ℝ => 1/2+
      (1/2*(4:ℝ)^(-2*ce^2-1/2)*(|Λ|/(ce^2+2)))*
        |(w q).2|^(-ce^2)*|q.1|^(ce^2+2)) D
    exact continuousOn_const.add ((continuousOn_const.mul
      ((continuousOn_snd.comp hw (mapsTo_univ _ _)).abs.rpow_const
        (fun q hq => Or.inl (abs_ne_zero.mpr (hnegS _ (hmap hq)).2.ne)))).mul
      (continuousOn_fst.abs.rpow_const (fun _ _ => Or.inr (by positivity))))
  have hF : ContinuousOn F D :=
    ((continuousOn_const.mul hMix).add ((hi.mul continuousOn_const).mul hDv')).add
      ((hi.mul hdv).mul hDu)
  have hbound (q : ℝ × ℝ) (hq : q ∈ D) :
      |q.1| * |q.2|^(4*m-2) * F q^2 ≤
        P*(|q.1|^(2-2*α)*|q.2|^(2*m-2)+|q.1|^(2*a+1)) := by
    have hh := (hRows (w q) (hmap hq)).2.2
    change |q.1| * |chart (w q).2|^(4*m-2) * F q^2 ≤
      P*(|q.1|^(2-2*α)*|chart (w q).2|^(2*m-2)+|q.1|^(2*a+1)) at hh
    rwa [hforward q hq] at hh
  have hout := realFirstStrip_outgoingResidualBulk (F := F) (g := g) (δ := δ₁)
    hn hml hmn hu1 ht hk.1 hk.2 hP.le
  have hin := realFirstStrip_incomingResidualBulk (F := F) (e := f) (δ := δ₂)
    hn hml hmn hu1 ht hk.1 hk.2 hP.le
  dsimp only at hout hin
  rw [hα,hsquare] at hout hin
  have hChart := firstStrip_approximateResidual_chart (Λ := Λ) ha1 (Subset.rfl : S ⊆ S) hS hS hnegS hΦ
  dsimp only at hChart
  change ∀ q ∈ (fun q : ℝ × ℝ => (q.1,chart q.2)) '' S, _ at hChart
  rw [hDir] at hChart
  have hFa : EqOn Fa (fun q => J q*F q) D := by
    intro q hq
    exact hChart q hq
  have hJmul (q : ℝ × ℝ) (v : ℝ) :
      |(J q*F q)*v| = 2*m*(|q.2|^(2*m-1)*|F q*v|) := by
    have hm0 : 0 ≤ 2*m := by dsimp [m]; positivity
    have hw0 : 0 ≤ |q.2|^(2*m-1) := Real.rpow_nonneg (abs_nonneg _) _
    rw [mul_assoc,abs_mul,abs_of_nonneg (show 0 ≤ J q from mul_nonneg hm0 hw0)]
    dsimp [J]
    ring
  have hmatch (W : ℝ) (hW : W ∈ Icc (VC u) V) :
      s W ∈ Icc u t ∧ VC (s W) = W := by
    have hq : (u,W) ∈ D := ⟨hp.1,hp.2.1,hW.1,hW.2.trans hp.2.2.2⟩
    obtain ⟨z,⟨hz,hz'⟩,_⟩ := realFirstStrip_matchingPoint ht hk.1 hβ hq
    have heq : s W = z := Prio12.strip2B_realFirstStripMatchingTime hk.1 hβ
      (hz.2.trans_lt ht) hz'
    rw [heq]
    exact ⟨hz,hz'⟩
  have hseg (W : ℝ) (hW : W ∈ Icc (VC u) V) :
      MapsTo (fun x => (x,W)) (Icc u (s W)) D := by
    have hq : (u,W) ∈ D := ⟨hp.1,hp.2.1,hW.1,hW.2.trans hp.2.2.2⟩
    exact (realFirstStrip_horizontal ht hk.1 hβ hq (hmatch W hW).1 (hmatch W hW).2).2
  have hVmem : V ∈ Icc (VC u) V := ⟨hp.2.2.1,le_rfl⟩
  have hrect (x : ℝ) (hx : x ∈ Icc u (s V)) :
      ∀ W ∈ Icc (VC x) V, (x,W) ∈ D := by
    intro W hW
    have hx' := hseg V hVmem hx
    exact ⟨hx'.1,hx'.2.1,hW.1,hW.2.trans hp.2.2.2⟩
  have e₁ : (∫ W in VC u..V, ∫ x in u..s W, |Fa (x,W)*g (x,W)|) =
      (2*m)*(∫ W in VC u..V, ∫ x in u..s W, |W|^(2*m-1)*|F (x,W)*g (x,W)|) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro W hW
    rw [uIcc_of_le hp.2.2.1] at hW
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (hmatch W hW).1.1] at hx
    have h : Fa (x,W) = J (x,W)*F (x,W) := hFa (hseg W hW hx)
    dsimp only
    rw [h]
    exact hJmul (x,W) (g (x,W))
  have e₂ : (∫ x in u..s V, ∫ W in VC x..V, |x|^a*|Fa (x,W)*f (x,W)|) =
      (2*m)*(∫ x in u..s V, ∫ W in VC x..V, |x|^a*|W|^(2*m-1)*|F (x,W)*f (x,W)|) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (hmatch V hVmem).1.1] at hx
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro W hW
    rw [uIcc_of_le (hseg V hVmem hx).2.2.1] at hW
    have h : Fa (x,W) = J (x,W)*F (x,W) := hFa (hrect x hx W hW)
    dsimp only
    rw [h,hJmul]
    dsimp only
    ring
  have hbnd {I S B₀ : ℝ} (hI : I ≤ B₀*S) (hB₀ : B₀ ≤ max B₁ B₂) (hS : 0 ≤ S) :
      (2*m)*I ≤ (2*n*max B₁ B₂)*S := by
    have hm0 : 0 ≤ 2*m := by dsimp [m]; positivity
    have hB₀' := mul_le_mul_of_nonneg_right hB₀ hS
    calc
      (2*m)*I ≤ (2*m)*(max B₁ B₂*S) := mul_le_mul_of_nonneg_left (hI.trans hB₀') hm0
      _ ≤ (2*n)*(max B₁ B₂*S) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB.le hS)
      _ = _ := by ring
  rw [e₁,e₂]
  exact ⟨hbnd (hout hF hg hbound u V hp h₁) (le_max_left _ _) (by positivity),
    hbnd (hin hF hf hbound u V hp h₂) (le_max_right _ _) (by positivity)⟩

end CriticalCollapse.RrChainD
