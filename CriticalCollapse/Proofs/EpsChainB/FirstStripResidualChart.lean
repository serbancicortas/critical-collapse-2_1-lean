module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.Prio12.FirstStripWave
public import CriticalCollapse.Proofs.C3x213.CentreJet

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set DoubleNull

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-B §3.0 and RR64B-CLOSE §3.4. The residual in the signed power-chart
energy equations is exactly the physical approximate residual times the
outgoing Jacobian. The mixed derivative uses the original closed-domain
within derivatives on both sides of the coordinate change. -/
theorem firstStrip_approximateResidual_chart {c Λ : ℝ} {D R : Set (ℝ × ℝ)}
    {Φ : ℝ × ℝ → ℝ}
    (ha : c^2 < 1) (hDR : D ⊆ R) (hD : UniqueDiffOn ℝ D)
    (hR : UniqueDiffOn ℝ R) (hneg : ∀ q ∈ D, q.1 < 0 ∧ q.2 < 0)
    (hΦ : ContDiffOn ℝ 2 Φ R) :
    let b := 1-c^2
    let m := 1/(2*b)
    let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' D
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let J := fun q : ℝ × ℝ => 2*m*|q.2|^(2*m-1)
    let κ := m*(4 : ℝ)^(-2*c^2)*|Λ| *(c^2+2)⁻¹
    ∀ q ∈ E,
    2*partialU E (partialV E (Φ ∘ w)) q-|q.1|⁻¹*partialV E (Φ ∘ w) q+
        (|q.1|⁻¹*J q+κ*|q.1|^(c^2+1))*partialU E (Φ ∘ w) q =
      J q*(2*partialU R (partialV R Φ) (w q)+
        (-(w q).1/2)⁻¹*(-(1/2))*partialV R Φ (w q)+
        (-(w q).1/2)⁻¹*dvRA c Λ (w q)*partialU R Φ (w q)) := by
  intro b m E w J κ
  have hb : 0 < b := sub_pos.mpr ha
  have hbInv : b⁻¹ = 2*m := by
    dsimp [m]
    field_simp
  have hm : 2*m*(1-c^2) = 1 := by
    change 2*m*b = 1
    rw [← hbInv,inv_mul_cancel₀ hb.ne']
  have hn (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 := (hneg q hq).2
  let chart := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
  have hleft (q : ℝ × ℝ) (hq : q ∈ D) : w (chart q) = q := by
    simp only [w,chart,negativePowerChart_inverse hb.ne' (hn q hq),Prod.eta]
  have hw : MapsTo w E R := by
    rintro _ ⟨q,hq,rfl⟩
    change w (chart q) ∈ R
    rw [hleft q hq]
    exact hDR hq
  have hEn (q : ℝ × ℝ) (hq : q ∈ E) : q.1 < 0 ∧ q.2 < 0 := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact ⟨(hneg p hp).1, neg_neg_of_pos
      (Real.rpow_pos_of_pos (neg_pos.mpr (hn p hp)) _)⟩
  have hE := (negativePowerChart_nullReparam hb hn 2).uniqueDiffOn_image (by norm_num) hD
  have hwd : ContDiffOn ℝ 1 w E :=
    contDiffOn_fst.prodMk ((negativePowerChart_contDiffOn b⁻¹ 1).comp
      contDiffOn_snd (fun q hq => (hEn q hq).2))
  have hΦD := hΦ.mono hDR
  have hVR := contDiffOn_partialV (n := 1) hΦ hR
  have hVd := hVR.differentiableOn one_ne_zero
  have hVw := (hVR.comp hwd hw).differentiableOn one_ne_zero
  have hJ (p : ℝ × ℝ) (hp : p ∈ D) :
      (b*(-p.2)^(b-1))⁻¹ = J (chart p) := by
    have hp0 := neg_pos.mpr (hn p hp)
    dsimp [J,chart,negativePowerChart]
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg hp0.le _),
      ← Real.rpow_mul hp0.le, mul_inv, ← Real.rpow_neg hp0.le, hbInv]
    rw [show -(b-1) = b*(2*m-1) by nlinarith only [hm]]
  have restrictPartials {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f R)
      (p : ℝ × ℝ) (hp : p ∈ D) :
      partialU D f p = partialU R f p ∧ partialV D f p = partialV R f p := by
    have heq := fderivWithin_subset hDR (hD p hp) (hf p (hDR hp))
    exact ⟨by simp only [partialU,heq],by simp only [partialV,heq]⟩
  have hU {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f R) (p : ℝ × ℝ) (hp : p ∈ D) :
      partialU E (f ∘ w) (chart p) = partialU R f p :=
    (negativePowerChart_partials hb hn hD hp ((hf.mono hDR) p hp)).1.trans
      (restrictPartials hf p hp).1
  have hV : EqOn (partialV E (Φ ∘ w)) (fun q => J q*(partialV R Φ ∘ w) q) E := by
    rintro _ ⟨p,hp,rfl⟩
    change partialV E (Φ ∘ w) (chart p) = J (chart p)*partialV R Φ (w (chart p))
    rw [(negativePowerChart_partials hb hn hD hp (hΦD.differentiableOn (by norm_num) p hp)).2,
      hJ p hp,hleft p hp,(restrictPartials (hΦ.differentiableOn (by norm_num)) p hp).2]
  have hJd (q : ℝ × ℝ) (hq : q ∈ E) :
      HasFDerivAt J ((2*m*(2*m-1)*(-q.2)^(2*m-2)) •
        -(ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).neg
    have hd := (Real.hasDerivAt_rpow_const (p := 2*m-1)
      (x := -q.2) (Or.inl (neg_ne_zero.mpr (hEn q hq).2.ne))).hasFDerivAt
    have heq : J =ᶠ[nhds q] fun z : ℝ × ℝ => 2*m*(-z.2)^(2*m-1) := by
      filter_upwards [continuous_snd.continuousAt.eventually_lt
        continuousAt_const (hEn q hq).2] with z hz
      simp only [J,abs_of_neg hz]
    have hh := (hd.comp q hs).const_mul (2*m)
    apply HasFDerivAt.congr_of_eventuallyEq _ heq
    have hL : (2*m) • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((2*m-1)*(-q.2)^(2*m-1-1))).comp (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) =
      (2*m*(2*m-1)*(-q.2)^(2*m-2)) • -(ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      apply ContinuousLinearMap.ext
      intro i
      change 2*m*((-i.2)*((2*m-1)*(-q.2)^(2*m-1-1))) =
        (2*m*(2*m-1)*(-q.2)^(2*m-2))*(-i.2)
      rw [show 2*m-1-1 = 2*m-2 by ring]
      ring
    change HasFDerivAt (fun z : ℝ × ℝ => 2*m*(-z.2)^(2*m-1)) _ q
    rw [← hL]
    exact hh
  have hJzero (q : ℝ × ℝ) (hq : q ∈ E) : partialU E J q = 0 := by
    rw [partialU,(hJd q hq).hasFDerivWithinAt.fderivWithin (hE q hq)]
    simp
  rintro _ ⟨p,hp,rfl⟩
  have hpE : chart p ∈ E := mem_image_of_mem _ hp
  change 2*partialU E (partialV E (Φ ∘ w)) (chart p)-|p.1|⁻¹*partialV E (Φ ∘ w) (chart p)+
      (|p.1|⁻¹*J (chart p)+κ*|p.1|^(c^2+1))*partialU E (Φ ∘ w) (chart p) = _
  have hmix := C3x213.partialU_mul_at hE
    (fun q hq => (hJd q hq).differentiableAt.differentiableWithinAt) hVw hpE
  have hco := Prio12.strip2B_realFirstStripWaveCoefficient (Λ := Λ)
    (hEn _ hpE).1 (hEn _ hpE).2 hm
  change 2*J (chart p)*dvRA c Λ ((chart p).1,negativePowerChart (2*m) (chart p).2)/ |p.1| =
    |p.1|⁻¹*J (chart p)+κ*|p.1|^(c^2+1) at hco
  rw [← hbInv] at hco
  change 2*J (chart p)*dvRA c Λ (w (chart p))/ |p.1| = _ at hco
  have hp0 := (hneg p hp).1
  have hp1 : (-p.1/2)⁻¹ = 2/ |p.1| := by
    rw [abs_of_neg hp0]
    field_simp
  rw [Calc.partialU_congr hV hpE,hmix,hJzero _ hpE,zero_mul,zero_add,
    hU hVd p hp,hV hpE,hU (hΦ.differentiableOn (by norm_num)) p hp,← hco]
  change _ = J (chart p)*(2*partialU R (partialV R Φ) (w (chart p))+
    (-(w (chart p)).1/2)⁻¹*(-(1/2))*partialV R Φ (w (chart p))+
    (-(w (chart p)).1/2)⁻¹*dvRA c Λ (w (chart p))*partialU R Φ (w (chart p)))
  rw [hleft p hp,hp1]
  simp only [Function.comp_apply,hleft p hp]
  ring

end CriticalCollapse.EpsChainB
