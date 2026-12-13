module

public import CriticalCollapse.Proofs.EpsChainB.RealApproximateCancellation
public import CriticalCollapse.Proofs.EpsChainB.RealScalarWeight
public import CriticalCollapse.Proofs.Rii283.CurveCalculus
public import CriticalCollapse.Proofs.Rii283.BoundaryControl
public import CriticalCollapse.Proofs.Phias301.PhiAAsymptotic

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory NCData DoubleNull

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.1 (T4), source L.1468: the actual approximate scalar has
its uniform incoming inverse-radius bound at real n_epsilon. Its curve
incoming derivative is derived from the prescribed scalar trace by the
within-domain chain rule, including the cone endpoint. -/
theorem firstStrip_approximateIncoming_uniform
    (c Λ T L : ℝ) (hc1 : c^2 < 1) (hΛ : Λ < 0) (hT : 0 ≤ T) (hL : 0 ≤ L) :
    ∃ U > 0, ∃ B > 0, ∀ eps ∈ Icc (0:ℝ) 1,
      let ce := cEps c eps
      3/4 ≤ ce^2 → ∀ uIn ∈ Ico (-U) 0, ∀ θC φC : ℝ → ℝ,
      ContDiffOn ℝ 1 θC (Ico (vCurve ce Λ uIn) 0) →
      ContDiffOn ℝ 2 φC (Ico uIn 0) →
      (∀ v ∈ Ico (vCurve ce Λ uIn) 0, |θC v| ≤ T * |v|^(-(1/2):ℝ)) →
      (∀ u ∈ Ico uIn 0, |derivWithin φC (Ico uIn 0) u| ≤ L * |u|⁻¹) →
      let R := regionII ce Λ uIn
      ∀ p ∈ R, |partialU R (phiA ce Λ θC φC) p| ≤ B * |p.1|⁻¹ := by
  obtain ⟨UC,hUC,M,hM,HC⟩ := firstStrip_approximateScalarCancellation_uniform c Λ T hc1 hΛ hT
  obtain ⟨P,hP,HP⟩ := firstStrip_approximateScalarPhysical_uniform c Λ T hc1 hΛ hT
  let U := min UC 1
  let H := max 1 (|Λ|^2)
  let B := L+(3 * P+2 * M) * Real.sqrt H+1
  have hH : 0 < H := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨U,lt_min hUC one_pos,B,hB,?_⟩
  intro eps heps ce ha uIn huIn θC φC hθ hφ hdata hφdata R p hp
  have hce : |ce| ≤ |c| := by
    change |(1-eps) * c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr heps.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith [heps.1])
  have hac : ce^2 ≤ c^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ce) (abs_nonneg c)).mpr hce
  have ha1 := hac.trans_lt hc1
  have hc : ce ≠ 0 := by intro hz; simp [hz] at ha; norm_num at ha
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,min_le_left UC 1],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,min_le_right UC 1],huIn.2⟩
  have hX : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hX1 : |p.1| ≤ 1 := by rw [abs_of_neg hp.2.1]; linarith [hp.1,hu1.1]
  let K := Riid288.curveK ce Λ
  have hK : 0 < K := Riid288.curveK_pos ce hΛ
  have hKH : K ≤ H := by
    have hh := (firstStrip_curveCoefficient_uniform (c := c) (eps := eps) hΛ ha).2
    exact hh
  have hsKH : Real.sqrt K ≤ Real.sqrt H := Real.sqrt_le_sqrt hKH
  let a := vCurve ce Λ p.1
  let Φ := phiA ce Λ θC φC
  have ha0 : a < 0 := by
    rw [show a = -(K * |p.1|^(ce^2+2)) from Riid288.vCurve_eq (sq_pos_of_ne_zero hc) p.1]
    exact neg_neg_of_pos (by positivity)
  have hab : a ≤ p.2 := hp.2.2.1
  have hseg (v : ℝ) (hv : v ∈ Icc a p.2) : (p.1,v) ∈ R :=
    ⟨hp.1,hp.2.1,hv.1,hv.2.trans_lt hp.2.2.2⟩
  have hbase : (p.1,a) ∈ R := hseg a ⟨le_rfl,hab⟩
  have hreg := Duphia302.phiA_contDiffOn_two hc ha1 hΛ huIn.2 θC φC hθ hφ
  have hDv := (HP eps heps ha uIn hu1 θC φC hθ (hφ.of_le (by norm_num)) hdata).2
  have hMix (q : ℝ × ℝ) (hq : q ∈ R) :=
    (HC eps heps ha uIn huC θC φC hθ hφ hdata q hq).2
  have ha_abs : |a| = K * |p.1|^(ce^2+2) := by
    rw [show a = -(K * |p.1|^(ce^2+2)) from Riid288.vCurve_eq (sq_pos_of_ne_zero hc) p.1,
      abs_neg,abs_of_nonneg (by positivity)]
  have hsqrt : Real.sqrt |a| = Real.sqrt K * |p.1|^((ce^2+2)/2) := by
    rw [ha_abs,Real.sqrt_mul hK.le,Real.sqrt_eq_rpow (|p.1|^(ce^2+2)),← Real.rpow_mul hX.le]
    congr 2
    ring
  have hweak : |p.1|^((ce^2-1)/2) ≤ |p.1|⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hX hX1 (by nlinarith [sq_nonneg ce])
  have hsplit : |p.1|^(-(3/2):ℝ) * Real.sqrt |a| ≤ Real.sqrt H * |p.1|⁻¹ := by
    rw [hsqrt]
    calc
      _ = Real.sqrt K * (|p.1|^(-(3/2):ℝ) * |p.1|^((ce^2+2)/2)) := by ring
      _ = Real.sqrt K * |p.1|^((ce^2-1)/2) := by
        rw [← Real.rpow_add hX]
        congr 2
        ring
      _ ≤ _ := mul_le_mul hsKH hweak (by positivity) (Real.sqrt_nonneg _)
  let k := K * (ce^2+2) * |p.1|^(ce^2+1)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hspeed := (Rii283.vCurve_hasDerivAt (Λ := Λ) hc hp.2.1).hasDerivWithinAt (s := Ico uIn 0)
  have hmaps : MapsTo (fun u => (u,vCurve ce Λ u)) (Ico uIn 0) R := by
    intro u hu
    refine ⟨hu.1,hu.2,le_rfl,?_⟩
    change vCurve ce Λ u < 0
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc)]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _))
  have htrace := Rii283.hasDerivWithinAt_curve_trace (hreg.differentiableOn (by norm_num))
    hmaps ⟨hp.1,hp.2.1⟩ hspeed
  have heq : EqOn (fun u => Φ (u,vCurve ce Λ u)) φC (Ico uIn 0) := by
    intro u hu
    simp only [Φ,phiA,intervalIntegral.integral_same,add_zero]
  have hde := derivWithin_congr heq (heq ⟨hp.1,hp.2.1⟩)
  rw [htrace.derivWithin (uniqueDiffOn_Ico uIn 0 p.1 ⟨hp.1,hp.2.1⟩)] at hde
  change partialU R Φ (p.1,a)+k * partialV R Φ (p.1,a) = derivWithin φC (Ico uIn 0) p.1 at hde
  have hksqrt : k = (ce^2+2) * Real.sqrt |a| * |p.1|⁻¹ * Real.sqrt |a| := by
    have hpow : |p.1|^(ce^2+2) * |p.1|⁻¹ = |p.1|^(ce^2+1) := by
      rw [← Real.rpow_neg_one,← Real.rpow_add hX]
      congr 1
      ring
    calc
      k = (ce^2+2) * |a| * |p.1|⁻¹ := by rw [ha_abs]; dsimp [k]; rw [← hpow]; ring
      _ = _ := by
        conv_lhs => rw [← Real.mul_self_sqrt (abs_nonneg a)]
        ring
  have hspeedBound : |k * partialV R Φ (p.1,a)| ≤ 3 * P * Real.sqrt H * |p.1|⁻¹ := by
    have hroot : Real.sqrt |a| * |a|^(-(1/2):ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add (abs_pos.mpr ha0.ne)]
      norm_num
    rw [abs_mul,abs_of_nonneg hk]
    calc
      _ ≤ k * (P * (|p.1|^(-(1/2):ℝ) * |a|^(-(1/2):ℝ))) :=
        mul_le_mul_of_nonneg_left (hDv _ hbase) hk
      _ = (ce^2+2) * P * (|p.1|^(-(3/2):ℝ) * Real.sqrt |a|) := by
        rw [hksqrt]
        have hpow : |p.1|⁻¹ * |p.1|^(-(1/2):ℝ) = |p.1|^(-(3/2):ℝ) := by
          rw [← Real.rpow_neg_one,← Real.rpow_add hX]; congr 1; ring
        calc
          _ = (ce^2+2) * P * (|p.1|⁻¹ * |p.1|^(-(1/2):ℝ)) * Real.sqrt |a| * 
              (Real.sqrt |a| * |a|^(-(1/2):ℝ)) := by ring
          _ = _ := by rw [hroot,hpow]; ring
      _ ≤ (ce^2+2) * P * (Real.sqrt H * |p.1|⁻¹) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ ≤ 3 * P * (Real.sqrt H * |p.1|⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show ce^2+2 ≤ 3 by linarith) hP.le) (by positivity)
      _ = _ := by ring
  have hbaseBound : |partialU R Φ (p.1,a)| ≤ (L+3 * P * Real.sqrt H) * |p.1|⁻¹ := by
    have hh := abs_sub (derivWithin φC (Ico uIn 0) p.1) (k * partialV R Φ (p.1,a))
    have hval : partialU R Φ (p.1,a) = derivWithin φC (Ico uIn 0) p.1-k * partialV R Φ (p.1,a) := by linarith
    rw [← hval] at hh
    exact hh.trans (by nlinarith only [hφdata p.1 ⟨hp.1,hp.2.1⟩,hspeedBound])
  have hftc := Duphia302.phiA_partialU_ftc hc ha1 hΛ huIn.2 θC φC hθ hφ hp
  let f := fun v => partialV R (partialU R Φ) (p.1,v)
  let g := fun v : ℝ => (M * |p.1|^(-(3/2):ℝ)) * (-v)^(-(1/2):ℝ)
  have hg : ContinuousOn g (Icc a p.2) := by
    intro v hv
    exact continuousWithinAt_const.mul ((continuousWithinAt_id.neg).rpow_const
      (Or.inl (show -v ≠ 0 by linarith [hv.2.trans_lt hp.2.2.2])))
  have hm : ∀ v ∈ Ioc a p.2, ‖f v‖ ≤ g v := by
    intro v hv
    have hh := hMix (p.1,v) (hseg v (Ioc_subset_Icc_self hv))
    rw [Real.norm_eq_abs]
    dsimp [g,f]
    rw [← abs_of_neg (hv.2.trans_lt hp.2.2.2)]
    exact hh.trans_eq (by ring)
  have hint := intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall hm) (hg.intervalIntegrable_of_Icc (μ := volume) hab)
  rw [intervalIntegral.integral_const_mul] at hint
  have hscalar := mul_le_mul_of_nonneg_left (Phias301.integral_neg_rpow_neg_half_le hab hp.2.2.2)
    (show 0 ≤ M * |p.1|^(-(3/2):ℝ) by positivity)
  have hintBound : |∫ v in a..p.2, f v| ≤ (2 * M * Real.sqrt H) * |p.1|⁻¹ := by
    calc
      _ ≤ (M * |p.1|^(-(3/2):ℝ)) * (2 * Real.sqrt |a|) :=
        (show |∫ v in a..p.2, f v| ≤ _ by simpa only [Real.norm_eq_abs] using hint).trans hscalar
      _ = 2 * M * (|p.1|^(-(3/2):ℝ) * Real.sqrt |a|) := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hsplit (show 0≤2 * M by positivity)]
  have hdiff : partialU R Φ p = (∫ v in a..p.2, f v)+partialU R Φ (p.1,a) := by
    change partialU R Φ (p.1,p.2)-partialU R Φ (p.1,a) = ∫ v in a..p.2, f v at hftc
    rw [Prod.eta] at hftc
    linarith
  change |partialU R Φ p| ≤ _
  rw [hdiff]
  exact (abs_add_le _ _).trans ((add_le_add hintBound hbaseBound).trans
    (by dsimp [B]; nlinarith only [inv_nonneg.mpr hX.le]))

end CriticalCollapse.EpsChainB
