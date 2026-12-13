module

public import CriticalCollapse.Proofs.Prio1.SourceGeometry
public import CriticalCollapse.Proofs.Prio1.HorizontalExtension
public import CriticalCollapse.Proofs.Prio1.RadiusTransport
public import CriticalCollapse.Proofs.Prio1.RadiusModel
public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds
public import CriticalCollapse.Proofs.RiiOwnerB.BoundaryBounds

@[expose] public section

namespace CriticalCollapse.Prio1

open Set MeasureTheory DoubleNull RiiOwnerB RiiOwnerA Riixi300

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): the actual outgoing radius derivative
extends by its exact logarithmic transport formula relative to dvRA.
The positive half-power lapse error is integrable at the excluded vertex.
This analytic lemma takes the intermediate radius/gamma extensions explicitly. -/
theorem radiusRatio_extension {n : ℕ} (hn : 4 ≤ n) {c Λ uIn A Cr Cg : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1:ℝ) 0) (hA : 0 ≤ A) (hCr : 0 ≤ Cr) (hCg : 0 ≤ Cg)
    {D : Set (ℝ × ℝ)} {Ω2 r φ R₀ Γ₀ : ℝ × ℝ → ℝ}
    (hsub : regionII c Λ uIn ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hData : HasCurveCData c Λ uIn D A Ω2 r φ)
    (hpos : ∀ p ∈ regionII c Λ uIn, 0 < partialV D r p)
    (hrad : ∀ p ∈ regionII c Λ uIn, |r p+p.1/2| ≤ Cr*|p.1|^(c^2+2))
    (hgam : ∀ p ∈ regionII c Λ uIn, ∃ e : ℝ,
      |e| ≤ Cg*|p.1|^((2-alphaC c)/2) ∧
      Ω2 p/partialV D r p =
        ((4:ℝ)^(2*c^2-1/2)*|p.2|^(c^2)*|p.1|^(-c^2)+
          |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ))⁻¹*(1+e))
    (hsmall : ∀ u ∈ Ico uIn 0, A*|u|^(2-alphaC c) ≤ 1/4)
    (hR₀ : ContinuousOn R₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hΓ₀ : ContinuousOn Γ₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (eR : EqOn R₀ (fun p => r (Eiib299.chartW n p)) (regionIIV n c Λ uIn))
    (eΓ : EqOn Γ₀ (fun p => Ω2 (Eiib299.chartW n p)/partialV D r (Eiib299.chartW n p))
      (regionIIV n c Λ uIn)) :
    ∃ V₀ : ℝ × ℝ → ℝ, ContinuousOn V₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn V₀ (partialV (regionIIV n c Λ uIn) (fun p => r (Eiib299.chartW n p)))
        (regionIIV n c Λ uIn) ∧
      ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, 0 < V₀ p := by
  let P := regionIIV n c Λ uIn
  let Q := P ∪ coneC0Minus uIn
  let w := Eiib299.chartW n
  let β := 2-alphaC c
  let κ := β/2
  let a : ℝ → ℝ := fun V => uCurve c Λ (-|V|^(2*n))
  let f : ℝ × ℝ → ℝ := fun p => Real.log (partialV D r (w p)/dvRA c Λ (w p))
  let g : ℝ × ℝ → ℝ := fun p =>
    ((4:ℝ)^(2*c^2-1/2)*|p.2|^(2*(n:ℝ)-1)*|p.1|^(-c^2)+
      |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ))⁻¹
  let E : ℝ × ℝ → ℝ := fun p => Λ/2*(Γ₀ p*R₀ p-g p*(-p.1/2))
  let G := 4*(c^2+2)/|Λ|
  let B := |Λ|/2*G*(Cg*(1/2+Cr)+Cr)
  let T := 4*(A+1/(2*(c^2+2)))
  have hβ : 0 < β := (SmallB151.two_sub_alphaC_mem n hn c hc).1
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκq : κ ≤ c^2+1 := by dsimp [κ,β,alphaC]; nlinarith [sq_nonneg c]
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hcne := hcB.2.2
  have hL := abs_pos.mpr hΛ.ne
  have hG : 0 < G := by dsimp [G]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hn1 : 1 ≤ n := by omega
  have hgeo (p : ℝ × ℝ) (hp : p ∈ P) := (SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.1 < 0 ∧ p.2 < 0 := ⟨(hgeo p hp).2.1,(hgeo p hp).2.2.2⟩
  have hX (p : ℝ × ℝ) (hp : p ∈ P) : 0 < |p.1| ∧ |p.1| ≤ 1 := by
    refine ⟨abs_pos.mpr (hneg p hp).1.ne,?_⟩
    rw [abs_of_neg (hneg p hp).1]
    linarith [huIn.1,(hgeo p hp).1]
  have hQR : MapsTo w P (regionII c Λ uIn) := by
    rintro p ⟨z,hz,rfl⟩
    simpa only [w,Eiib299.chartW,SmallB151.negPow_coordV hn1 hz.2.2.2.le] using hz
  have hQD : MapsTo w P D := fun p hp => hsub (hQR hp)
  have hw : ContinuousOn w P := by
    have H : Continuous (fun p : ℝ × ℝ => (p.1,-(-p.2)^(2*n))) := by fun_prop
    exact H.continuousOn.congr (fun p hp => by simp only [w,Eiib299.chartW,abs_of_neg (hneg p hp).2])
  have hvC := (contDiffOn_partialV (n := 1) (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  have hfraw : ContinuousOn (fun p => Real.log (partialV D r p/dvRA c Λ p)) (regionII c Λ uIn) :=
    ((hvC.mono hsub).div Rii283.dvRA_contDiffOn.continuousOn
      (fun p hp => Phias301.dvRA_pos.ne')).log
        (fun p hp => (div_pos (hpos p hp) Phias301.dvRA_pos).ne')
  have hf : ContinuousOn f P := hfraw.comp hw hQR
  have hmodels := radiusModels_continuous hn hc hΛ (uIn := uIn)
  have hg : ContinuousOn g Q := hmodels.1
  have hE : ContinuousOn E Q := ((hΓ₀.mul hR₀).sub (hg.mul (continuous_fst.neg.div_const 2).continuousOn)).const_mul _
  have hgraw (p : ℝ × ℝ) : g p =
      ((4:ℝ)^(2*c^2-1/2)*|(w p).2|^(c^2)*|(w p).1|^(-c^2)+
        |Λ|/(4*(c^2+2))*|(w p).1|^(2:ℕ))⁻¹ := by
    dsimp only [g,w,Eiib299.chartW]
    rw [← coordPower hn hc p]
    rfl
  have hboundP (p : ℝ × ℝ) (hp : p ∈ P) : |E p| ≤ B*|p.1|^(κ-1) := by
    have hx := hX p hp
    have hx0 := hx.1
    have hden : 0 < |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ) := by positivity
    have hdenle : |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ) ≤
        (4:ℝ)^(2*c^2-1/2)*|p.2|^(2*(n:ℝ)-1)*|p.1|^(-c^2)+
          |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ) := le_add_of_nonneg_left (by positivity)
    have hgpos : 0 ≤ g p := by dsimp [g]; positivity
    have hgG : g p ≤ G*|p.1|^(-2:ℝ) := by
      apply (inv_anti₀ hden hdenle).trans_eq
      rw [mul_inv_rev,inv_div,Real.rpow_neg (abs_nonneg p.1),Real.rpow_two]
      dsimp [G]
      ring
    obtain ⟨e,he,hγ⟩ := hgam (w p) (hQR hp)
    rw [← hgraw p] at hγ
    have H := radius_lapse_product_error hx.1 hx.2 (sq_nonneg c) hκq hCr hCg hG.le hgpos hgG
      (by simpa only [w,Eiib299.chartW,abs_of_neg (hneg p hp).1,neg_div,sub_neg_eq_add] using hrad (w p) (hQR hp))
      he hγ
    dsimp only [E]
    rw [eΓ hp,eR hp,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have H' := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ |Λ|/2)
    simpa only [B,w,Eiib299.chartW,abs_of_neg (hneg p hp).1,neg_div,mul_assoc] using H'
  have hXQ (p : ℝ × ℝ) (hp : p ∈ Q) : |p.1| ≠ 0 := by
    rcases hp with hp | hp
    · exact (hX p hp).1.ne'
    · exact (abs_pos.mpr hp.2.1.ne).ne'
  have hweight : ContinuousOn (fun p : ℝ × ℝ => B*|p.1|^(κ-1)) Q :=
    (continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (hXQ p hp))).const_mul B
  have hboundQ := regionII_boundary_le hn hc hΛ hE.abs hweight hboundP
  have hbi : IntegrableOn (fun t : ℝ => B*|t|^(κ-1)) (Ioo uIn 0) := by
    have hi : IntervalIntegrable (fun t : ℝ => (-t)^(κ-1)) volume uIn 0 := by
      rw [IntervalIntegrable.iff_comp_neg]
      simpa only [neg_neg,neg_zero] using
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < κ-1) :
          IntervalIntegrable (fun t : ℝ => t^(κ-1)) volume (-uIn) 0)
    have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le huIn.2.le).1 hi
    apply (hi'.const_mul B).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [abs_of_neg ht.2]
  have htrace (p : ℝ × ℝ) (hp : p ∈ P) : |f (a p.2,p.2)| ≤ T*|a p.2|^β := by
    have hs := regionIIV_horizontal hn hc hΛ hp
    have hpc : (a p.2,p.2) ∈ P := hs.2 _ ⟨hs.1,le_rfl⟩
    have hraw := hQR hpc
    have hvC : vCurve c Λ (a p.2) = (w p).2 :=
      Riid288.vCurve_uCurve (sq_pos_of_ne_zero hcne) hΛ hraw.2.2.2
    have hcurve : w (a p.2,p.2) ∈ curveC c Λ uIn :=
      Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hraw.1,hraw.2.1⟩,hvC.symm⟩
    have hd := (hData _ hcurve).2.2.2.2.2.2.1
    change |partialV D r (w (a p.2,p.2))-1/2| ≤ A*|a p.2|^β at hd
    have hsmall' := hsmall (a p.2) ⟨hraw.1,hraw.2.1⟩
    have hlo : (1/4:ℝ) ≤ partialV D r (w (a p.2,p.2)) := by linarith [(abs_le.mp hd).1]
    have hda : dvRA c Λ (w (a p.2,p.2)) = 1/2+1/(2*(c^2+2))*|a p.2|^β := by
      have H := Rii295.dvRA_on_curveC hcne hΛ.ne hraw.2.1
      change dvRA c Λ (a p.2,vCurve c Λ (a p.2)) = 1/2+1/(2*(c^2+2))*|a p.2|^β at H
      rw [hvC] at H
      exact H
    have hdal : (1/4:ℝ) ≤ dvRA c Λ (w (a p.2,p.2)) := by
      rw [hda]
      have hz : 0 ≤ 1/(2*(c^2+2))*|a p.2|^β := by positivity
      linarith
    have hdiff : |partialV D r (w (a p.2,p.2))-dvRA c Λ (w (a p.2,p.2))| ≤
        (A+1/(2*(c^2+2)))*|a p.2|^β := by
      calc
        _ = |(partialV D r (w (a p.2,p.2))-1/2)-(dvRA c Λ (w (a p.2,p.2))-1/2)| := by congr 1; ring
        _ ≤ |partialV D r (w (a p.2,p.2))-1/2|+|dvRA c Λ (w (a p.2,p.2))-1/2| := abs_sub ..
        _ ≤ A*|a p.2|^β+1/(2*(c^2+2))*|a p.2|^β := by
          rw [hda,add_sub_cancel_left,abs_of_nonneg (by positivity : 0 ≤ 1/(2*(c^2+2))*|a p.2|^β)]
          exact add_le_add hd le_rfl
        _ = _ := by ring
    have H := (abs_log_ratio_le (by norm_num : (0:ℝ) < 1/4) hlo hdal).trans
      (mul_le_mul_of_nonneg_left hdiff (by norm_num : 0 ≤ ((1/4:ℝ))⁻¹))
    simpa only [f,T,inv_div,inv_one,div_one,mul_assoc] using H
  have htransport (p : ℝ × ℝ) (hp : p ∈ P) :
      f p = f (a p.2,p.2)-∫ t in p.1..a p.2, E (t,p.2) := by
    have H := radiusLogRatio_integral hcne hΛ hsub hSol hpos (hQR hp)
    have hs := regionIIV_horizontal hn hc hΛ hp
    have heI : (∫ t in p.1..a p.2, E (t,p.2)) =
        ∫ t in p.1..a p.2, Λ/2*((Ω2 (t,(w p).2)/partialV D r (t,(w p).2))*r (t,(w p).2)-
          ((4:ℝ)^(2*c^2-1/2)*|(w p).2|^(c^2)*|t|^(-c^2)+|Λ|/(4*(c^2+2))*|t|^(2:ℕ))⁻¹*(-t/2)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs.1] at ht
      have htP := hs.2 t ht
      dsimp only [E]
      rw [eΓ htP,eR htP,hgraw (t,p.2)]
      rfl
    rw [heI]
    exact H
  obtain ⟨F₀,hF₀,eF₀⟩ := horizontalSource_extension hn hc hΛ hβ hf hE
    (fun p hp => by simpa only [Real.norm_eq_abs] using hboundQ p hp) hbi htrace htransport
  let V₀ : ℝ × ℝ → ℝ := fun p => ((n:ℝ)*|p.2|^(2*(n:ℝ)-1)+
      ((n:ℝ)*4^(-2*c^2-1/2)*|Λ|/(c^2+2))*|p.1|^(c^2+2))*Real.exp (F₀ p)
  refine ⟨V₀,hmodels.2.1.mul hF₀.rexp,?_,?_⟩
  · intro p hp
    have hd := (chart_partials (regionIIV_calculus hn hc hΛ).1 (fun p hp => (hneg p hp).2)
      hQD (hSol.2.2.2.1.differentiableOn (by norm_num)) hp).2
    have hcast : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]; push_cast; rfl
    rw [← Real.rpow_natCast,hcast] at hd
    change V₀ p = _
    dsimp only [V₀]
    rw [eF₀ hp,← radiusModel_chart hn hc (hneg p hp).2]
    rw [Real.exp_log (div_pos (hpos _ (hQR hp)) Phias301.dvRA_pos)]
    rw [hd]
    field_simp [Phias301.dvRA_pos.ne']
    rfl
  · intro p hp
    exact mul_pos (hmodels.2.2 p hp) (Real.exp_pos _)

end CriticalCollapse.Prio1
