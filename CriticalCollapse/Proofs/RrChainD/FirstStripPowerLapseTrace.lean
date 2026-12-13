module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.EpsChainB.OutgoingCorrection
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Elem NCData EpsChainB RrChainC DoubleNull

/-- RR64B-CLOSE §§4.3–4.5. The actual raw power chart leaves the
incoming log-lapse and second incoming radius jets invariant. Its
outgoing log-lapse jet includes the derivative of the power Jacobian. -/
theorem rr64b1_powerTraceJets {c Λ eps uIn : ℝ} (hΛ : Λ < 0) (he : 0 < eps)
    (hd : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1)
    {Ω r φ : ℝ × ℝ → ℝ} :
    let a := (cEps c eps)^2
    let b := 1-a
    let m := 1/(2*b)
    let S := firstStrip c Λ uIn eps
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let E := F '' S
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let O := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
    IsDoubleNullSolution 3 Λ S Ω r φ →
    ∀ p ∈ S,
      partialU E (fun q => Real.log (O q)) (F p) =
        partialU S (fun q => Real.log (Ω q)) p ∧
      partialV E (fun q => Real.log (O q)) (F p) =
        (2*m*|p.2|^a)*partialV S (fun q => Real.log (Ω q)) p -
          ((b-1)/b)/(F p).2 ∧
      partialU E (partialU E (r ∘ w)) (F p) = partialU S (partialU S r) p := by
  intro a b m S F E w O hSol p hp
  have hb : 0 < b := sub_pos.mpr ha
  have hSolE : IsDoubleNullSolution 3 Λ E O (r ∘ w) (φ ∘ w) :=
    (firstStripPower_solution_iff hΛ he hd ha 3).mpr hSol
  have hSol₂ : IsDoubleNullSolution 2 Λ E O (r ∘ w) (φ ∘ w) :=
    ⟨by norm_num,hSolE.2.1,hSolE.2.2.1.of_le (by norm_num),
      hSolE.2.2.2.1.of_le (by norm_num),hSolE.2.2.2.2.1.of_le (by norm_num),
      hSolE.2.2.2.2.2⟩
  have hNeg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he hd p hp
  have hEn : MapsTo Prod.snd E (Iio (0:ℝ)) := by
    rintro q ⟨z,hz,rfl⟩
    exact (negativePowerChart_diffeomorphism hb 1).mapsTo (hNeg z hz)
  have hInv (p : ℝ × ℝ) (hp : p ∈ S) : w (F p) = p := by
    dsimp only [w,F]
    rw [negativePowerChart_inverse hb.ne' (hNeg p hp)]
  let H := fun V : ℝ => -(Real.log b) - ((b-1)/b)*Real.log (-V)
  have hH (V : ℝ) (hV : V < 0) :
      HasDerivAt H (-(((b-1)/b)/V)) V := by
    have hh := (Real.hasDerivAt_log (neg_ne_zero.mpr hV.ne)).comp V (hasDerivAt_id V).neg
    change HasDerivAt (fun x : ℝ => Real.log (-x)) ((-V)⁻¹*(-1)) V at hh
    have hLog : HasDerivAt (fun x : ℝ => Real.log (-x)) V⁻¹ V := by
      simpa only [inv_neg,neg_mul_neg,mul_one] using hh
    simpa only [H,zero_sub,div_eq_mul_inv] using
      (hasDerivAt_const V (-Real.log b)).fun_sub (hLog.const_mul ((b-1)/b))
  have hJac (q : ℝ × ℝ) (hq : q ∈ E) :
      Real.log (b*(-(w q).2)^(b-1)) = -H q.2 := by
    have hqV : q.2 < 0 := hEn hq
    have hPos := neg_pos.mpr hqV
    simp only [w,negativePowerChart,neg_neg]
    rw [Real.log_mul hb.ne' (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hPos _) _).ne',
      Real.log_rpow (Real.rpow_pos_of_pos hPos _),Real.log_rpow hPos]
    dsimp only [H]
    ring
  have hLogEq : EqOn (fun q => Real.log (O q) - H q.2)
      ((fun p => Real.log (Ω p)) ∘ w) E := by
    intro q hq
    have hqV : q.2 < 0 := hEn hq
    have hΩ : 0 < Ω (w q) := by
      obtain ⟨z,hz,rfl⟩ := hq
      rw [hInv z hz]
      exact hSol.2.2.2.2.2.1 z hz
    have hJ : 0 < b*(-(w q).2)^(b-1) := by
      simp only [w,negativePowerChart,neg_neg]
      exact mul_pos hb (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hqV) _) _)
    change Real.log (Ω (w q)/(b*(-(w q).2)^(b-1))) - H q.2 = Real.log (Ω (w q))
    rw [Real.log_div hΩ.ne' hJ.ne',hJac q hq]
    ring
  have hpE : F p ∈ E := mem_image_of_mem F hp
  have hLogR := hSol.2.2.1.log (fun z hz => (hSol.2.2.2.2.2.1 z hz).ne')
  have hLogChart := firstStripPower_partials (f := fun q => Real.log (Ω q)) hΛ he hd ha hSol
    p hp (hLogR.differentiableOn (by norm_num) p hp)
  have hCorrection := logLapse_outgoingCorrection hSol₂ hpE hEn
    (hH (F p).2 (hEn hpE)).hasDerivWithinAt
  have hRuEq : EqOn (partialU E (r ∘ w)) ((partialU S r) ∘ w) E := by
    rintro q ⟨z,hz,rfl⟩
    have hh := (firstStripPower_partials (f := r) hΛ he hd ha hSol z hz
      (hSol.2.2.2.1.differentiableOn (by norm_num) z hz)).1
    change partialU E (r ∘ w) (F z) = partialU S r (w (F z))
    rwa [hInv z hz]
  have hRu : ContDiffOn ℝ 1 (partialU S r) S :=
    contDiffOn_partialU (n := 1) (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1
  have hRuChart := (firstStripPower_partials (f := partialU S r) hΛ he hd ha hSol p hp
    (hRu.differentiableOn (by norm_num) p hp)).1
  refine ⟨hCorrection.1.symm.trans ((partialU_congr hLogEq hpE).trans hLogChart.1),?_,
    (partialU_congr hRuEq hpE).trans hRuChart⟩
  have hV := hCorrection.2.symm.trans ((partialV_congr hLogEq hpE).trans hLogChart.2)
  change partialV E (fun q => Real.log (O q)) (F p) - -(((b-1)/b)/(F p).2) =
    (2*m*|p.2|^a)*partialV S (fun q => Real.log (Ω q)) p at hV
  linarith only [hV]

end CriticalCollapse.RrChainD
