module

public import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Transport
public import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Moments
public import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Coefficient

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory O2Chain

/-- The sharp characteristic estimate from the retained pointwise source envelopes.
The Duhamel formula and integrability use the actual physical fields. -/
theorem d2sharp_characteristic_bound
    {n L η loss outLoss Cw k B A Cb : ℝ} (hn : 4 ≤ n)
    (hη : 0 < η) (hloss : 0 < loss) (hlossη : loss ≤ η)
    (hout : outLoss ≤ 1/8) (hCw : 0 < Cw) (hk : 0 < k)
    (hB : 0 ≤ B) (hA : 0 < A) (hCb : 0 ≤ Cb) :
    let a := 1-1/(2*n)
    let h := a+2
    let β := h/(2*n)
    loss ≤ β/8 →
    ∃ C > 0, ∀ (u b v W e : ℝ), u ≤ b → b < 0 → -u ≤ 1 → W ∈ Ioc 0 1 →
      0 < e → W ≤ Cw*(-b)^β → W ≤ Cw*(-u)^β →
      ∀ {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ},
        IsDoubleNullSolution 3 L D Ω r φ →
        IsDoubleNullSolution 3 L De Ωe re φe →
        (∀ t ∈ Icc u b, (t,v) ∈ D ∩ closure (interior D) ∧
          0 < r (t,v) ∧ 0 < partialV D r (t,v)) →
        (∀ t ∈ Icc u b, (t,v) ∈ De ∩ closure (interior De) ∧
          0 < re (t,v) ∧ 0 < partialV De re (t,v)) →
        let Q := fun t : ℝ => bondiRadial D r (bondiRadial D r φ) (t,v)
        let Ψ := fun t : ℝ => bondiRadial De re (bondiRadial De re φe) (t,v) - (1-e)*Q t
        let K := fun t : ℝ => Real.sqrt (re (t,v)/re (u,v)) *
          (partialV De re (t,v)/partialV De re (u,v))^2
        let F := fun t : ℝ => bondiSecondSource L De Ωe re φe (t,v) -
          (1-e)*bondiSecondSource L D Ω r φ (t,v)
        let G := fun t : ℝ => (1-e)*(bondiSecondCoefficient L De Ωe re (t,v) -
          bondiSecondCoefficient L D Ω r (t,v))*Q t
        let Y := W^(2*n-1)
        let X := fun s : ℝ => s^h
        let M := fun t : ℝ => Real.sqrt ((-t)/(-u))*((X (-t)+Y)/(X (-u)+Y))^2
        let J := fun t : ℝ => (-t)^(-3-loss) +
          W^(-outLoss)*(W^(-n)*((-t)^(-5/2-loss)*min 1 (Y/X (-t))))+
          W^(-outLoss)*(W^(-3*n)*(-t)^(-3/2-loss)*
            min 1 (X (-t)/Y)*(min 1 (Y/X (-t)))^3)
        let damp := fun t => (-u)^(-(1/2 : ℝ))*(X (-t)+Y)*(-t)^(a+3/2-loss)/(X (-u)+Y)^2
        let Θ := fun t : ℝ =>
          let s := -t
          let T := X s
          s^(-(2 : ℝ)) + s^(-(1/2 : ℝ))*W^(-3*n)*min 1 ((Y/T)^2) +
            if Y < T then T^(-(2 : ℝ))*(k*W^(2*n/h))^(-(1/2 : ℝ))*W^(n-1)*
              (s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1)) else 0
        |K b*Ψ b| ≤ Cb*e*(W*(-u)^(-(25/4 : ℝ))) →
        (∀ t ∈ Icc u b, K t ≤ B*M t ∧ |F t| ≤ A*e*J t ∧
          K t*|G t| ≤ (A*e)*damp t*Θ t) →
        |Ψ u| ≤ C*e*((-u)^(-2-η)+W*(-u)^(-(25/4 : ℝ))) := by
  intro a h β hsmall
  have eh : 3-1/(2*n) = h := by dsimp [h,a]; ring
  obtain ⟨CF,hCF,HF⟩ := d2sharp_forcing_integral hn hCw hloss.le hout
    (by rwa [eh])
  obtain ⟨CG,hCG,HG⟩ := d2sharp_coefficient_integral hn hCw hk hloss hsmall
  let C := Cb+B*A*CF+CG*A+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u b v W e hub hb hU hW he hcurve hwidth D De Ω r φ Ωe re φe sol sole hseg hsege
    Q Ψ K F G Y X M J damp Θ hBound hRows
  have hu : 0 < -u := neg_pos.mpr (hub.trans_lt hb)
  have hPower (t : ℝ) (ht : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
  obtain ⟨cK,cF,cG,hT⟩ := d2sharp_transport_norm (e := e) sol sole hub hseg hsege
  have cK : ContinuousOn K (Icc u b) := cK
  have cF : ContinuousOn F (Icc u b) := cF
  have cG : ContinuousOn G (Icc u b) := cG
  have hT : |Ψ u| ≤ |K b*Ψ b| + (∫ t in u..b, K t*|F t|) + (∫ t in u..b, K t*|G t|) := hT
  have cM : ContinuousOn M (Icc u b) :=
    (continuousOn_id.neg.div_const _).sqrt.mul
      ((((continuousOn_id.neg.rpow_const (fun t ht => Or.inl (hPower t ht).ne')).add
        continuousOn_const).div_const _).pow 2)
  have hcF : ContinuousOn J (Icc u b) ∧
      (∫ t in u..b, M t*J t) ≤ CF*((-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))) := by
    simpa only [eh,X,M,J,Y] using HF u b W hub hb hU hW.1 hW.2
      (by rwa [eh]) (by rwa [eh])
  let P := (-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))
  have hF : (∫ t in u..b, K t*|F t|) ≤ (B*A*CF)*e*P := by
    calc
      _ ≤ ∫ t in u..b, (B*A*e)*(M t*J t) := by
        apply intervalIntegral.integral_mono_on hub
          ((cK.mul cF.abs).intervalIntegrable_of_Icc hub)
          ((continuousOn_const.mul (cM.mul hcF.1)).intervalIntegrable_of_Icc hub)
        intro t ht
        obtain ⟨hk',hf',_⟩ := hRows t ht
        have hK0 : 0 ≤ K t := by dsimp [K]; positivity
        change K t*|F t| ≤ (B*A*e)*(M t*J t)
        exact (mul_le_mul hk' hf' (abs_nonneg _) (hK0.trans hk')).trans_eq (by ring)
      _ = (B*A*e)*(∫ t in u..b, M t*J t) := intervalIntegral.integral_const_mul ..
      _ ≤ (B*A*e)*(CF*P) := mul_le_mul_of_nonneg_left hcF.2 (by positivity)
      _ = _ := by ring
  have hG : (∫ t in u..b, K t*|G t|) ≤ (CG*A)*e*P := by
    have hh := HG u b W (A*e) hub hb hU hW.1 hW.2 (mul_pos hA he) hcurve hwidth
      (fun t => K t*|G t|) (cK.mul cG.abs) (fun t ht => (hRows t ht).2.2)
    exact hh.trans_eq (by dsimp only [P]; ring)
  have hP0 : 0 ≤ P := add_nonneg (Real.rpow_nonneg hu.le _)
    (mul_nonneg hW.1.le (Real.rpow_nonneg hu.le _))
  have hW' : W*(-u)^(-(25/4 : ℝ)) ≤ P :=
    le_add_of_nonneg_left (Real.rpow_nonneg hu.le _)
  have hPη : P ≤ (-u)^(-2-η)+W*(-u)^(-(25/4 : ℝ)) :=
    add_le_add (Real.rpow_le_rpow_of_exponent_ge hu hU (by linarith)) le_rfl
  calc
    |Ψ u| ≤ _ := hT
    _ ≤ Cb*e*P + (B*A*CF)*e*P + (CG*A)*e*P :=
      add_le_add (add_le_add (hBound.trans (mul_le_mul_of_nonneg_left hW' (by positivity))) hF) hG
    _ ≤ C*e*P := by
      rw [show Cb*e*P+(B*A*CF)*e*P+(CG*A)*e*P = (Cb+B*A*CF+CG*A)*(e*P) by ring]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg he.le hP0)).trans_eq (by dsimp only [C]; ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left hPη (by positivity)

end CriticalCollapse.Cond
