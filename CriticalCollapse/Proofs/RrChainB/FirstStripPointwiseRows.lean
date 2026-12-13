module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripIncomingScalar
public import CriticalCollapse.Proofs.EpsChainB.FirstStripOutgoingScalar
public import CriticalCollapse.Proofs.EpsChainB.FirstStripMixedScalar
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPointwiseClosure

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData EpsChainB

/-- Graph node RR-64-B1 (B1-φ, B1-Ωu and B1-uu), RR64B-CLOSE
§§4.1–4.3 and 4.5. The scalar energy and covered-strip radius rows
give the sharp scalar bounds and the incoming lapse and radius rows
on the same closed power-chart solution. The matching coefficient A
is fixed before both endpoints. -/
theorem rr64B1_pointwiseRowsOnClosedStrip
    (c Λ A Gr Cr Co : ℝ) (hΛ : Λ < 0)
    (hA : 0 ≤ A) (hGr : 0 ≤ Gr) (hCr : 0 ≤ Cr) (hCo : 0 ≤ Co) :
    ∃ C > 0, ∀ eps : ℝ,
      let a := (cEps c eps)^2
      let m := 1/(2*(1-a))
      let δ := 2+(4*m-1)/(8*m^2)
      3/4 ≤ a → a < 1 →
      ∀ uIn uE : ℝ, -1 ≤ uIn → uIn < uE → uE < 0 →
      ∀ Ω r φ φa : ℝ × ℝ → ℝ,
      let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a) z.2)) ''
        {z : ℝ × ℝ | z ∈ regionIIEps uIn uE c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps uE}
      let curve := fun u => negativePowerChart (1-a) (vCurveEps c Λ eps u)
      IsDoubleNullSolution 2 Λ E Ω r φ → ContinuousOn (partialV E φa) E →
      (∀ q ∈ E,
        |q.1|/4 ≤ r q ∧ r q ≤ |q.1| ∧ |r q-|q.1|/2| ≤ Cr*|q.1|^(a+2) ∧
        |partialU E r q| ≤ 1 ∧
        |partialV E r q| ≤ Cr*(|q.1|^(a+2)+|q.2|^(2*m-1)) ∧ |Ω q| ≤ Co*|q.1|^a) →
      (∀ q ∈ E, |partialV E φa q| ≤ Gr*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ))) →
      (∀ q ∈ E,
        (∫ V in curve q.1..q.2, (partialV E φ (q.1,V)-partialV E φa (q.1,V))^2) ≤ |q.1|^δ) →
      (∀ u ∈ Icc uIn uE,
        let p := (u,curve u)
        |partialU E φ p-cEps c eps / (|u|)| ≤ A*|u|^(1-a*(a+1)) ∧
        |Real.sqrt (r p)*partialV E φ p| ≤ A*|p.2|^(m-1) ∧
        |partialU E (fun q => Real.log (Ω q)) p| ≤ A*|u|^(-1:ℝ) ∧
        |partialU E (partialU E r) p| ≤ A*|u|) →
      ∀ q ∈ E,
        |partialU E φ q-cEps c eps / (|q.1|)| ≤ C*|q.1|^(1-a*(a+1)) ∧
        |partialV E φ q| ≤ C*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1)) ∧
        |partialU E (partialV E φ) q| ≤ C*(|q.2|^(m-1)*|q.1|^(-(3/2):ℝ)+|q.1|^a) ∧
        |partialU E (fun p => Real.log (Ω p)) q| ≤ C*|q.1|^(-1:ℝ) ∧
        |partialU E (partialU E r) q| ≤ C*|q.1| := by
  obtain ⟨B₁,hB₁,H₁⟩ := firstStripPower_incomingScalar_uniform
    c Λ 1 Gr Cr A hΛ zero_le_one hGr hCr hA
  let P := 1+B₁
  let R := max Cr (1:ℝ)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hR : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
  obtain ⟨B₂,hB₂,H₂⟩ := firstStripPower_outgoingScalar_uniform c Λ Cr P A hΛ hCr hP hA
  obtain ⟨B₃,hB₃,H₃⟩ := firstStripPower_mixedScalar_uniform c Λ R B₁ B₂ hΛ hR hB₁.le hB₂.le
  obtain ⟨B₄,hB₄,H₄⟩ := firstStripPower_pointwiseClosure_uniform
    c Λ Co 1 B₁ B₂ A A hΛ hCo zero_le_one hB₁.le hB₂.le hA hA
  let C := B₁+B₂+B₃+B₄
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro eps a m δ ha ha₁ uIn uE huIn hu huE Ω r φ φa E curve hSol hφa hRows hApprox hFlux hCurve
  have hUi := H₁ eps ha ha₁ uIn uE huIn hu huE Ω r φ φa hSol hφa
    (fun q hq => ⟨(hRows q hq).1,(hRows q hq).2.1,(hRows q hq).2.2.1,(hRows q hq).2.2.2.1⟩)
    hApprox (by simpa only [one_mul] using hFlux) (fun u hu => (hCurve u hu).1)
  have hα : a*(a+1) ≤ 2 := by
    have H := mul_nonneg (sub_nonneg.mpr ha₁.le) (show 0 ≤ a+2 by linarith only [ha])
    nlinarith only [H]
  have hce : |cEps c eps| ≤ 1 := by
    apply (abs_le).2
    change (cEps c eps)^2 < 1 at ha₁
    constructor <;> nlinarith only [ha₁,sq_nonneg (cEps c eps-1),sq_nonneg (cEps c eps+1)]
  have hAbs (q : ℝ × ℝ) (hq : q ∈ E) : 0 < |q.1| ∧ |q.1| ≤ 1 := by
    obtain ⟨p,hp,rfl⟩ := hq
    have hp₀ := hp.1.2.1.trans_lt huE
    refine ⟨abs_pos.mpr hp₀.ne,?_⟩
    change |p.1| ≤ 1
    rw [abs_of_neg hp₀]
    linarith only [hp.1.1,huIn]
  have hU q (hq : q ∈ E) : |partialU E φ q| ≤ P*|q.1|^(-1:ℝ) :=
    RiiOwnerB.duPhi_bound_of_asymptotic (hAbs q hq).1 (hAbs q hq).2 hce hα hB₁.le (hUi q hq)
  have hVo := H₂ eps ha ha₁ uIn uE huIn huE Ω r φ hSol
    (fun q hq => ⟨(hRows q hq).1,(hRows q hq).2.2.2.2.1,hU q hq⟩)
    (fun u hu => (hCurve u hu).2.1)
  have hUV := H₃ eps ha ha₁ uIn uE huIn huE Ω r φ hSol (fun q hq => by
    refine ⟨(hRows q hq).1,((hRows q hq).2.2.2.1).trans (le_max_right _ _),?_,hUi q hq,hVo q hq⟩
    exact ((hRows q hq).2.2.2.2.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hIncoming := H₄ eps ha ha₁ uIn uE huIn hu huE Ω r φ hSol (fun q hq =>
    ⟨(hRows q hq).2.2.2.2.2,by
      rw [abs_of_nonneg ((div_nonneg (abs_nonneg _) (by norm_num)).trans (hRows q hq).1)]
      exact (hRows q hq).2.1,
      (hRows q hq).2.2.2.1,hUi q hq,hVo q hq⟩) (fun u hu => (hCurve u hu).2.2)
  intro q hq
  have hC₁ : B₁ ≤ C := by dsimp [C]; linarith only [hB₂,hB₃,hB₄]
  have hC₂ : B₂ ≤ C := by dsimp [C]; linarith only [hB₁,hB₃,hB₄]
  have hC₃ : B₃ ≤ C := by dsimp [C]; linarith only [hB₁,hB₂,hB₄]
  have hC₄ : B₄ ≤ C := by dsimp [C]; linarith only [hB₁,hB₂,hB₃]
  have hy (t : ℝ) : 0 ≤ |q.2|^t := Real.rpow_nonneg (abs_nonneg _) _
  have hx (t : ℝ) : 0 ≤ |q.1|^t := Real.rpow_nonneg (abs_nonneg _) _
  exact ⟨(hUi q hq).trans (mul_le_mul_of_nonneg_right hC₁ (by positivity)),
    (hVo q hq).trans (mul_le_mul_of_nonneg_right hC₂ (add_nonneg (mul_nonneg (hy _) (hx _)) (hx _))),
    (hUV q hq).trans (mul_le_mul_of_nonneg_right hC₃ (add_nonneg (mul_nonneg (hy _) (hx _)) (hx _))),
    (hIncoming q hq).2.2.1.trans (mul_le_mul_of_nonneg_right hC₄ (by positivity)),
    (hIncoming q hq).2.2.2.trans (mul_le_mul_of_nonneg_right hC₄ (abs_nonneg _))⟩

end CriticalCollapse.RrChainB
