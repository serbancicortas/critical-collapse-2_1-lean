module

public import CriticalCollapse.Proofs.RrChainB.FirstStripPreliminary

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull Rii283

/-- Graph node RR-64-B1 (RR-64-B §3.3 and B1-C0): the strong relative
errors give the metric comparability bounds on a uniform cone cutoff.
The model comparisons are obtained by applying the preliminary
comparison theorem to the exact pointwise model values. -/
theorem rr64B1_strongComparisons {Λ β₀ : ℝ}
    (hΛ : Λ < 0) (hβ₀ : 0 < β₀) (Cγ Cd : ℝ)
    (hCγ : 0 ≤ Cγ) (hCd : 0 ≤ Cd) :
    ∃ U > 0, ∃ gl > 0, ∃ gh > 0, ∃ dl > 0, ∃ dh > 0,
      ∀ c : ℝ, 3/4 ≤ c^2 → β₀ ≤ 2-alphaC c →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω r : ℝ × ℝ → ℝ,
      ∀ p ∈ regionII c Λ uIn,
      let a := c^2
      let β := 2-alphaC c
      let W := (|p.2|^a*|p.1|^(-a)+|p.1|^(2:ℝ))⁻¹
      let T := 1+|p.1|^(a+2)*|p.2|^(-a)
      let P := |p.1|^a*|p.2|^(-a)
      let ν := partialV D r p
      let γ := Ω p/ν
      |γ/gammaA c Λ p-1| ≤ Cγ*|p.1|^β →
      (∃ e, |e| ≤ Cd*|p.1|^β ∧ ν = dvRA c Λ p*(1+e)) →
      (gl*W ≤ γ ∧ γ ≤ gh*W) ∧
      (dl*T ≤ ν ∧ ν ≤ dh*T) ∧
      gl*dl*P ≤ Ω p ∧ Ω p ≤ gh*dh*P := by
  obtain ⟨U₀,hU₀,gl,hgl,gh,hgh,dl,hdl,dh,hdh,H⟩ :=
    rr64B1_preliminaryRealComparisons hΛ hβ₀
  let B := 1+Cγ*gh+Cd*dh
  have hB : 0 < B := by dsimp only [B]; positivity
  have hB₁ : 1 ≤ B := by dsimp only [B]; linarith only [mul_nonneg hCγ hgh.le,mul_nonneg hCd hdh.le]
  let U := min U₀ (min 1 (B⁻¹^(2/β₀)))
  have hU : 0 < U := lt_min hU₀ (lt_min one_pos (Real.rpow_pos_of_pos (inv_pos.mpr hB) _))
  refine ⟨U,hU,gl,hgl,gh,hgh,dl,hdl,dh,hdh,?_⟩
  intro c hc hβ uIn hu D Ω r p hp a β W T P ν γ hγ hν
  have hu₀ : uIn ∈ Ico (-U₀) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hvmodel : 0 < dvRA c Λ p := by
    unfold dvRA
    positivity
  let Ωm := fun _ : ℝ × ℝ => gammaA c Λ p*dvRA c Λ p
  let rm := fun x : ℝ × ℝ => dvRA c Λ p*x.2
  have hv : partialV univ rm p = dvRA c Λ p := by
    have hd : HasFDerivAt rm (dvRA c Λ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul _
    simp [partialV,fderivWithin_univ,hd.fderiv]
  have hγm : Ωm p/partialV univ rm p = gammaA c Λ p := by
    rw [hv]
    exact mul_div_cancel_right₀ _ hvmodel.ne'
  obtain ⟨hgm,hdm,_⟩ := H c hc hβ uIn hu₀ univ Ωm rm p hp
    (by rw [hγm,sub_self,abs_zero]; positivity)
    (by rw [hv,sub_self,abs_zero]; positivity)
  rw [hγm] at hgm
  rw [hv] at hdm
  have hx : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hxu : |p.1| ≤ U := by rw [abs_of_neg hp.2.1]; linarith only [hp.1,hu.1]
  have hSmall : |p.1|^(β/2) ≤ B⁻¹ := calc
    _ ≤ |p.1|^(β₀/2) := Real.rpow_le_rpow_of_exponent_ge hx
      (hxu.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (div_le_div_of_nonneg_right hβ (by norm_num))
    _ ≤ (B⁻¹^(2/β₀))^(β₀/2) := Real.rpow_le_rpow hx.le
      (hxu.trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
    _ = B⁻¹ := by
      rw [← Real.rpow_mul (inv_nonneg.mpr hB.le),
        show 2/β₀*(β₀/2) = 1 by field_simp,Real.rpow_one]
  have hScale : B*|p.1|^β ≤ |p.1|^(β/2) := calc
    _ = (B*|p.1|^(β/2))*|p.1|^(β/2) := by
      rw [mul_assoc,← Real.rpow_add hx,show β/2+β/2 = β by ring]
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hx.le _)
      ((mul_le_mul_of_nonneg_left hSmall hB.le).trans_eq (mul_inv_cancel₀ hB.ne'))
  have hW : 0 < W := by dsimp only [W]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hGA : 0 < gammaA c Λ p := (mul_pos hgl hW).trans_le hgm.1
  have hγerror : |γ-gammaA c Λ p| ≤ |p.1|^(β/2)*W := by
    rw [show γ-gammaA c Λ p = (γ/gammaA c Λ p-1)*gammaA c Λ p by
      rw [sub_mul,div_mul_cancel₀ _ hGA.ne',one_mul],abs_mul,abs_of_pos hGA]
    calc
      _ ≤ (Cγ*|p.1|^β)*(gh*W) :=
        mul_le_mul hγ hgm.2 hGA.le (by positivity)
      _ = (Cγ*gh)*|p.1|^β*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith only [mul_nonneg hCd hdh.le])
          (Real.rpow_nonneg hx.le _)).trans hScale) hW.le
  obtain ⟨e,he,heq⟩ := hν
  have hνerror : |ν-dvRA c Λ p| ≤ |p.1|^(β/2)*T := by
    rw [heq,show dvRA c Λ p*(1+e)-dvRA c Λ p = e*dvRA c Λ p by ring,abs_mul,abs_of_pos hvmodel]
    calc
      _ ≤ (Cd*|p.1|^β)*(dh*T) := mul_le_mul he hdm.2 hvmodel.le (by positivity)
      _ = (Cd*dh)*|p.1|^β*T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith only [mul_nonneg hCγ hgh.le])
          (Real.rpow_nonneg hx.le _)).trans hScale) hT
  obtain ⟨hγ',hν',_,hΩ⟩ := H c hc hβ uIn hu₀ D Ω r p hp hγerror hνerror
  exact ⟨hγ',hν',hΩ⟩

end CriticalCollapse.RrChainB
