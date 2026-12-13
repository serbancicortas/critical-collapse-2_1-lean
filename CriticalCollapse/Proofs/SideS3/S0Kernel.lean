module

public import CriticalCollapse.Proofs.SideS3.S0Time

/-! # Riemann-function cancellations for GT-CT-S0
Source: L.251–262.
The second-order expressions below are the source's explicit formulas.
Their algebraic cancellation is proved separately from differentiating the radial integral.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2

/-- Graph node GT-CT-S0 (L.255): the kernel's s derivative is odd. -/
lemma gS_neg (σ ρ s : ℝ) : gS σ (ρ,-s) = -gS σ (ρ,s) := by
  have he : sideZ ρ σ (-s) = sideZ ρ σ s := by unfold sideZ; ring
  unfold gS
  rw [he]
  unfold sZs
  ring

/-- Graph node GT-CT-S0 (L.258): the kernel's radial derivative is even. -/
lemma gR_neg (σ ρ s : ℝ) : gR σ (ρ,-s) = gR σ (ρ,s) := by
  have he : sideZ ρ σ (-s) = sideZ ρ σ s := by unfold sideZ; ring
  unfold gR
  rw [he]
  unfold sZr
  ring

/-- Graph node GT-CT-S0 (L.261–262): the characteristic boundary bracket vanishes. -/
lemma gtCtS0_characteristicCancellation {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    deriv (fun r => sideKappa r σ) ρ + gR σ (ρ,ρ-σ) + gS σ (ρ,ρ-σ) +
      sideKappa ρ σ / ρ = 0 := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hd : HasDerivAt (fun r => sideKappa r σ) ((1/2)*(-(sM σ ρ)/(2*ρ))) ρ :=
    (hasDerivAt_sM hσ hρ).const_mul (1/2:ℝ)
  have he : legendrePExt 1 = 1 := by rw [← legendreP_eq_ext (le_refl 1),legendreP_one]
  rw [hd.deriv]
  unfold gR gS
  rw [sideZ_char hρ.ne' hσ.ne' rfl,he]
  unfold sZr sZs sideKappa sM
  field_simp
  ring

/-- Graph node GT-CT-S0 (L.260): the explicit interior kernel residual vanishes. -/
lemma gtCtS0_kernelResidual {ρ σ s : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hs : |s| ≤ ρ-σ) :
    gRR σ (ρ,s) + gR σ (ρ,s)/ρ - gSS σ (ρ,s) = 0 := by
  rw [gRR_add_sub_eq hσ (ρ,s) (lt_of_lt_of_le hσ hσρ),
    lgOde_eq_zero (one_le_sideZ hσ (show (ρ,s) ∈ sideRegion σ from ⟨hσρ,hs⟩)),mul_zero]

/-- Graph node GT-CT-S0 (L.262): the inner Duhamel slice is zero on its diagonal. -/
lemma gtCtS0_innerDiagonal (g : ℝ × ℝ → ℝ) (σ t : ℝ) : sideW g σ σ t = 0 := by
  simp [sideW]

/-- Graph node GT-CT-S0 (L.262): the first radial inner formula on its diagonal
is exactly g(σ,t)/σ, producing the forcing term in the outer derivative. -/
lemma gtCtS0_innerRadialDiagonal (g : ℝ × ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    sideWR g σ σ t = g (σ,t)/σ := by
  have he := two_mul_sigma_sideKappa hσ hσ
  have he' : 2*σ*sideKappa σ σ = 1 := by simpa [div_self hσ.ne'] using he
  simp only [sideWR,sub_self,add_zero,sub_zero,neg_zero,intervalIntegral.integral_same]
  apply (eq_div_iff hσ.ne').2
  linear_combination (g (σ,t))*he'

/-- The explicit second time formula of.
`g'` denotes the source's first time derivative; this expression is defined for any g'. -/
noncomputable def innerTT (g g' : ℝ × ℝ → ℝ) (ρ σ t : ℝ) : ℝ :=
  sideKappa ρ σ*(g' (σ,t+(ρ-σ))-g' (σ,t-(ρ-σ))) -
    gS σ (ρ,ρ-σ)*(g (σ,t-(ρ-σ))+g (σ,t+(ρ-σ))) +
      ∫ s in -(ρ-σ)..(ρ-σ), gSS σ (ρ,s)*g (σ,t-s)

/-- The explicit second radial formula of.
It is kept distinct from the actual second radial derivative until differentiation is proved. -/
noncomputable def innerRR (g g' : ℝ × ℝ → ℝ) (ρ σ t : ℝ) : ℝ :=
  deriv (fun r => sideKappa r σ) ρ*(g (σ,t-(ρ-σ))+g (σ,t+(ρ-σ))) +
    sideKappa ρ σ*(g' (σ,t+(ρ-σ))-g' (σ,t-(ρ-σ))) +
      gR σ (ρ,ρ-σ)*(g (σ,t-(ρ-σ))+g (σ,t+(ρ-σ))) +
        ∫ s in -(ρ-σ)..(ρ-σ), gRR σ (ρ,s)*g (σ,t-s)

/-- Graph node GT-CT-S0 (L.264): the second s derivative of the kernel is continuous
on each positive-radius integration interval. -/
lemma continuousOn_gSS {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    ContinuousOn (fun s => gSS σ (ρ,s)) (Icc (-(ρ-σ)) (ρ-σ)) := by
  intro s hs
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hz := one_le_sideZ hσ (show (ρ,s) ∈ sideRegion σ from ⟨hσρ,abs_le.2 hs⟩)
  have hZ := (hasDerivAt_sideZ_s (s := s) hσ hρ).continuousAt
  have hE1 := (analyticOnNhd_legendrePExt.deriv _ (one_le_mem_Ioi hz)).continuousAt.comp hZ
  have hE2 := (analyticOnNhd_legendrePExt.deriv.deriv _ (one_le_mem_Ioi hz)).continuousAt.comp hZ
  have hzs : ContinuousAt (fun s => sZs σ ρ s) s := by unfold sZs; fun_prop
  exact ((hE2.mul (hzs.pow 2)).add (hE1.mul continuousAt_const)).const_mul
    ((1/2:ℝ)*sM σ ρ) |>.continuousWithinAt

/-- Graph node GT-CT-S0 (L.264): the second radial kernel derivative is continuous
on each positive-radius integration interval. -/
lemma continuousOn_gRR {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    ContinuousOn (fun s => gRR σ (ρ,s)) (Icc (-(ρ-σ)) (ρ-σ)) := by
  intro s hs
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hz := one_le_sideZ hσ (show (ρ,s) ∈ sideRegion σ from ⟨hσρ,abs_le.2 hs⟩)
  have hZ := (hasDerivAt_sideZ_s (s := s) hσ hρ).continuousAt
  have hE := (analyticOnNhd_legendrePExt _ (one_le_mem_Ioi hz)).continuousAt.comp hZ
  have hE1 := (analyticOnNhd_legendrePExt.deriv _ (one_le_mem_Ioi hz)).continuousAt.comp hZ
  have hE2 := (analyticOnNhd_legendrePExt.deriv.deriv _ (one_le_mem_Ioi hz)).continuousAt.comp hZ
  have hzr : ContinuousAt (fun s => sZr σ ρ s) s := by unfold sZr; fun_prop
  have hzrr : ContinuousAt (fun s => sZrr σ ρ s) s := by unfold sZrr; fun_prop
  exact (((continuousAt_const.mul hE).add (continuousAt_const.mul (hE1.mul hzr))).add
    (continuousAt_const.mul ((hE2.mul (hzr.pow 2)).add (hE1.mul hzrr)))).const_mul
      (1/2:ℝ) |>.continuousWithinAt

/-- Graph node GT-CT-S0 (L.259–262): the source's explicit second-order formulas
have zero EPD residual. This is the Riemann-kernel and characteristic cancellation step. -/
theorem gtCtS0_innerFormulaResidual {ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hg : ContinuousOn (fun s => g (σ,t-s)) (Icc (-(ρ-σ)) (ρ-σ)))
    (g' : ℝ × ℝ → ℝ) :
    innerRR g g' ρ σ t + sideWR g ρ σ t / ρ - innerTT g g' ρ σ t = 0 := by
  have hab : -(ρ-σ) ≤ ρ-σ := by linarith
  have hiR : IntervalIntegrable (fun s => gR σ (ρ,s)*g (σ,t-s)) volume (-(ρ-σ)) (ρ-σ) := ((continuousOn_gR hσ hσρ).mul hg).intervalIntegrable_of_Icc (μ := volume) hab
  have hiRR : IntervalIntegrable (fun s => gRR σ (ρ,s)*g (σ,t-s)) volume (-(ρ-σ)) (ρ-σ) := ((continuousOn_gRR hσ hσρ).mul hg).intervalIntegrable_of_Icc (μ := volume) hab
  have hiSS : IntervalIntegrable (fun s => gSS σ (ρ,s)*g (σ,t-s)) volume (-(ρ-σ)) (ρ-σ) := ((continuousOn_gSS hσ hσρ).mul hg).intervalIntegrable_of_Icc (μ := volume) hab
  have he : (∫ s in -(ρ-σ)..(ρ-σ), gRR σ (ρ,s)*g (σ,t-s)) +
      (∫ s in -(ρ-σ)..(ρ-σ), gR σ (ρ,s)*g (σ,t-s))/ρ -
      (∫ s in -(ρ-σ)..(ρ-σ), gSS σ (ρ,s)*g (σ,t-s)) = 0 := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add hiRR (hiR.div_const ρ),
      ← intervalIntegral.integral_sub (hiRR.add (hiR.div_const ρ)) hiSS]
    have heq : (∫ s in -(ρ-σ)..(ρ-σ),
        (gRR σ (ρ,s)*g (σ,t-s)+gR σ (ρ,s)*g (σ,t-s)/ρ-gSS σ (ρ,s)*g (σ,t-s))) =
        ∫ s in -(ρ-σ)..(ρ-σ), (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hab] at hs
      have hh := gtCtS0_kernelResidual hσ hσρ (abs_le.2 hs)
      linear_combination (g (σ,t-s))*hh
    rw [heq,intervalIntegral.integral_zero]
  unfold innerRR innerTT sideWR
  have hc := gtCtS0_characteristicCancellation hσ hσρ
  linear_combination he + (g (σ,t-(ρ-σ))+g (σ,t+(ρ-σ)))*hc

end CriticalCollapse.SideS3
