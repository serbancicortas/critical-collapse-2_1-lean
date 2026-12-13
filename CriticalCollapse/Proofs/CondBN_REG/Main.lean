module

public import CriticalCollapse.Proofs.BnChainD.CommonRadius
public import CriticalCollapse.Proofs.Skel.BN_14
public import CriticalCollapse.Proofs.Skel.BN_15
public import CriticalCollapse.Proofs.Skel.BN_16
public import CriticalCollapse.Proofs.Skel.BN_19
public import CriticalCollapse.Proofs.Skel.BN_DEF
public import CriticalCollapse.Proofs.Skel.BN_REG

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.Cond

open Set Filter Topology BnChainC BnChainD

set_option linter.unusedVariables false in
/-- BN-20 assembles regularity for the nonpositive family. The audited target
supplies the predecessor outputs used in the assembly as local premises. -/
theorem BN_REG_of_skel (h_BN_14 : Skel.BN_14) (h_BN_15 : Skel.BN_15)
    (h_BN_16 : Skel.BN_16) (h_BN_19 : Skel.BN_19) (h_BN_DEF : Skel.BN_DEF) :
    Skel.BN_REG := by
  unfold Skel.BN_REG
  intro n _ Λ _ CE _ uIn _ V₀ _ V₆ _ Ωbg rbg φbg κ κ₁ VSharp rIn I hRadius
    ε₂ ε₃ εStar εMG U_F extra εFam hεFam K r φ T X ξ φ₀ d family
    hSmooth hUniform hJets hContinuity
  obtain ⟨hZero, hNegative⟩ := bnDef_members (fun ε v => φ ε (uIn, v)) ξ φ₀
  have hFamilyZero : family 0 = φ₀ := hZero
  have hFamilyNeg (lam : ℝ) (hLam : lam < 0) : family lam = d (-lam) := hNegative lam hLam
  refine ⟨hSmooth, hUniform, ?_⟩
  intro lam₀ hLam₀
  have hNeg : Tendsto (fun lam : ℝ => -lam) (𝓝[Ioc (-εFam) 0] lam₀) (𝓝 (-lam₀)) :=
    (show Tendsto (fun lam : ℝ => lam) (𝓝[Ioc (-εFam) 0] lam₀) (𝓝 lam₀) from
      nhdsWithin_le_nhds).neg
  rcases lt_or_eq_of_le hLam₀.2 with hLam₀Neg | rfl
  · have hNegEventually : ∀ᶠ lam : ℝ in 𝓝[Ioc (-εFam) 0] lam₀, lam < 0 :=
      (eventually_lt_nhds hLam₀Neg).filter_mono nhdsWithin_le_nhds
    have hNegWithin : Tendsto (fun lam : ℝ => -lam) (𝓝[Ioc (-εFam) 0] lam₀)
        (𝓝[Ioo 0 εFam] (-lam₀)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hNeg, ?_⟩
      filter_upwards [self_mem_nhdsWithin, hNegEventually] with lam hLam hLamNeg
      exact ⟨neg_pos.mpr hLamNeg, neg_lt.mp hLam.1⟩
    have hε₀ : -lam₀ ∈ Ioo 0 εFam := ⟨neg_pos.mpr hLam₀Neg, neg_lt.mp hLam₀.1⟩
    apply ((hContinuity (-lam₀) hε₀).comp hNegWithin).congr'
    filter_upwards [hNegEventually] with lam hLamNeg
    simp only [Function.comp_apply, hFamilyNeg lam hLamNeg, hFamilyNeg lam₀ hLam₀Neg]
  · obtain ⟨C, hC, hBound⟩ := hJets
    have hRate : Tendsto (fun lam : ℝ => C * -lam) (𝓝[Ioc (-εFam) 0] 0) (𝓝 0) := by
      simpa only [neg_zero, mul_zero] using tendsto_const_nhds.mul hNeg
    refine squeeze_zero' (Eventually.of_forall fun _ => YClass.ckNorm_nonneg) ?_ hRate
    filter_upwards [self_mem_nhdsWithin] with lam hLam
    apply bn16_ckNorm_bound (neg_nonneg.mpr hLam.2) hC.le hRadius
      ((hSmooth lam hLam).of_le (by norm_num)) ((hSmooth 0 hLam₀).of_le (by norm_num))
    intro i hi ρ hρ
    rcases lt_or_eq_of_le hLam.2 with hLamNeg | rfl
    · rw [hFamilyNeg lam hLamNeg, hFamilyZero]
      exact hBound (-lam) ⟨neg_pos.mpr hLamNeg, neg_lt.mp hLam.1⟩ i hi ρ hρ
    · simp

end CriticalCollapse.Cond
