module

public import CriticalCollapse.Proofs.H4Glue.InitialFromSource
public import CriticalCollapse.Proofs.CovRootA.Chart

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set DoubleNull

/-- Graph node H4-RII, source chart calculus (BRANCH-ZERO L8,160–184):
first native partials are the barred partials with the actual Jacobian.
The chain rule is taken within the full source domain, including its centre. -/
theorem h4Rii_native_partials {n : ℕ} (hn : 4 ≤ n) {uin V0 : ℝ}
    (huin : uin < 0) (hV0 : 0 < V0) {f fuv : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (B0.b0P n uin V0))
    (heq : ∀ q ∈ B0.b0D uin, f (B0.toUV n q)=fuv q)
    {p : ℝ × ℝ} (hp : p ∈ B0.b0D uin) :
    partialU (B0.b0D uin) fuv p = partialU (B0.b0P n uin V0) f (B0.toUV n p) ∧
    partialV (B0.b0D uin) fuv p = deriv (B0.b0VGamma n) p.2 *
      partialV (B0.b0P n uin V0) f (B0.toUV n p) := by
  have hmap : MapsTo (B0.toUV n) (B0.b0D uin) (B0.b0P n uin V0) := by
    intro q hq
    obtain ⟨hu0,hu,hVG,hV⟩ := (B0.toUV_image_b0D (show 1 ≤ n by omega) uin).subset
      (mem_image_of_mem _ hq)
    exact ⟨hu0,hu,hVG,hV.le.trans hV0.le⟩
  have hJac := CovRootA.centreChartJacobian hn hp.2.2
  have hg := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (hJac.2.1.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  have hh := (hf (B0.toUV n p) (hmap hp)).hasFDerivWithinAt.comp p
    hg.hasFDerivWithinAt hmap
  have hD := B0.uniqueDiffOn_b0D huin p hp
  have he := hh.fderivWithin hD
  have heq' : EqOn fuv (f ∘ B0.toUV n) (B0.b0D uin) := fun q hq => (heq q hq).symm
  refine ⟨?_,?_⟩
  · rw [partialU_congr heq' hp]
    unfold partialU
    rw [he]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply,smul_eq_mul]
    change fderivWithin ℝ f (B0.b0P n uin V0) (B0.toUV n p)
      (1,deriv (B0.b0VGamma n) p.2*0) = _
    rw [mul_zero]
  · rw [partialV_congr heq' hp]
    unfold partialV
    rw [he]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply,smul_eq_mul]
    change fderivWithin ℝ f (B0.b0P n uin V0) (B0.toUV n p)
      (0,deriv (B0.b0VGamma n) p.2*1) = _
    rw [mul_one]
    rw [show ((0,deriv (B0.b0VGamma n) p.2):ℝ × ℝ) =
      deriv (B0.b0VGamma n) p.2 • ((0,1):ℝ × ℝ) by simp,map_smul,smul_eq_mul]

/-- Graph node H4-RII, source normalization (BRANCH-ZERO L160–184):
the Hawking mass is unchanged by the actual native/barred chart.
All fields are the same source fields through the displayed chart identities. -/
theorem h4Rii_native_mass {n : ℕ} (hn : 4 ≤ n) {Λ uin V0 : ℝ}
    (huin : uin < 0) (hV0 : 0 < V0)
    {Ω r Ωuv ruv : ℝ × ℝ → ℝ}
    (hr : DifferentiableOn ℝ r (B0.b0P n uin V0))
    (hchart : ∀ q ∈ B0.b0D uin,
      r (B0.toUV n q)=ruv q ∧
      Ω (B0.toUV n q)=2*(n:ℝ)*|B0.b0Vchart n q.2|^(2*(n:ℝ)-1)*Ωuv q)
    {p : ℝ × ℝ} (hp : p ∈ B0.b0D uin) :
    hawkingMass Λ (B0.b0D uin) Ωuv ruv p =
      hawkingMass Λ (B0.b0P n uin V0) Ω r (B0.toUV n p) := by
  have he := h4Rii_native_partials hn huin hV0 hr (fun q hq => (hchart q hq).1) hp
  have hJac := CovRootA.centreChartJacobian hn hp.2.2
  dsimp only [hawkingMass]
  rw [he.1,he.2,(hchart p hp).2, (hchart p hp).1]
  have hJ : 2*(n:ℝ)*|B0.b0Vchart n p.2|^(2*(n:ℝ)-1) *
      deriv (B0.b0VGamma n) p.2 = 1 := hJac.2.2
  rw [mul_inv_rev]
  have hd : deriv (B0.b0VGamma n) p.2 =
      (2*(n:ℝ)*|B0.b0Vchart n p.2|^(2*(n:ℝ)-1))⁻¹ :=
    by
      have hne : (2*(n:ℝ)*|B0.b0Vchart n p.2|^(2*(n:ℝ)-1)) ≠ 0 := hJac.1.ne'
      apply mul_left_cancel₀ hne
      rw [hJ,mul_inv_cancel₀ hne]
  rw [hd]
  ring

end CriticalCollapse.H4Glue
