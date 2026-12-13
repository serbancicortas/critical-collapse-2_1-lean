module

public import CriticalCollapse.Proofs.BnChainA.FixedConeRegionI
public import CriticalCollapse.Proofs.BnChainA.ExteriorJacobianSource

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 Elem

/-- Graph node BNASM-C0, closed-cone chart transfer. The coordinate only needs its source within-interval derivative;
the native and original radius representations imply covariance of the
frozen partials, including both endpoints. -/
theorem bnasmC0_closed_cone_covariance_within {A B u : ℝ} (hAB : A < B)
    {D DN : Set (ℝ × ℝ)} {r rN : ℝ × ℝ → ℝ}
    {chart jacobian : ℝ → ℝ}
    (hcone : ∀ V ∈ Icc A B, (u,V) ∈ D)
    (hconeN : ∀ V ∈ Icc A B, (u,chart V) ∈ DN)
    (hr : ∀ V ∈ Icc A B, DifferentiableWithinAt ℝ r D (u,V))
    (hrN : ∀ V ∈ Icc A B, DifferentiableWithinAt ℝ rN DN (u,chart V))
    (hchart : ∀ V ∈ Icc A B,
      HasDerivWithinAt chart (jacobian V) (Icc A B) V)
    (hdata : ∀ V ∈ Icc A B, r (u,V)=rN (u,chart V)) :
    ∀ V ∈ Icc A B, partialV D r (u,V)=
      jacobian V*partialV DN rN (u,chart V) := by
  intro V hV
  have hp : HasDerivWithinAt (fun y => ((u,chart y) : ℝ × ℝ)) (0,jacobian V)
      (Icc A B) V :=
    (hasDerivWithinAt_const V (Icc A B) u).prodMk (hchart V hV)
  have hc := (hrN V hV).hasFDerivWithinAt.comp_hasDerivWithinAt V hp hconeN
  have he : fderivWithin ℝ rN DN (u,chart V) (0,jacobian V)=
      jacobian V*partialV DN rN (u,chart V) := by
    simpa [partialV] using
      (fderivWithin ℝ rN DN (u,chart V)).map_smul (jacobian V) ((0,1) : ℝ × ℝ)
  rw [he] at hc
  have hd := GammaCe.trace_hasDerivWithinAt hcone (hr V hV)
  exact (uniqueDiffOn_Icc hAB V hV).eq_deriv _ hd (hc.congr_of_mem hdata hV)

/-- Graph node BNASM-C0, actual exterior-chart application
. Construct the
actual integral coordinate with landed full B0-IN51 and BN-10(i), then
derive the exterior lower row in old V from two classical representations
of the same radius. The positive constant precedes epsilon and every
perturbed field; covariance and endpoint derivatives are proved internally.
The native lower row remains an analytic application input, not a named
fragment of the still-open exterior bootstrap. -/
theorem bnasmC0_exterior_from_landed_coordinate
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω r φ ∧
    ∃ εStar > 0, ∃ κ₁ > 0, ∃ κ₂ > 0,
    (∀ ε ∈ Ioo 0 εStar, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (bnTildeV n uIn V0 Ω r ε)
        (bnTildeJacobian n uIn V0 Ω r ε V) (Icc 0 V0) V ∧
      κ₁ ≤ derivWithin (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) V ∧
      derivWithin (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) V ≤ κ₂) ∧
    TendstoUniformlyOn
      (fun ε V => derivWithin (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) V)
      (fun _ => (4:ℝ)^(-(b0c n^2+2))) (𝓝[>] 0) (Icc 0 V0) ∧
    Tendsto (fun ε => bnTildeV n uIn V0 Ω r ε V0)
      (𝓝[>] 0) (𝓝 ((4:ℝ)^(-(b0c n^2+2))*V0)) ∧
    ∀ A₃ : ℝ, 0 < A₃ → ∃ cExt > 0,
    ∀ ε ∈ Ioo 0 εStar,
    let W := bnTildeV n uIn V0 Ω r ε
    let D := Icc uIn (uEps ε) ×ˢ Icc 0 V0
    let DN := (fun p : ℝ × ℝ => (p.1,W p.2)) '' D
    ∀ ΩE rE φE ΩN rN φN : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ D ΩE rE φE →
    IsDoubleNullSolution 3 Λ DN ΩN rN φN →
    (∀ p ∈ D, rN (p.1,W p.2)=rE p) →
    (∀ V ∈ Icc 0 V0,
      A₃⁻¹*|uIn|^(b0c n^2+2) ≤ partialV DN rN (uIn,W V)) →
    ∀ V ∈ Icc 0 V0, cExt ≤ partialV D rE (uIn,V) := by
  obtain ⟨U,Vstar,CI,CH,C,hU,hVstar,hCI,hCH,hC,source⟩ :=
    bn10i_from_landed_exterior n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVstar0
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,B,hD,eΩ,er,eφ,
    Ω,r,φ,hs,hzero,hrows,⟨cap,hcap,κ₁,hκ₁,κ₂,hκ₂,hbounds⟩,hlim,hend⟩ :=
    source uIn V0 hu huIn hV0 hVstar0
  have hExt : regionExt uIn V0=Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp only [regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
    tauto
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, uIn < uEps ε :=
    (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds huIn)
  obtain ⟨timeCap,hTimeCap,hTime⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  let εStar := min cap timeCap
  have hstar : 0 < εStar := lt_min hcap hTimeCap
  have hcap' {ε : ℝ} (hε : ε ∈ Ioo 0 εStar) : ε ∈ Ioo 0 cap :=
    ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  refine ⟨Ω,r,φ,by rwa [hExt],εStar,hstar,κ₁,hκ₁,κ₂,hκ₂,
    (fun ε hε => hbounds ε (hcap' hε)),hlim,hend,?_⟩
  intro A₃ hA₃
  let cN := A₃⁻¹*|uIn|^(b0c n^2+2)
  have hcN : 0 < cN := mul_pos (inv_pos.mpr hA₃)
    (Real.rpow_pos_of_pos (abs_pos.mpr huIn.ne) _)
  refine ⟨κ₁*cN,mul_pos hκ₁ hcN,?_⟩
  intro ε hε W D DN ΩE rE φE ΩN rN φN hsE hsN same lower
  have htime : uIn ≤ uEps ε :=
    (hTime ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩).le
  have hcone (V : ℝ) (hV : V ∈ Icc 0 V0) : (uIn,V) ∈ D :=
    ⟨⟨le_rfl,htime⟩,hV⟩
  have hconeN (V : ℝ) (hV : V ∈ Icc 0 V0) : (uIn,W V) ∈ DN :=
    ⟨(uIn,V),hcone V hV,rfl⟩
  have cov := bnasmC0_closed_cone_covariance_within hV0 hcone hconeN
    (fun V hV => hsE.2.2.2.1.differentiableOn (by norm_num) _ (hcone V hV))
    (fun V hV => hsN.2.2.2.1.differentiableOn (by norm_num) _ (hconeN V hV))
    (fun V hV => (hbounds ε (hcap' hε) V hV).1)
    (fun V hV => (same _ (hcone V hV)).symm)
  intro V hV
  have hd := hbounds ε (hcap' hε) V hV
  have hj : κ₁ ≤ bnTildeJacobian n uIn V0 Ω r ε V := by
    have hj' := hd.2.1
    rwa [hd.1.derivWithin (uniqueDiffOn_Icc hV0 V hV)] at hj'
  rw [cov V hV]
  exact mul_le_mul hj (lower V hV) hcN.le
    (hκ₁.le.trans hj)

end CriticalCollapse.BnChainA
