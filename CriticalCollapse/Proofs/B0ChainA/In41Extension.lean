module

public import CriticalCollapse.Proofs.B0ChainA.ConsumedIn41
public import CriticalCollapse.Proofs.B0ChainA.RegularExtension
public import CriticalCollapse.Proofs.B0ChainA.StationaryRows
public import CriticalCollapse.Proofs.Mono.Monotone

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0x287 Elem
open scoped ContDiff

/-- Graph nodes B0-REG41 and B0-HYP51 (BRANCH-ZERO L.114-144,
L.216-220, L.300-359): the full named IN41 source conclusion selects ONE
regular extension solving all five equations on RII union C0minus and supplies
its actual cone radius lower bound |u|/2. The bound is proved by physical
C-gluing, the landed monotonicity theorem, the exact chart identity and the
one-sided limit; it is not an added cone hypothesis or a bootstrap assumption.
All IN31/IN41 clauses are retained verbatim from the physical gluing export. -/
theorem b0In41_regularExtension_of_inputs (n : ℕ) (hn : 4 ≤ n)
    (Λ C_I : ℝ) (hΛ : Λ < 0) (hC : 0 < C_I)
    (uIn : ℝ) (huIn : uIn < 0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1)
    (ΩI rI φI ΩII rII φII ΩV rV φV : ℝ × ℝ → ℝ)
    (hB0In31 : let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI ΩI rI φI) ∧
      ContDiffOn ℝ ∞ ΩI RI ∧ ContDiffOn ℝ ∞ rI RI ∧ ContDiffOn ℝ ∞ φI RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) ΩI rI φI ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI rI p = -(1/2) ∧
        hawkingMass Λ RI ΩI rI p = 0))
    (hB0In41 : let RI := B0.regionI n Λ uIn;
      let R := B0.regionII n Λ uIn;
      let RV := toUV n '' R;
      let q := b0c n ^ 2;
      let N : ℝ := n;
      let l : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p);
      let dU := partialU RV;
      let dV := partialV RV;
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n));
      let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
      let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φII,fun p => Real.log (ΩII p),rII];
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (rI (uCurve (b0c n) Λ v,v)) *
          partialV RI φI (uCurve (b0c n) Λ v,v) /
          partialV RI rI (uCurve (b0c n) Λ v,v);
      let φC : ℝ → ℝ := fun u => φI (u,b0vC n Λ u);
      let φa := phiA (b0c n) Λ θC φC;
      let ψ : ℝ × ℝ → ℝ := fun p => φV p - φa (p.1,-|p.2|^(2*n));
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R ΩII rII φII) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RV ΩV rV φV) ∧
      (∀ p ∈ R,
        ΩV (toUV n p) = 2*N* |b0Vchart n p.2|^(2*N-1)*ΩII p ∧
        rV (toUV n p) = rII p ∧ φV (toUV n p) = φII p) ∧
      (∀ i, ∀ u ∈ Ico uIn 0,
        X1 i (u,b0vC n Λ u) = X2 i (u,b0vC n Λ u) ∧
        partialU RI (X1 i) (u,b0vC n Λ u) = partialU R (X2 i) (u,b0vC n Λ u) ∧
        partialV RI (X1 i) (u,b0vC n Λ u) = partialV R (X2 i) (u,b0vC n Λ u)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j φV) ∧
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j l)) ∧
      (∀ p ∈ RV,
        C_I⁻¹* |p.1| ≤ rV p ∧ rV p ≤ C_I* |p.1| ∧
        C_I⁻¹*(|p.1|^(q+2)+|p.2|^(2*N-1)) ≤ dV rV p ∧
        dV rV p ≤ C_I*(|p.1|^(q+2)+|p.2|^(2*N-1)) ∧
        C_I⁻¹* |p.1|^q ≤ ΩV p ∧ ΩV p ≤ C_I* |p.1|^q ∧
        |dU φV p-b0c n/(|p.1|)| ≤ C_I* |p.1|^(1-b0alpha n) ∧
        |dU l p| ≤ C_I* |p.1|^(-1 : ℝ) ∧
        |rV p - -p.1/2| ≤ C_I* |p.1|^(q+2) ∧
        |dU rV p+1/2| ≤ C_I* |p.1|^2 ∧
        |dU (dU rV) p| ≤ C_I* |p.1| ∧
        |dU (dU (dV rV)) p| ≤ C_I* |p.1|^q ∧
        |dV φV p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φV) p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ C_I * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV rV) p| ≤ C_I * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C_I * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ C_I * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ C_I * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ C_I * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV rV))) p| ≤ C_I * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3))) ∧
      (∀ p ∈ R,
        |partialV R rII p - dvRA (b0c n) Λ p| ≤
          C_I*(|dvRA (b0c n) Λ p| * |p.1|^(2-b0alpha n))) ∧
      (∀ p ∈ R,
        |φa p-(-b0c n*Real.log (-p.1)+2*b0c n*Real.log 2)| ≤
          C_I* |p.1|^(2-b0alpha n)) ∧
      EqOn φa φII (B0.curveC n Λ uIn) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n (b0c n) Λ uIn p.1 p.2;
        let ψV := partialV E ψ;
        (∫ W in b0VC n Λ p.1..p.2, ψV (p.1,W)^2) +
          (∫ u in p.1..uC p.2, ∫ W in b0VC n Λ u..p.2,
            |u|⁻¹*ψV (u,W)^2) ≤
          |p.1|^(2+(4*N-1)/(8*N^2)))) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn r rV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn φ φV (toUV n '' B0.regionII n Λ uIn) ∧
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ω r φ ∧
      B0.Hyp51.ConeInputs n Λ uIn r (fun p => Real.log (Ω p)) φ ∧
      ∀ u ∈ Ico uIn 0, |u|/2 ≤ r (u,0) := by
  obtain ⟨Ωg,rg,φg,_,heG,hsG,hcG,hgG,_⟩ :=
    b0Sol_glue_across_C_of_inputs n hn Λ C_I hΛ hC uIn huIn hP1
      ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41
  dsimp only at hB0In41
  obtain ⟨_,hsV,hchart,_,hSix,hrows,_⟩ := hB0In41
  have hInputs : Reg41Inputs n Λ uIn ΩV rV φV :=
    in41_regularityInputs_fromSourceBounds hn hΛ hC hsV hSix
      (fun p hp => (hrows p hp).1)
  obtain ⟨Ω,r,φ,heO,heR,heP,hs,hCone⟩ := b0Reg41_full_solution hn hΛ huIn hInputs
  have hsG3 := hsG 3 (by norm_num)
  have hMono := B0.b0Mono hΛ (hsG3.2.2.2.1.of_le (by norm_num))
    hsG3.2.2.2.2.2.1
    (fun p hp => (hsG3.2.2.2.2.2.2 p hp).2.1)
    (fun u hu => (hgG u hu).1)
    (fun u hu => (hcG.2 (u,u) ⟨hu.1,le_rfl,hu.2⟩ rfl).1)
  refine ⟨Ω,r,φ,heO,heR,heP,hs,hCone,?_⟩
  intro u hu
  have hVC : b0VC n Λ u < 0 := b0Vchart_neg (b0vC_neg n hΛ hu.2)
  have hEventually : ∀ᶠ V in 𝓝[<] 0, V ∈ Ioo (b0VC n Λ u) 0 := by
    filter_upwards [(eventually_gt_nhds hVC).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with V hV hV0
    exact ⟨hV,hV0⟩
  have hbound : ∀ᶠ V in 𝓝[<] 0, (b0vOfV n V-u)/2 ≤ r (u,V) := by
    filter_upwards [hEventually] with V hV
    have hpII : (u,b0vOfV n V) ∈ B0.regionII n Λ uIn := by
      refine ⟨hu.1,hu.2,?_,b0vOfV_neg hV.2⟩
      apply (b0Vchart_le_iff (by omega : 1 ≤ n)
        (b0vC_neg n hΛ hu.2) (b0vOfV_neg hV.2)).mp
      rw [b0Vchart_b0vOfV (by omega : 1 ≤ n) hV.2]
      exact hV.1.le
    have hchartP : toUV n (u,b0vOfV n V) = (u,V) := by
      simp only [toUV,b0Vchart_b0vOfV (by omega : 1 ≤ n) hV.2]
    have hpV : (u,V) ∈ toUV n '' B0.regionII n Λ uIn := by
      rw [← hchartP]
      exact mem_image_of_mem _ hpII
    have hpD : (u,b0vOfV n V) ∈ b0D uIn := by
      rw [← regionI_union_regionII hΛ (glue_curve_gap hΛ huIn hP1)]
      exact Or.inr hpII
    have hh := (hMono (u,b0vOfV n V) hpD).2.2
    rw [heG.2.1 hpII,← (hchart (u,b0vOfV n V) hpII).2.1,hchartP] at hh
    exact hh.trans_eq (heR hpV).symm
  have htR := hyp51_slice_tendsto (by omega : 1 ≤ n) hΛ hu hs.2.2.2.1.continuousOn
  have htA : Tendsto (fun V : ℝ => |V|) (𝓝[<] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow := htA.rpow_const_nhds_zero (by linarith : 0 < 2*(n : ℝ))
  have htV : Tendsto (b0vOfV n) (𝓝[<] 0) (𝓝 0) := by
    change Tendsto (fun V : ℝ => -(|V|^(2*(n : ℝ)))) (𝓝[<] 0) (𝓝 0)
    simpa only [neg_zero] using hpow.neg
  have hh := le_of_tendsto_of_tendsto ((htV.sub_const u).div_const 2) htR hbound
  simpa only [zero_sub,abs_of_neg hu.2] using hh

end CriticalCollapse.B0ChainA
