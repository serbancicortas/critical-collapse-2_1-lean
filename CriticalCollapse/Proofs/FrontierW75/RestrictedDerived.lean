module

public import CriticalCollapse.Proofs.FrontierCut.RestrictBackground
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.B0ChainA.ConsumedIn41
public import CriticalCollapse.Proofs.B0ChainA.Regularity
public import CriticalCollapse.Proofs.B0ChainA.RegularExtension
public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.Hyp51Source
public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.JetUniversal
public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete
public import CriticalCollapse.Proofs.Mono.Monotone
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.B0ChainC.ConsequencesSource
public import CriticalCollapse.Proofs.CovRootA.SolutionClosure
public import CriticalCollapse.Proofs.CovRootA.SolRestriction
public import CriticalCollapse.Proofs.B0ChainB.Uniform

@[expose] public section

namespace CriticalCollapse.FrontierW75

open Set B0 B0x287 B0ChainB CovRootA DoubleNull Elem P51x289
open scoped ContDiff
set_option autoImplicit false

/-- Graph node COV-RESTRICT-DERIVED (COVERING L.112–117), restriction
of the standing background. The restricted extension, cone estimates
and transverse jets are on the same fields as the original background.
The within-domain derivatives in the remaining conclusions are those
of the new domains starting at the later cone. -/
theorem covRestrictDerived
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) (C_I C_H C_E : ℝ) (hCI : 0 < C_I) (hCE : 0 < C_E) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U > 0, ∀ (uIn V0 : ℝ), uIn < 0 → |uIn| ≤ U → 0 < V0 →
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ →
    ∀ ΩI rI φI ΩV rV φV : ℝ × ℝ → ℝ,
    (EqOn (paperLapse n Ω) ΩI (B0.regionI n Λ uIn) ∧
      EqOn (fun p => r (toUV n p)) rI (B0.regionI n Λ uIn) ∧
      EqOn (fun p => φ (toUV n p)) φI (B0.regionI n Λ uIn)) →
    (EqOn Ω ΩV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn r rV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn φ φV (toUV n '' B0.regionII n Λ uIn)) →
    (let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI ΩI rI φI) ∧
      ContDiffOn ℝ ∞ ΩI RI ∧ ContDiffOn ℝ ∞ rI RI ∧ ContDiffOn ℝ ∞ φI RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) ΩI rI φI ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI rI p = -(1/2) ∧
        hawkingMass Λ RI ΩI rI p = 0)) →
    (let RI := B0.regionI n Λ uIn;
      let R := B0.regionII n Λ uIn;
      let RV := toUV n '' R;
      let q := b0c n ^ 2;
      let N : ℝ := n;
      let l : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p);
      let dU := partialU RV;
      let dV := partialV RV;
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n));
      let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
      let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (rI (uCurve (b0c n) Λ v,v)) *
          partialV RI φI (uCurve (b0c n) Λ v,v) /
          partialV RI rI (uCurve (b0c n) Λ v,v);
      let φC : ℝ → ℝ := fun u => φI (u,b0vC n Λ u);
      let φa := phiA (b0c n) Λ θC φC;
      let ψ : ℝ × ℝ → ℝ := fun p => φV p - φa (p.1,-|p.2|^(2*n));
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R ΩI rI φI) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RV ΩV rV φV) ∧
      (∀ p ∈ R,
        ΩV (toUV n p) = 2*N* |b0Vchart n p.2|^(2*N-1)*ΩI p ∧
        rV (toUV n p) = rI p ∧ φV (toUV n p) = φI p) ∧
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
        |partialV R rI p - dvRA (b0c n) Λ p| ≤
          C_I*(|dvRA (b0c n) Λ p| * |p.1|^(2-b0alpha n))) ∧
      (∀ p ∈ R,
        |φa p-(-b0c n*Real.log (-p.1)+2*b0c n*Real.log 2)| ≤
          C_I* |p.1|^(2-b0alpha n)) ∧
      EqOn φa φI (B0.curveC n Λ uIn) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n (b0c n) Λ uIn p.1 p.2;
        let ψV := partialV E ψ;
        (∫ W in b0VC n Λ p.1..p.2, ψV (p.1,W)^2) +
          (∫ u in p.1..uC p.2, ∫ W in b0VC n Λ u..p.2,
            |u|⁻¹*ψV (u,W)^2) ≤
          |p.1|^(2+(4*N-1)/(8*N^2)))) →
    ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
    B.domain = toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn →
    EqOn Ω B.lapse B.domain → EqOn r B.radius B.domain → EqOn φ B.scalar B.domain →
    (∀ p ∈ regionExt uIn V0,
      |partialV (regionExt uIn V0) r p - κ/2 * |p.1|^(b0c n^2+2)| ≤
        C_E * (|κ/2 * |p.1|^(b0c n^2+2)| * |p.1|^(2-b0alpha n))) →
    ∀ u1 ∈ Ioo uIn 0,
    let R := toUV n '' B0.regionII n Λ u1
    let Q := R ∪ coneC0minus u1
    let E := regionExt u1 V0
    (Reg41WordExtensions R (coneC0minus u1) 3 φ ∧
      Reg41WordExtensions R (coneC0minus u1) 3 (fun p => Real.log (Ω p)) ∧
      Reg41WordExtensions R (coneC0minus u1) 4 r ∧
      (∀ uEnd : ℝ, uEnd < 0 → ∀ V1 ∈ Ioo (b0VC n Λ uEnd) 0,
        ContDiffOn ℝ 3 φ (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 4 r (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 Ω (Icc u1 uEnd ×ˢ Icc V1 0))) ∧
    (∃ B₁ : ExteriorBackground 3 n Λ κ C_H u1,
      B₁.domain = Q ∧ B₁.lapse = B.lapse ∧ B₁.radius = B.radius ∧ B₁.scalar = B.scalar ∧
      EqOn Ω B₁.lapse Q ∧ EqOn r B₁.radius Q ∧ EqOn φ B₁.scalar Q) ∧
    (∀ u ∈ Ico u1 0,
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (partialV E)^[j] φ (u,0) = (partialV Q)^[j] φ (u,0) ∧
        (partialV E)^[j] (fun p => Real.log (Ω p)) (u,0) =
          (partialV Q)^[j] (fun p => Real.log (Ω p)) (u,0)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 4 → (partialV E)^[i] r (u,0) = (partialV Q)^[i] r (u,0)) ∧
    FrontierBP.IsB0Solution n Λ u1 V0 Ω r φ ∧
    (∀ p ∈ b0D u1,
      partialV (b0D u1) (fun q => r (toUV n q)) p =
        1/2 + (|Λ|/2) * ∫ u' in p.1..p.2, paperLapse n Ω (u',p.2) * r (toUV n (u',p.2)) ∧
      1/2 ≤ partialV (b0D u1) (fun q => r (toUV n q)) p ∧ (p.2-p.1)/2 ≤ r (toUV n p)) ∧
    (∀ p ∈ E,
      κ/4 * |p.1|^(b0c n^2+2) ≤ partialV E r p ∧ 0 < κ/4 * |p.1|^(b0c n^2+2)) ∧
    ((∀ p ∈ b0P n u1 V0 \ B0x287.gammaP n u1, 0 < r p) ∧
      ∀ p ∈ E, r (p.1,0) ≤ r p ∧ |p.1|/2 ≤ r (p.1,0) ∧ 0 < |p.1|/2) ∧
    ContDiffOn ℝ ∞ (paperLapse n Ω) (b0D u1) ∧
    ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D u1) ∧
    ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (b0D u1) := by
  intro κ
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  let UP := b0K n Λ ^ (-(1 / (b0c n^2+1)))
  let UE := min (1/2) ((κ/(4*(C_E*(κ/2))))^(1/(2-b0alpha n)))
  have hUP : 0 < UP := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  have hUE : 0 < UE := b0Extpos_threshold_pos n κ C_E hκ hCE
  let w := b0c n^2+1
  let UG := (1/(2*b0K n Λ))^(1/w)
  have hK := b0K_pos n hΛ
  have hw : 0 < w := by dsimp [w]; positivity
  have hUG : 0 < UG := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min (UP/2) (min UE UG),lt_min (half_pos hUP) (lt_min hUE hUG),?_⟩
  intro uIn V0 huIn huSmall hV0 Ω r φ hGlobal ΩI rI φI ΩV rV φV hI hII h31 h41
    B hDom hΩ hr hφ hH7 u1 hu1 R Q E
  have hShapeIn : |uIn| < UP := (huSmall.trans (min_le_left _ _)).trans_lt (half_lt_self hUP)
  have hP1 : b0K n Λ * |uIn|^w < 1 := by
    have hUGpower : UG^w = 1/(2*b0K n Λ) := by
      have hBase : 0 ≤ 1/(2*b0K n Λ) := by positivity
      simpa only [UG, one_div] using Real.rpow_inv_rpow hBase hw.ne'
    have hSmallUG := huSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hEstimate := Real.rpow_le_rpow (abs_nonneg uIn) hSmallUG hw.le
    rw [hUGpower] at hEstimate
    have hHalf : b0K n Λ * (1/(2*b0K n Λ)) = 1/2 := by field_simp
    have h := mul_le_mul_of_nonneg_left hEstimate hK.le
    rw [hHalf] at h
    exact h.trans_lt (by norm_num)
  obtain ⟨Ωp,rp,φp,hGlueI,hGlueII,hPaper,hCenter,hCenterMass,_⟩ :=
    B0ChainA.b0Sol_glue_across_C_of_inputs n hn Λ C_I hΛ hCI uIn huIn hP1
      ΩI rI φI ΩI rI φI ΩV rV φV h31 h41
  have hpEq : B0.regionI n Λ uIn ∪ B0.regionII n Λ uIn = b0D uIn :=
    regionI_union_regionII hΛ ((b0Par_P1 n hn hΛ huIn).2 hShapeIn)
  have hSame : EqOn (paperLapse n Ω) Ωp (b0D uIn) ∧
      EqOn (fun p => r (toUV n p)) rp (b0D uIn) ∧ EqOn (fun p => φ (toUV n p)) φp (b0D uIn) := by
    have hIIchart (p : ℝ × ℝ) (hp : p ∈ B0.regionII n Λ uIn) :
        paperLapse n Ω p = ΩI p ∧ r (toUV n p) = rI p ∧ φ (toUV n p) = φI p := by
      have hpD : p ∈ b0D uIn := hpEq ▸ Or.inr hp
      have hpV := mem_image_of_mem (toUV n) hp
      obtain ⟨hO,hR,hφ'⟩ := h41.2.2.1 p hp
      refine ⟨?_,(hII.2.1 hpV).trans hR,(hII.2.2 hpV).trans hφ'⟩
      unfold paperLapse
      rw [hII.1 hpV,hO]
      exact mul_div_cancel_left₀ _ (centreChartJacobian hn hpD.2.2).1.ne'
    refine ⟨?_,?_,?_⟩ <;> intro p hp <;> rw [← hpEq] at hp <;> rcases hp with hp | hp
    · exact (hI.1 hp).trans (hGlueI.1 hp).symm
    · exact (hIIchart p hp).1.trans (hGlueII.1 hp).symm
    · exact (hI.2.1 hp).trans (hGlueI.2.1 hp).symm
    · exact (hIIchart p hp).2.1.trans (hGlueII.2.1 hp).symm
    · exact (hI.2.2 hp).trans (hGlueI.2.2 hp).symm
    · exact (hIIchart p hp).2.2.trans (hGlueII.2.2 hp).symm
  have hSol : FrontierBP.IsB0Solution n Λ uIn V0 Ω r φ := by
    refine ⟨hGlobal,?_,?_⟩
    · intro k
      have h := hPaper (max k 2) (le_max_right _ _)
      have hle : (k : ℕ∞ω) ≤ (max k 2 : ℕ) := by exact_mod_cast le_max_left k 2
      exact ⟨(h.2.2.1.of_le hle).congr hSame.1,
        (h.2.2.2.1.of_le (by exact_mod_cast (show k ≤ max k 2 + 1 by omega))).congr hSame.2.1,
        (h.2.2.2.2.1.of_le hle).congr hSame.2.2⟩
    · intro u hu
      let Γ := fun t => (t,b0VGamma n t)
      let J := 2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)
      let d := deriv (b0VGamma n) u
      have ht : (u,u) ∈ b0D uIn := ⟨hu.1,le_rfl,hu.2⟩
      have hΓ : MapsTo Γ (Ico uIn 0) (b0P n uIn V0) := fun _ ht =>
        ⟨ht.1,ht.2,le_rfl,(b0Vchart_neg ht.2).le.trans hV0.le⟩
      have hzero (t : ℝ) (ht : t ∈ Ico uIn 0) : r (Γ t) = 0 :=
        (hSame.2.1 (show (t,t) ∈ b0D uIn from ⟨ht.1,le_rfl,ht.2⟩)).trans
          (hCenterMass t ht).1
      obtain ⟨hJ,hfd,hJd⟩ := centreChartJacobian hn hu.2
      have hTrace := hCenter.2 _ ht rfl
      have hΩJ : Ω (Γ u) = J := by
        have he : Ω (Γ u)/J = 1 := (hSame.1 ht).trans hTrace.2.2.2.2.1
        exact (div_eq_iff hJ.ne').mp he |>.trans (one_mul _)
      have hV := (paperChart_solutionAndPartialV hn huIn hV0 hGlobal).2 _ ht
      have hVnorm : partialV (b0P n uIn V0) r (Γ u)/J = 1/2 :=
        hV.symm.trans ((Calc.partialV_congr hSame.2.1 ht).trans hTrace.1)
      have hJne : J ≠ 0 := hJ.ne'
      have hVeq : partialV (b0P n uIn V0) r (Γ u) = (1/2)*J :=
        (div_eq_iff hJne).mp hVnorm
      have hCurve : HasDerivWithinAt Γ ((1 : ℝ),d) (Ico uIn 0) u :=
        (hasDerivWithinAt_id u _).prodMk hfd.hasDerivWithinAt
      have hd := (hGlobal.2.2.2.1.differentiableOn (by norm_num) _ (hΓ hu)).hasFDerivWithinAt
      have hComp := hd.comp_hasDerivWithinAt u hCurve hΓ
      have hConst : HasDerivWithinAt (fun t => r (Γ t)) 0 (Ico uIn 0) u :=
        (hasDerivWithinAt_const u _ (0:ℝ)).congr hzero (hzero u hu)
      have hSum := (uniqueDiffOn_Ico uIn 0 u hu).eq_deriv _ hComp hConst
      have hLin : fderivWithin ℝ r (b0P n uIn V0) (Γ u) (1,d) =
          partialU (b0P n uIn V0) r (Γ u) + d * partialV (b0P n uIn V0) r (Γ u) := by
        rw [show ((1:ℝ),d) = (1,0) + d • ((0:ℝ),1) by ext <;> simp]
        simp only [map_add,map_smul,smul_eq_mul,partialU,partialV]
      rw [hLin,hVeq] at hSum
      have hUeq : partialU (b0P n uIn V0) r (Γ u) = -(1/2) := by
        change J*d = 1 at hJd
        nlinarith only [hSum,hJd]
      have hMass : hawkingMass Λ (b0P n uIn V0) Ω r (Γ u) = 0 := by
        unfold hawkingMass
        rw [hzero u hu,hUeq,hVeq,hΩJ]
        field_simp [hJne]; ring
      exact ⟨hzero u hu,hMass,(hSame.2.2 ht).trans hTrace.2.1,hVnorm⟩
  have hu1Abs : |u1| ≤ |uIn| := by
    rw [abs_of_neg hu1.2, abs_of_neg huIn]
    exact neg_le_neg hu1.1.le
  have hShape : |u1| < UP :=
    (hu1Abs.trans (huSmall.trans (min_le_left _ _))).trans_lt (half_lt_self hUP)
  have hSol₁ : FrontierBP.IsB0Solution n Λ u1 V0 Ω r φ :=
    covRestrictDerived_sol_of_inputs hn ⟨hu1.1.le,hu1.2⟩ hV0 hSol
  have hReg := covRestrictDerived_reg41_fromSolution hn hΛ hu1.2 hV0 hShape hSol₁.1
  have hJet := covRestrictDerived_jet_fromSolution hn hΛ hu1.2 hV0 hShape hSol₁.1
  have hMono := b0Mono_fromSolution_of_inputs hn hΛ hu1.2 hV0 hSol₁
  have hEsub : E ⊆ regionExt uIn V0 := fun _ hp => ⟨hu1.1.le.trans hp.1,hp.2⟩
  have hEP : regionExt uIn V0 ⊆ b0P n uIn V0 := fun _ hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hExt : ∀ p ∈ E, κ/4*|p.1|^(b0c n^2+2) ≤ partialV E r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2) := by
    intro p hp
    rw [Model2.partialV_subset hEsub (uniqueDiffOn_regionExt hV0) hp
      ((hSol.1.2.2.2.1.mono hEP).differentiableOn (by norm_num) p (hEsub hp))]
    have hpAbs : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hp.2.1,abs_of_neg huIn]
      exact neg_le_neg (hEsub hp).1
    have hβ := (b0Par_two_sub_alpha n hn).2.1
    have hErr := b0Extpos_threshold hκ (mul_pos hCE (half_pos hκ)) hβ (abs_nonneg p.1)
      (hpAbs.trans (huSmall.trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_right _ _)))))
    have hw : 0 < |p.1|^(b0c n^2+2) :=
      Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _
    have hh := hH7 p (hEsub hp)
    rw [abs_of_pos (mul_pos (half_pos hκ) hw)] at hh
    have hMul := mul_le_mul_of_nonneg_right hErr hw.le
    have hReorder : C_E * (κ/2 * |p.1|^(b0c n^2+2) * |p.1|^(2-b0alpha n)) =
        (C_E*(κ/2) * |p.1|^(2-b0alpha n)) * |p.1|^(b0c n^2+2) := by ring
    rw [hReorder] at hh
    refine ⟨?_,mul_pos (by positivity) hw⟩
    linarith [(abs_le.mp hh).1]
  have hPos := b0Rpos_of_inputs hV0 hSol₁ hMono hExt hn
  have hQsub : Q ⊆ B.domain := by
    rw [hDom]
    exact union_subset_union (image_mono (regionII_restrict hu1.1.le ▸ inter_subset_left))
      (coneC0minus_restrict hu1.1.le ▸ inter_subset_left)
  obtain ⟨B₁,hDom₁,hΩ₁,hr₁,hφ₁⟩ := FrontierCut.covRestrictCone hn hΛ
    (show u1 ∈ Ico uIn 0 from ⟨hu1.1.le,hu1.2⟩) B hDom
  have hRectSame : ∀ uEnd : ℝ, uEnd < 0 → ∀ V1 ∈ Ioo (b0VC n Λ uEnd) 0,
        ContDiffOn ℝ 3 φ (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 4 r (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 Ω (Icc u1 uEnd ×ˢ Icc V1 0) := by
    intro uEnd huEnd V1 hV1
    have hRectP : Icc u1 uEnd ×ˢ Icc V1 0 ⊆ b0P n u1 V0 := by
      have hP1 := (b0Par_P1 n hn hΛ hu1.2).2 hShape
      intro p hp
      rcases lt_or_eq_of_le hp.2.2 with hneg | hzero
      · have hR := product_subset_regionII (by omega : 1 ≤ n) hΛ huEnd hV1
          (show p ∈ Icc u1 uEnd ×ˢ Ico V1 0 from ⟨hp.1,hp.2.1,hneg⟩)
        rw [← regions_union_eq_P (by omega) hΛ hP1 hV0]
        exact Or.inl (image_mono subset_union_right hR)
      · exact ⟨hp.1.1,hp.1.2.trans_lt huEnd,
          hzero ▸ (b0Vchart_neg (hp.1.2.trans_lt huEnd)).le,hzero ▸ hV0.le⟩
    exact ⟨hSol₁.1.2.2.2.2.1.mono hRectP,
      (hSol₁.1.2.2.1.log fun p hp => (hSol₁.1.2.2.2.2.2.1 p hp).ne').mono hRectP,
      hSol₁.1.2.2.2.1.mono hRectP,hSol₁.1.2.2.1.mono hRectP⟩
  refine ⟨⟨hReg.1.1,hReg.1.2.1,hReg.1.2.2,hRectSame⟩,?_,
    fun u hu => (hJet u hu).2.2.2,hSol₁,hMono,hExt,hPos,?_⟩
  · exact ⟨B₁,hDom₁,hΩ₁,hr₁,hφ₁,hΩ₁.symm ▸ hΩ.mono hQsub,
      hr₁.symm ▸ hr.mono hQsub,hφ₁.symm ▸ hφ.mono hQsub⟩
  · exact ⟨contDiffOn_infty.mpr (fun k => (hSol₁.2.1 k).1),
      contDiffOn_infty.mpr (fun k => (hSol₁.2.1 k).2.1),
      contDiffOn_infty.mpr (fun k => (hSol₁.2.1 k).2.2)⟩

end CriticalCollapse.FrontierW75
