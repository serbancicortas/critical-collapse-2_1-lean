module

public import CriticalCollapse.Proofs.B0ChainA.SelectedHyp51
public import CriticalCollapse.Proofs.B0ChainA.JetProducers
public import CriticalCollapse.Proofs.B0ChainC.SelectedSolution

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainC

open Set Filter Topology B0 B0x287 B0.Hyp51 Elem B0ChainA
open scoped ContDiff

/-- Graph node B0-SOL / B0-EXTPOS (386-404):
produce HYP51 internally for the selected background and preserve all three
exterior field identities through SOL. The ENTIRE IN31, IN41 and IN51
contracts are displayed directly; no new derivative or matching input is added. -/
theorem b0Sol_withAgreements_of_full_in41_in51 (n : ℕ) (hn : 4 ≤ n)
    (Λ C_I C_E : ℝ) (hΛ : Λ < 0) (hC : 0 < C_I)
    : ∃ U > 0, ∀ (uIn : ℝ) (_huIn : uIn < 0), |uIn| ≤ U →
    ∀ (_hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1),
    ∀ (V0 : ℝ) (_hV0 : 0 < V0),
    ∀ ΩI rI φI ΩII rII φII ΩV rV φV : ℝ × ℝ → ℝ,
    ∀ (_hB0In31 : let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI ΩI rI φI) ∧
      ContDiffOn ℝ ∞ ΩI RI ∧ ContDiffOn ℝ ∞ rI RI ∧ ContDiffOn ℝ ∞ φI RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) ΩI rI φI ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI rI p = -(1/2) ∧
        hawkingMass Λ RI ΩI rI p = 0)),
    ∀ (_hB0In41 : let RI := B0.regionI n Λ uIn;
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
          |p.1|^(2+(4*N-1)/(8*N^2)))),
    ∃ Ωb rb φb : ℝ × ℝ → ℝ,
      (EqOn Ωb ΩV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn rb rV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn φb φV (toUV n '' B0.regionII n Λ uIn)) ∧
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ωb rb φb ∧
      ∀ (ΩE rE φE : ℝ × ℝ → ℝ),
      ∀ (_hB0In51 :
      let c := b0c n
      let α := b0alpha n
      let Dplus := Ico uIn 0 ×ˢ Icc 0 V0
      IsDoubleNullSolution 3 Λ Dplus ΩE rE φE ∧
      -- E1-prime: order-zero agreement; all transverse jets are proved below.
      (∀ u ∈ Set.Ico uIn 0,
        ΩE (u, 0) = Ωb (u, 0) ∧ rE (u, 0) = rb (u, 0) ∧ φE (u, 0) = φb (u, 0)) ∧
      -- (E3) quantitative estimates `(phi on C0-)`–`(Omega on C0-)` on R_Ext (L.1849)
      (∀ p ∈ Dplus,
        C_E⁻¹ * |Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C_E * |Real.log (-p.1)| ∧
        C_E⁻¹ * |p.1|⁻¹ ≤ |partialU Dplus φE p| ∧ |partialU Dplus φE p| ≤ C_E * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j] φE) p| ≤ C_E * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j - 1] (partialU Dplus (partialV Dplus φE))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
        |rE p - -p.1 / 2| ≤ C_E * |p.1| ^ (c ^ 2 + 2) ∧
        |partialU Dplus rE p + 1 / 2| ≤ C_E * |p.1| ^ (c ^ 2 + 1) ∧
        |partialV Dplus rE p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
          C_E * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
        (∀ i : ℕ, i ≤ 3 + 1 →
          |((partialV Dplus)^[i] rE) p| ≤ C_E * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
        |partialU Dplus rE p| ≤ C_E ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
          |((partialV Dplus)^[i - 1] (partialU Dplus (partialV Dplus rE))) p| ≤
            C_E * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
        C_E⁻¹ * |p.1| ^ (c ^ 2) ≤ ΩE p ∧ ΩE p ≤ C_E * |p.1| ^ (c ^ 2) ∧
        |partialU Dplus ΩE p| ≤ C_E * |p.1| ^ (c ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j] (fun p => Real.log (ΩE p))) p| ≤ C_E * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV Dplus)^[j - 1] (partialU Dplus (partialV Dplus (fun p => Real.log (ΩE p))))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) ),
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω ΩV (toUV n '' B0.regionII n Λ uIn) ∧
       EqOn r rV (toUV n '' B0.regionII n Λ uIn) ∧
       EqOn φ φV (toUV n '' B0.regionII n Λ uIn)) ∧
      (EqOn (fun p => r (toUV n p)) rI (B0.regionI n Λ uIn) ∧
       EqOn (fun p => φ (toUV n p)) φI (B0.regionI n Λ uIn)) ∧
      (EqOn Ω ΩE (Ico uIn 0 ×ˢ Icc 0 V0) ∧
        EqOn r rE (Ico uIn 0 ×ˢ Icc 0 V0) ∧
        EqOn φ φE (Ico uIn 0 ×ˢ Icc 0 V0)) ∧
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2 := by
  obtain ⟨U,hU,CH,hCH,hSelected⟩ := b0Hyp51_on_selected_extension n hn Λ C_I hΛ hC
  refine ⟨U,hU,?_⟩
  intro uIn huIn hsmall hP1 V0 hV0 ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41
  obtain ⟨Ωb,rb,φb,he,hs,hConsumer⟩ :=
    b0Sol_withAgreements_from_full_predecessors n hn Λ C_I C_E CH hΛ hC uIn huIn hP1 V0 hV0
      ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41
  have hRows := hSelected uIn huIn hsmall hP1
    ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41 Ωb rb φb he hs
  refine ⟨Ωb,rb,φb,he,hs,?_⟩
  intro ΩE rE φE hB0In51
  exact hConsumer ΩE rE φE hB0In51 hRows

end CriticalCollapse.B0ChainC
