module

public import CriticalCollapse.Proofs.B0ChainA.Hyp51FromIn41
public import CriticalCollapse.Proofs.B0ChainA.Hyp51Congr

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0x287 B0.Hyp51 Elem
open scoped ContDiff

/-- Graph nodes B0-HYP51, B0-JET and B0-SOL (BRANCH-ZERO L.197-294):
the full IN41 source gives ALL H1-H13 on ANY same-field REG41 extension.
The independently selected witness is identified by continuity on the actual
cone; high jets then agree on their common frozen derivative domain. The
universal witness assertion is proved, not an assumed producer contract. -/
theorem b0Hyp51_on_selected_extension (n : ℕ) (hn : 4 ≤ n)
    (Λ C_I : ℝ) (hΛ : Λ < 0) (hC : 0 < C_I)
    : ∃ U > 0, ∃ CH > 0, ∀ (uIn : ℝ) (huIn : uIn < 0), |uIn| ≤ U →
    ∀ (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1),
    ∀ ΩI rI φI ΩII rII φII ΩV rV φV : ℝ × ℝ → ℝ,
    ∀ (hB0In31 : let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI ΩI rI φI) ∧
      ContDiffOn ℝ ∞ ΩI RI ∧ ContDiffOn ℝ ∞ rI RI ∧ ContDiffOn ℝ ∞ φI RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) ΩI rI φI ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI rI p = -(1/2) ∧
        hawkingMass Λ RI ΩI rI p = 0)),
    ∀ (hB0In41 : let RI := B0.regionI n Λ uIn;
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
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω ΩV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn r rV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn φ φV (toUV n '' B0.regionII n Λ uIn)) →
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ω r φ →
      let Dminus := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
      let c := b0c n
      let α := b0alpha n
      let lΩ : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
      (∀ u ∈ Set.Ico uIn 0,
          -- `phi on C0-` (L.1839)
          CH⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ CH * |Real.log (-u)| ∧
          CH⁻¹ * |u|⁻¹ ≤ |partialU Dminus φ (u, 0)| ∧
          |partialU Dminus φ (u, 0)| ≤ CH * |u|⁻¹ ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] φ) (u, 0)| ≤ CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus φ))) (u, 0)| ≤
              CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
          -- `r on C0-` (L.1840)
          |r (u, 0) - -u / 2| ≤ CH * |u| ^ (c ^ 2 + 2) ∧
          |partialU Dminus r (u, 0) + 1 / 2| ≤ CH * |u| ^ (c ^ 2 + 1) ∧
          |partialV Dminus r (u, 0) - (kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| ≤
            CH * (|(kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
          -- `der r on C0-` (L.1841)
          (∀ i : ℕ, i ≤ 3 + 1 →
            |((partialV Dminus)^[i] r) (u, 0)| ≤ CH * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
          |partialU Dminus r (u, 0)| ≤ CH ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
            |((partialV Dminus)^[i - 1] (partialU Dminus (partialV Dminus r))) (u, 0)| ≤
              CH * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          CH⁻¹ * |u| ^ (c ^ 2) ≤ Ω (u, 0) ∧ Ω (u, 0) ≤ CH * |u| ^ (c ^ 2) ∧
          |partialU Dminus Ω (u, 0)| ≤ CH * |u| ^ (c ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] lΩ) (u, 0)| ≤ CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus lΩ))) (u, 0)| ≤
              CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) := by
  obtain ⟨U,hU,CH,hCH,hHyp⟩ := b0Hyp51_of_full_in41 n hn Λ C_I hΛ hC
  refine ⟨U,hU,CH,hCH,?_⟩
  intro uIn huIn hsmall hP1 ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41 Ω r φ he hs
  obtain ⟨Ωa,ra,φa,eaO,eaR,eaP,hsA,_,hRows⟩ := hHyp uIn huIn hsmall hP1
    ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41
  have eO := reg41_extension_unique (by omega : 1 ≤ n) hΛ hsA.2.2.1.continuousOn
    hs.2.2.1.continuousOn (eaO.trans he.1.symm)
  have eR := reg41_extension_unique (by omega : 1 ≤ n) hΛ hsA.2.2.2.1.continuousOn
    hs.2.2.2.1.continuousOn (eaR.trans he.2.1.symm)
  have eP := reg41_extension_unique (by omega : 1 ≤ n) hΛ hsA.2.2.2.2.1.continuousOn
    hs.2.2.2.2.1.continuousOn (eaP.trans he.2.2.symm)
  exact hyp51_rows_congr eO eR eP hRows

end CriticalCollapse.B0ChainA
