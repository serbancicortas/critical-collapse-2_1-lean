module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.GlueSource

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Filter Topology B0 B0x287 Elem
open scoped ContDiff

/-- BRANCH-ZERO L114-144,L393-398: the source cutoff, selected before the cone. -/
noncomputable def bgSourceCutoff {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) : ℝ :=
  Classical.choose (B0ChainARecovery.b0Sol_glue_across_C_source n hn Λ hΛ)

/-- BRANCH-ZERO L114-144: the coefficient of the same source construction. -/
noncomputable def bgSourceCoefficient {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) : ℝ :=
  Classical.choose (Classical.choose_spec
    (B0ChainARecovery.b0Sol_glue_across_C_source n hn Λ hΛ)).2

/-- BRANCH-ZERO L114-144: the source cutoff is positive. -/
theorem bgSourceCutoff_pos {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    0 < bgSourceCutoff hn hΛ :=
  (Classical.choose_spec (B0ChainARecovery.b0Sol_glue_across_C_source n hn Λ hΛ)).1

/-- BRANCH-ZERO L114-144,L393-398: select the six physical fields of
the complete source together, retaining every IN31, IN41 and gluing clause. -/
theorem bgSource_exists {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) :
    ∃ X : Fin 6 → ℝ × ℝ → ℝ,
    let C_I := bgSourceCoefficient hn hΛ
    let ΩI := X 0
    let rI := X 1
    let φI := X 2
    let ΩV := X 3
    let rV := X 4
    let φV := X 5
    ( let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI ΩI rI φI) ∧
      ContDiffOn ℝ ∞ ΩI RI ∧ ContDiffOn ℝ ∞ rI RI ∧ ContDiffOn ℝ ∞ φI RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) ΩI rI φI ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI rI p = -(1/2) ∧
        hawkingMass Λ RI ΩI rI p = 0)) ∧
    ( let RI := B0.regionI n Λ uIn;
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
          |p.1|^(2+(4*N-1)/(8*N^2)))) ∧
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω ΩI (B0.regionI n Λ uIn) ∧ EqOn r rI (B0.regionI n Λ uIn) ∧
        EqOn φ φI (B0.regionI n Λ uIn)) ∧
      (EqOn Ω ΩI (B0.regionII n Λ uIn) ∧ EqOn r rI (B0.regionII n Λ uIn) ∧
        EqOn φ φI (B0.regionII n Λ uIn)) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn) Ω r φ) ∧
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ ∧
      (∀ u ∈ Ico uIn 0,
        r (u,u) = 0 ∧ partialU (b0D uIn) r (u,u) = -(1/2) ∧
        hawkingMass Λ (b0D uIn) Ω r (u,u) = 0) ∧
      (let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
       let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
       ∀ i, ∀ u ∈ Ico uIn 0, ∀ j : ℕ,
         iteratedFDerivWithin ℝ j (X1 i) (B0.regionI n Λ uIn) (u,b0vC n Λ u) =
           iteratedFDerivWithin ℝ j (X2 i) (B0.regionII n Λ uIn) (u,b0vC n Λ u)) := by
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,H⟩ :=
    (Classical.choose_spec (Classical.choose_spec
      (B0ChainARecovery.b0Sol_glue_across_C_source n hn Λ hΛ)).2).2 uIn hu
  exact ⟨![ΩI,rI,φI,ΩV,rV,φV],H⟩

/-- BRANCH-ZERO L114-144,L393-398: the six fields of the same actual
source triple in its two charts, extended arbitrarily outside the cone range. -/
noncomputable def bgSourceFields {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) : Fin 6 → ℝ × ℝ → ℝ :=
  if hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 then
    Classical.choose (bgSource_exists hn hΛ uIn hu)
  else fun _ _ => 0

/-- BRANCH-ZERO L114-144,L393-398: source field 1 of the actual
background, selected in the same six-field source construction. -/
noncomputable def bgSourceLapse {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) : ℝ × ℝ → ℝ := bgSourceFields hn hΛ uIn 0

/-- BRANCH-ZERO L114-144,L393-398: source field 2 of the actual
background, selected in the same six-field source construction. -/
noncomputable def bgSourceRadius {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) : ℝ × ℝ → ℝ := bgSourceFields hn hΛ uIn 1

/-- BRANCH-ZERO L114-144,L393-398: source field 3 of the actual
background, selected in the same six-field source construction. -/
noncomputable def bgSourceScalar {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) : ℝ × ℝ → ℝ := bgSourceFields hn hΛ uIn 2

/-- BRANCH-ZERO L114-144,L393-398: source field 4 of the actual
background, selected in the same six-field source construction. -/
noncomputable def bgSourceOutgoingLapse {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) : ℝ × ℝ → ℝ := bgSourceFields hn hΛ uIn 3

/-- BRANCH-ZERO L114-144,L393-398: source field 5 of the actual
background, selected in the same six-field source construction. -/
noncomputable def bgSourceOutgoingRadius {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) : ℝ × ℝ → ℝ := bgSourceFields hn hΛ uIn 4

/-- BRANCH-ZERO L114-144,L393-398: source field 6 of the actual
background, selected in the same six-field source construction. -/
noncomputable def bgSourceOutgoingScalar {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) : ℝ × ℝ → ℝ := bgSourceFields hn hΛ uIn 5

/-- BRANCH-ZERO L114-144,L393-398: the entire actual source output on
one selected family, including both input packages and every gluing clause.
No predecessor package is postulated or shortened. -/
theorem bgSource_spec {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) :
    let C_I := bgSourceCoefficient hn hΛ
    let ΩI := bgSourceLapse hn hΛ uIn
    let rI := bgSourceRadius hn hΛ uIn
    let φI := bgSourceScalar hn hΛ uIn
    let ΩV := bgSourceOutgoingLapse hn hΛ uIn
    let rV := bgSourceOutgoingRadius hn hΛ uIn
    let φV := bgSourceOutgoingScalar hn hΛ uIn
    ( let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI ΩI rI φI) ∧
      ContDiffOn ℝ ∞ ΩI RI ∧ ContDiffOn ℝ ∞ rI RI ∧ ContDiffOn ℝ ∞ φI RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) ΩI rI φI ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI rI p = -(1/2) ∧
        hawkingMass Λ RI ΩI rI p = 0)) ∧
    ( let RI := B0.regionI n Λ uIn;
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
          |p.1|^(2+(4*N-1)/(8*N^2)))) ∧
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω ΩI (B0.regionI n Λ uIn) ∧ EqOn r rI (B0.regionI n Λ uIn) ∧
        EqOn φ φI (B0.regionI n Λ uIn)) ∧
      (EqOn Ω ΩI (B0.regionII n Λ uIn) ∧ EqOn r rI (B0.regionII n Λ uIn) ∧
        EqOn φ φI (B0.regionII n Λ uIn)) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn) Ω r φ) ∧
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ ∧
      (∀ u ∈ Ico uIn 0,
        r (u,u) = 0 ∧ partialU (b0D uIn) r (u,u) = -(1/2) ∧
        hawkingMass Λ (b0D uIn) Ω r (u,u) = 0) ∧
      (let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
       let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
       ∀ i, ∀ u ∈ Ico uIn 0, ∀ j : ℕ,
         iteratedFDerivWithin ℝ j (X1 i) (B0.regionI n Λ uIn) (u,b0vC n Λ u) =
           iteratedFDerivWithin ℝ j (X2 i) (B0.regionII n Λ uIn) (u,b0vC n Λ u)) := by
  dsimp only [bgSourceLapse, bgSourceRadius, bgSourceScalar, bgSourceOutgoingLapse,
    bgSourceOutgoingRadius, bgSourceOutgoingScalar, bgSourceFields]
  rw [dite_eq_left hu]
  exact Classical.choose_spec (bgSource_exists hn hΛ uIn hu)

end CriticalCollapse.MiscBGB
