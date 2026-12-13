module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.In41Source
public import CriticalCollapse.Proofs.B0ChainA.JetDischarged

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery
open CriticalCollapse.B0ChainA
open Set Filter Topology B0 B0x287 B0.Hyp51 Elem
open scoped ContDiff

/-- Graph node B0-JET#rigidity-induction (BRANCH-ZERO L.160-184): the constructed
source background has the claimed jets for EVERY exterior solution satisfying
the source E1/E1-prime/E3 clauses. The complete IN41/HYP51 inputs are
instantiated internally; the only exterior premises are the node's own
source setting, stated in full. This retains the universal exterior scope,
in addition to the actual exterior existence exports in Complete.lean. -/
theorem b0Jet_rigidity_on_any_exterior (n : ℕ) (hn : 4 ≤ n) (Λ C_E : ℝ)
    (hΛ : Λ < 0) (hCE : 0 < C_E) :
    ∃ U > 0, ∃ C_I > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∃ ΩI rI φI ΩV rV φV : ℝ × ℝ → ℝ,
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
    ∃ Ωb rb φb : ℝ × ℝ → ℝ,
      (EqOn Ωb ΩV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn rb rV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn φb φV (toUV n '' B0.regionII n Λ uIn)) ∧
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ωb rb φb ∧
      ∀ (ΩE rE φE : ℝ × ℝ → ℝ),
      ∀ (_hExterior :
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
      let Dminus := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
      let Dplus := Ico uIn 0 ×ˢ Icc 0 V0
      ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ u ∈ Ico uIn 0,
        ((partialV Dplus)^[m] rE (u,0) - (partialV Dminus)^[m] rb (u,0) = 0) ∧
        (m ≤ 3 →
          ((partialV Dplus)^[m] φE (u,0) - (partialV Dminus)^[m] φb (u,0) = 0) ∧
          ((partialV Dplus)^[m] (fun p => Real.log (ΩE p)) (u,0) -
            (partialV Dminus)^[m] (fun p => Real.log (Ωb p)) (u,0) = 0)) := by
  obtain ⟨US,hUS,C_I,hCI,HS⟩ := b0In41_source n hn Λ hΛ
  obtain ⟨UP,hUP,_,HP⟩ := b0_source_cutoff n Λ hΛ
  obtain ⟨UJ,hUJ,HJ⟩ := b0Jet_rigidity_of_full_in41_in51 n hn Λ C_I C_E hΛ hCI hCE
  refine ⟨min US (min UP UJ),lt_min hUS (lt_min hUP hUJ),C_I,hCI,?_⟩
  intro uIn huIn V0 hV0
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,min_le_left US (min UP UJ)],huIn.2⟩
  have huP : |uIn| ≤ UP := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1,min_le_right US (min UP UJ),min_le_left UP UJ]
  have huJ : |uIn| ≤ UJ := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1,min_le_right US (min UP UJ),min_le_right UP UJ]
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41⟩ := HS uIn huS
  exact ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,HJ uIn huIn.2 huJ (HP uIn huP) V0 hV0
    ΩI rI φI ΩI rI φI ΩV rV φV h31 h41⟩

/-- Graph node B0-JET (BRANCH-ZERO L.160-184): the constructed
source background has the claimed jets for EVERY exterior solution satisfying
the source E1/E1-prime/E3 clauses. The complete IN41/HYP51 inputs are
instantiated internally; the only exterior premises are the node's own
source setting, stated in full. This retains the universal exterior scope,
in addition to the actual exterior existence exports in Complete.lean. -/
theorem b0Jet_on_any_exterior (n : ℕ) (hn : 4 ≤ n) (Λ C_E : ℝ)
    (hΛ : Λ < 0) (hCE : 0 < C_E) :
    ∃ U > 0, ∃ C_I > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∃ ΩI rI φI ΩV rV φV : ℝ × ℝ → ℝ,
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
    ∃ Ωb rb φb : ℝ × ℝ → ℝ,
      (EqOn Ωb ΩV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn rb rV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn φb φV (toUV n '' B0.regionII n Λ uIn)) ∧
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ωb rb φb ∧
      ∀ (ΩE rE φE : ℝ × ℝ → ℝ),
      ∀ (_hExterior :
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
      let Dminus := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
      let Dplus := Ico uIn 0 ×ˢ Icc 0 V0
      (∀ u ∈ Ico uIn 0,
        ΩE (u,0) = Ωb (u,0) ∧ rE (u,0) = rb (u,0) ∧ φE (u,0) = φb (u,0)) ∧
      (∀ u ∈ Ico uIn 0, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (partialV Dplus)^[j] φE (u,0) = (partialV Dminus)^[j] φb (u,0) ∧
        (partialV Dplus)^[j] (fun p => Real.log (ΩE p)) (u,0) =
          (partialV Dminus)^[j] (fun p => Real.log (Ωb p)) (u,0)) ∧
      (∀ u ∈ Ico uIn 0, ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
        (partialV Dplus)^[i] rE (u,0) = (partialV Dminus)^[i] rb (u,0)) := by
  obtain ⟨US,hUS,C_I,hCI,HS⟩ := b0In41_source n hn Λ hΛ
  obtain ⟨UP,hUP,_,HP⟩ := b0_source_cutoff n Λ hΛ
  obtain ⟨UJ,hUJ,HJ⟩ := b0Jet_of_full_in41_in51 n hn Λ C_I C_E hΛ hCI hCE
  refine ⟨min US (min UP UJ),lt_min hUS (lt_min hUP hUJ),C_I,hCI,?_⟩
  intro uIn huIn V0 hV0
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,min_le_left US (min UP UJ)],huIn.2⟩
  have huP : |uIn| ≤ UP := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1,min_le_right US (min UP UJ),min_le_left UP UJ]
  have huJ : |uIn| ≤ UJ := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1,min_le_right US (min UP UJ),min_le_right UP UJ]
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41⟩ := HS uIn huS
  exact ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,HJ uIn huIn.2 huJ (HP uIn huP) V0 hV0
    ΩI rI φI ΩI rI φI ΩV rV φV h31 h41⟩

/-- Graph node B0-JET#transport-system (BRANCH-ZERO L.160-184): the constructed
source background has the claimed jets for EVERY exterior solution satisfying
the source E1/E1-prime/E3 clauses. The complete IN41/HYP51 inputs are
instantiated internally; the only exterior premises are the node's own
source setting, stated in full. This retains the universal exterior scope,
in addition to the actual exterior existence exports in Complete.lean. -/
theorem b0Jet_transport_on_any_exterior (n : ℕ) (hn : 4 ≤ n) (Λ C_E : ℝ)
    (hΛ : Λ < 0) (hCE : 0 < C_E) :
    ∃ U > 0, ∃ C_I > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∃ ΩI rI φI ΩV rV φV : ℝ × ℝ → ℝ,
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
    ∃ Ωb rb φb : ℝ × ℝ → ℝ,
      (EqOn Ωb ΩV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn rb rV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn φb φV (toUV n '' B0.regionII n Λ uIn)) ∧
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ωb rb φb ∧
      ∀ (ΩE rE φE : ℝ × ℝ → ℝ),
      ∀ (_hExterior :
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
      let D : Fin 2 → Set (ℝ × ℝ) :=
        ![toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn, Ico uIn 0 ×ˢ Icc 0 V0]
      let R : Fin 2 → ℝ × ℝ → ℝ := ![rb,rE]
      let L : Fin 2 → ℝ × ℝ → ℝ :=
        ![(fun p => Real.log (Ωb p)),(fun p => Real.log (ΩE p))]
      let P : Fin 2 → ℝ × ℝ → ℝ := ![φb,φE]
      ∀ s : Fin 2,
    let J := actualJetOn (D s) (Ico uIn 0) (R s) (L s) (P s) (fun u => (u,0))
    (∀ u ∈ Ico uIn 0, 0 < R s (u,0)) ∧
    (∀ u ∈ Ico uIn 0,
      HasDerivWithinAt (fun t => R s (t,0)) (J.rU u) (Ico uIn 0) u ∧
      HasDerivWithinAt (fun t => P s (t,0)) (J.phiU u) (Ico uIn 0) u) ∧
    (∀ u ∈ Ico uIn 0,
      J.rUV u = jetRhsR J Λ 1 u ∧ J.rUVV u = jetRhsR J Λ 2 u ∧
      J.phiUV u = jetRhsP J 1 u ∧ J.phiUVV u = jetRhsP J 2 u ∧
      J.OmV u = J.Om u * J.ellV u ∧
      J.OmVV u = J.Om u * (J.ellVV u + J.ellV u ^ 2) ∧
      J.OmVVV u = J.Om u * (J.ellVVV u +
        3 * J.ellVV u * J.ellV u + J.ellV u ^ 3)) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ u ∈ Ico uIn 0,
      HasDerivWithinAt (fun t => (partialV (D s))^[m] (R s) (t,0))
        (jetRhsR J Λ m u) (Ico uIn 0) u) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ u ∈ Ico uIn 0,
      HasDerivWithinAt (fun t => (partialV (D s))^[m] (P s) (t,0))
        (jetRhsP J m u) (Ico uIn 0) u ∧
      HasDerivWithinAt (fun t => (partialV (D s))^[m] (L s) (t,0))
        (jetRhsL J Λ m u) (Ico uIn 0) u) := by
  obtain ⟨US,hUS,C_I,hCI,HS⟩ := b0In41_source n hn Λ hΛ
  obtain ⟨UP,hUP,_,HP⟩ := b0_source_cutoff n Λ hΛ
  refine ⟨min US UP,lt_min hUS hUP,C_I,hCI,?_⟩
  intro uIn huIn V0 hV0
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,min_le_left US UP],huIn.2⟩
  have huP : |uIn| ≤ UP := by rw [abs_of_neg huIn.2]; linarith [huIn.1,min_le_right US UP]
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41⟩ := HS uIn huS
  exact ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,
    b0Jet_transport_from_full_predecessors n hn Λ C_I C_E hΛ hCI hCE uIn huIn.2
      (HP uIn huP) V0 hV0 ΩI rI φI ΩI rI φI ΩV rV φV h31 h41⟩

end CriticalCollapse.B0ChainARecovery
