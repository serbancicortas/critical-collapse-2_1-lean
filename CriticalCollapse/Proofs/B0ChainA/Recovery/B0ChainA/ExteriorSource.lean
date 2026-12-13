module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.In41Source
public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.PhysicalExterior

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery
open CriticalCollapse.B0ChainA
open Set Filter Topology B0 B0x287 B0.Hyp51 Elem P51x289
open scoped ContDiff

/-- Graph node B0-IN51 (BRANCH-ZERO L.114-184,L.386-404):
instantiate the entire IN41 producer and its uniform coefficient internally
on the same source witnesses. Only the complete named P53G-CONV contract
remains. All its clauses and quantifiers are retained verbatim; no matching
jet, mixed regularity or convergence-rate fragment replaces that contract. -/
theorem b0In51_of_convergence (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar C_I C_H C : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < C_I ∧ 1 ≤ C_H ∧ 1 ≤ C ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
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
    let κ := kappaLN n (b0c n) Λ
    let k : ℕ := 3
    let w := b0c n^2+1
    let χ := w/6
    let η₄ := 2*w/3
    (hP53GConv : ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
      ∀ F : ExteriorAuxiliaryFamily B V₀,
    (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -uIn → ∃ M : ℝ, 0 < M ∧
      ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
      let K := exteriorAux uIn ε₀ V₀
      ∀ j : ℕ, ∀ p ∈ K,
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.lapse ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.lapse δ) K p-iteratedFDerivWithin ℝ j (F.lapse ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.radius δ) K p-iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.scalar ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.scalar δ) K p-iteratedFDerivWithin ℝ j (F.scalar ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse δ q)) K p-
            iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p‖ ≤ M*ε^χ)) ∧
    (∃ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (exterior uIn V₀) ΩE rE φE ∧
      localCkLimit k uIn V₀ F.lapse ΩE ∧
      localCkLimit (k+1) uIn V₀ F.radius rE ∧
      localCkLimit k uIn V₀ F.scalar φE ∧
      localCkLimit k uIn V₀ (fun ε p => Real.log (F.lapse ε p)) (fun p => Real.log (ΩE p)) ∧
      (∀ p ∈ exterior uIn V₀, |p.1|/4 ≤ rE p) ∧
      (∀ u ∈ Ico uIn 0,
        ΩE (u,0) = B.lapse (u,0) ∧ rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0) ∧
        (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] φE) (u,0) = ((partialV B.domain)^[j] B.scalar) (u,0)) ∧
        (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] (fun p => Real.log (ΩE p))) (u,0) =
          ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0)) ∧
        (∀ i ≤ k+1, ((partialV (exterior uIn V₀))^[i] rE) (u,0) = ((partialV B.domain)^[i] B.radius) (u,0)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -uIn →
      let D := exteriorAux uIn ε V₀
      let Φ := fun p => F.scalar δ p-F.scalar ε p
      let L := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
      let R := fun p => F.radius δ p-F.radius ε p
      ∀ p ∈ D,
        (∀ j m : ℕ, j ≤ k → m ≤ k+1 →
          |((partialV D)^[j] Φ) p|+|((partialV D)^[j] L) p|+
            |((partialV D)^[m] R) p| ≤ C*ε^χ) ∧
        (∀ j : ℕ, j+1 ≤ k →
          |Cm232.mixedV (Icc uIn (-ε)) D j Φ p| ≤ C*ε^χ*|p.1|^(η₄-1)))) →
    ∃ B : ExteriorBackground 3 n Λ κ C_H uIn,
      B.domain = (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) ∧
      EqOn B.lapse ΩV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn B.radius rV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn B.scalar φV (toUV n '' B0.regionII n Λ uIn) ∧
    let c := Elem.b0c n
    let α := Elem.b0alpha n
        ∃ Ω2E rE φE : ℝ × ℝ → ℝ,
          let RExt := Set.Ico uIn 0 ×ˢ Set.Icc 0 V₀
          let lΩE : ℝ × ℝ → ℝ := fun q => Real.log (Ω2E q)
          -- (E1) C^3 extension on R_Ext (L.1845–1848)
          IsDoubleNullSolution 3 Λ RExt Ω2E rE φE ∧
          -- E1-prime is order-zero agreement only.
          (∀ u ∈ Set.Ico uIn 0,
            Ω2E (u, 0) = B.lapse (u, 0) ∧ rE (u, 0) = B.radius (u, 0) ∧ φE (u, 0) = B.scalar (u, 0)) ∧
          -- (E3) quantitative estimates `(phi on C0-)`–`(Omega on C0-)` on R_Ext (L.1849)
          (∀ p ∈ RExt,
            C⁻¹ * |Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C * |Real.log (-p.1)| ∧
            C⁻¹ * |p.1|⁻¹ ≤ |partialU RExt φE p| ∧ |partialU RExt φE p| ≤ C * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j] φE) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt φE))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
            |rE p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU RExt rE p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV RExt rE p - κ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
              C * (|κ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
            (∀ i : ℕ, i ≤ 3 + 1 →
              |((partialV RExt)^[i] rE) p| ≤ C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
            |partialU RExt rE p| ≤ C ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
              |((partialV RExt)^[i - 1] (partialU RExt (partialV RExt rE))) p| ≤
                C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2E p ∧ Ω2E p ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialU RExt Ω2E p| ≤ C * |p.1| ^ (c ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j] lΩE) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt lΩE))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) := by
  obtain ⟨US,hUS,C_I,hCI,HS⟩ := b0In41_source n hn Λ hΛ
  obtain ⟨UE,Vstar,C_H,C,hUE,hVstar,hCH,hC,HE⟩ := b0In51_of_full_in41_convergence n hn Λ C_I hΛ hCI
  refine ⟨min US UE,Vstar,C_I,C_H,C,lt_min hUS hUE,hVstar,hCI,hCH,hC,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  have huS : uIn ∈ Ico (-US) 0 := by
    refine ⟨?_,huIn⟩
    have H := hu.trans (min_le_left US UE)
    rw [abs_of_neg huIn] at H
    linarith
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41⟩ := HS uIn huS
  refine ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,?_⟩
  exact HE uIn V₀ (hu.trans (min_le_right US UE)) huIn hV₀ hV
    ΩI rI φI ΩI rI φI ΩV rV φV h31 h41

end CriticalCollapse.B0ChainARecovery
