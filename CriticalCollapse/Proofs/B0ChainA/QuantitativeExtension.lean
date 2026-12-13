module

public import CriticalCollapse.Proofs.B0ChainA.In41Extension
public import CriticalCollapse.Proofs.B0ChainA.InteriorTable
public import CriticalCollapse.Proofs.B0ChainA.ChartDerivative

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0x287 Elem
open scoped ContDiff

/-- Graph node B0-HYP51 (BRANCH-ZERO L.197-220,L.284-294): the ENTIRE
named IN31/IN41 source conclusions supply every quantitative cone limit on
ONE REG41-selected extension. All original coefficients are retained; the
radius lower bound and the exact kappa asymptotic are derived. The named
predecessor inputs include their unused clauses. No bound on this extension
is an extra premise. -/
theorem b0In41_quantitativeExtension_of_inputs (n : ℕ) (hn : 4 ≤ n)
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
      (let D := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
       let q := b0c n ^ 2
       let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
       let dU := partialU D
       let dV := partialV D
       ∀ u ∈ Ico uIn 0,
      C_I⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C_I*|u| ∧
      C_I⁻¹*|u|^(b0c n^2) ≤ Ω (u,0) ∧ Ω (u,0) ≤ C_I*|u|^(b0c n^2) ∧
      |partialU D φ (u,0) - b0c n/(|u|)| ≤ C_I*|u|^(1-b0alpha n) ∧
      |partialU D (fun p => Real.log (Ω p)) (u,0)| ≤ C_I*|u|^(-1 : ℝ) ∧
      |r (u,0) - -u/2| ≤ C_I*|u|^(b0c n^2+2) ∧
      |partialU D r (u,0)+1/2| ≤ C_I*|u|^2 ∧
      |partialU D (partialU D r) (u,0)| ≤ C_I*|u| ∧
      |dV φ (u,0)| ≤ C_I * |u| ^ (q+1) ∧
      |dU (dV φ) (u,0)| ≤ C_I * |u| ^ q ∧
      |dV l (u,0)| ≤ C_I * |u| ^ (q+1) ∧
      |dV (dV r) (u,0)| ≤ C_I * |u| ^ (2*q+3) ∧
      |Real.sqrt (r (u,0)) * dV (dV φ) (u,0)| ≤ C_I * |u| ^ (2*q+5/2) ∧
      |dU (dV (dV φ)) (u,0)| ≤ C_I * |u| ^ (2*q+1) ∧
      |dU (dV l) (u,0)| ≤ C_I * |u| ^ q ∧
      |dV (dV l) (u,0)| ≤ C_I * |u| ^ (2*q+2) ∧
      |dU (dV (dV r)) (u,0)| ≤ C_I * |u| ^ (2*q+2) ∧
      |dV (dV (dV r)) (u,0)| ≤ C_I * |u| ^ (3*q+4) ∧
      |Real.sqrt (r (u,0)) * dV (dV (dV φ)) (u,0)| ≤ C_I * |u| ^ (3*q+7/2) ∧
      |dV (dV (dV l)) (u,0)| ≤ C_I * |u| ^ (3*q+3) ∧
      |dV (dV (dV (dV r))) (u,0)| ≤ C_I * |u| ^ (4*q+5) ∧
      |partialV D r (u,0) - kappaLN n (b0c n) Λ/2*|u|^(q+2)| ≤
        C_I*(|kappaLN n (b0c n) Λ/2*|u|^(q+2)| * |u|^(2-b0alpha n)) ∧
      |u|/2 ≤ r (u,0)) := by
  obtain ⟨Ω,r,φ,eO,eR,eP,hs,hCone,hLower⟩ :=
    b0In41_regularExtension_of_inputs n hn Λ C_I hΛ hC uIn huIn hP1
      ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41
  dsimp only at hB0In41
  obtain ⟨hsII,hsV,hchart,_,_,hrows,hA4,_⟩ := hB0In41
  have hrowsD := hyp51_interior_table_transfer (hsV 3 (by norm_num)) hs
    eO.symm eR.symm eP.symm hrows
  have hstat := hyp51_stationary_rows hn hΛ hs (fun p hp => by
    obtain ⟨a1,a2,_,_,a5,a6,a7,a8,a9,a10,a11,_⟩ := hrowsD p hp
    exact ⟨a1,a2,a5,a6,a7,a8,a9,a10,a11⟩)
  have htrace := hyp51_trace_rows hn hΛ hs (fun p hp => by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,tail⟩ := hrowsD p hp
    exact tail)
  have hrad := hyp51_radius_trace hn hΛ (hsII 3 (by norm_num))
    (hsV 3 (by norm_num)) hs eR (fun p hp => (hchart p hp).2.1) hA4
  refine ⟨Ω,r,φ,eO,eR,eP,hs,hCone,?_⟩
  dsimp only
  intro u hu
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := hstat u hu
  obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13⟩ := htrace u hu
  exact ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,hrad u hu,hLower u hu⟩

end CriticalCollapse.B0ChainA
