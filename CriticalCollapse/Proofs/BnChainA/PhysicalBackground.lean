module

public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete
public import CriticalCollapse.Proofs.B0ChainA.SolDischarged
public import CriticalCollapse.Proofs.B0ChainB.SourceInputs

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 B0x287 B0.Hyp51 Elem P51x289 B0ChainA B0ChainB
open scoped ContDiff

/-- Graph node BN-02, same-field background assembly:
retain the actual exterior field identification through the landed physical pasting
argument. All predecessor contracts are retained in full. -/
private theorem bn02_paste_same_exterior {n : ℕ} (hn : 1 ≤ n) {uIn V0 Λ : ℝ}
    (_huIn : uIn < 0) (hV0 : 0 < V0)
    {Ωm rm φm Ωp rp φp : ℝ × ℝ → ℝ}
    (hm : IsDoubleNullSolution 3 Λ
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} Ωm rm φm)
    (hp : IsDoubleNullSolution 3 Λ (Ico uIn 0 ×ˢ Icc 0 V0) Ωp rp φp)
    (hφ : ∀ j : ℕ, j ≤ 3 → ∀ u ∈ Ico uIn 0,
      (partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0})^[j] φm (u,0) =
        (partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] φp (u,0))
    (hl : ∀ j : ℕ, j ≤ 3 → ∀ u ∈ Ico uIn 0,
      (partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0})^[j]
        (fun p => Real.log (Ωm p)) (u,0) =
      (partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] (fun p => Real.log (Ωp p)) (u,0))
    (hr : ∀ j : ℕ, j ≤ 4 → ∀ u ∈ Ico uIn 0,
      (partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0})^[j] rm (u,0) =
        (partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] rp (u,0))
    (hnegativeData :
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ωm) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rm (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φm (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        rm (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} Ωm rm (u,b0VGamma n u) = 0 ∧
        φm (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} rm (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω Ωp (Ico uIn 0 ×ˢ Icc 0 V0) ∧
        EqOn r rp (Ico uIn 0 ×ˢ Icc 0 V0) ∧ EqOn φ φp (Ico uIn 0 ×ˢ Icc 0 V0)) ∧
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
  obtain ⟨Ω,r,φ,heM,heP,hsol⟩ := b0Sol_paste_actual_domain hn _huIn hV0 hm hp hφ hl hr
  let Dm := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  let P := b0P n uIn V0
  have hsub : Dm ⊆ P := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hV0.le⟩
  have map : MapsTo (toUV n) (b0D uIn) Dm := by
    intro p hp
    have hh : toUV n p ∈ toUV n '' b0D uIn := mem_image_of_mem _ hp
    rw [toUV_image_b0D hn] at hh
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.le⟩
  have eU : EqOn (partialU P r) (partialU Dm rm) Dm := by
    intro p hp
    exact (Model2.partialU_subset hsub hm.2.1 hp
      (hsol.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))).symm.trans
      (DoubleNull.partialU_congr heM.2.1 hp)
  have eV : EqOn (partialV P r) (partialV Dm rm) Dm := by
    intro p hp
    exact (Model2.partialV_subset hsub hm.2.1 hp
      (hsol.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))).symm.trans
      (DoubleNull.partialV_congr heM.2.1 hp)
  refine ⟨Ω,r,φ,heP,hsol,?_,?_⟩
  · intro k
    obtain ⟨hO,hR,hφ⟩ := hnegativeData.1 k
    refine ⟨hO.congr ?_,hR.congr ?_,hφ.congr ?_⟩
    · intro p hp
      unfold paperLapse
      rw [heM.1 (map hp)]
    · exact fun p hp => heM.2.1 (map hp)
    · exact fun p hp => heM.2.2 (map hp)
  · intro u hu
    have hDm : (u,b0VGamma n u) ∈ Dm :=
      ⟨hu.1,hu.2,le_rfl,(b0Vchart_neg (n := n) hu.2).le⟩
    obtain ⟨hR,hM,hφ,hV⟩ := hnegativeData.2 u hu
    refine ⟨(heM.2.1 hDm).trans hR,?_,(heM.2.2 hDm).trans hφ,?_⟩
    · change hawkingMass Λ P Ω r _ = 0
      unfold hawkingMass
      rw [heM.1 hDm,heM.2.1 hDm,eU hDm,eV hDm]
      exact hM
    · change partialV P r _ / _ = _
      rw [eV hDm]
      exact hV


/-- Graph node BN-02, same-field background assembly:
retain the actual exterior field identification through the landed physical pasting
argument. All predecessor contracts are retained in full. -/
private theorem bn02_global_same_exterior (n : ℕ) (hn : 4 ≤ n)
    (Λ C_I C_E C_H : ℝ) (hΛ : Λ < 0) (hC : 0 < C_I)
    (uIn : ℝ) (huIn : uIn < 0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1)
    (V0 : ℝ) (hV0 : 0 < V0)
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
    ∃ Ωb rb φb : ℝ × ℝ → ℝ,
      (EqOn Ωb ΩV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn rb rV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn φb φV (toUV n '' B0.regionII n Λ uIn)) ∧
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ωb rb φb ∧
      ∀ (ΩE rE φE : ℝ × ℝ → ℝ),
      ∀ (hB0In51 :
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
            C_E * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) )
    (hB0Hyp51 :
      let Dminus := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
      let c := b0c n
      let α := b0alpha n
      let lΩ : ℝ × ℝ → ℝ := fun p => Real.log (Ωb p)
      (∀ u ∈ Set.Ico uIn 0,
          -- `phi on C0-` (L.1839)
          C_H⁻¹ * |Real.log (-u)| ≤ |φb (u, 0)| ∧ |φb (u, 0)| ≤ C_H * |Real.log (-u)| ∧
          C_H⁻¹ * |u|⁻¹ ≤ |partialU Dminus φb (u, 0)| ∧
          |partialU Dminus φb (u, 0)| ≤ C_H * |u|⁻¹ ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] φb) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus φb))) (u, 0)| ≤
              C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
          -- `rb on C0-` (L.1840)
          |rb (u, 0) - -u / 2| ≤ C_H * |u| ^ (c ^ 2 + 2) ∧
          |partialU Dminus rb (u, 0) + 1 / 2| ≤ C_H * |u| ^ (c ^ 2 + 1) ∧
          |partialV Dminus rb (u, 0) - (kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| ≤
            C_H * (|(kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
          -- `der rb on C0-` (L.1841)
          (∀ i : ℕ, i ≤ 3 + 1 →
            |((partialV Dminus)^[i] rb) (u, 0)| ≤ C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
          |partialU Dminus rb (u, 0)| ≤ C_H ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
            |((partialV Dminus)^[i - 1] (partialU Dminus (partialV Dminus rb))) (u, 0)| ≤
              C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          C_H⁻¹ * |u| ^ (c ^ 2) ≤ Ωb (u, 0) ∧ Ωb (u, 0) ≤ C_H * |u| ^ (c ^ 2) ∧
          |partialU Dminus Ωb (u, 0)| ≤ C_H * |u| ^ (c ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] lΩ) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus lΩ))) (u, 0)| ≤
              C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)))),
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω ΩE (Ico uIn 0 ×ˢ Icc 0 V0) ∧
        EqOn r rE (Ico uIn 0 ×ˢ Icc 0 V0) ∧ EqOn φ φE (Ico uIn 0 ×ˢ Icc 0 V0)) ∧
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
  obtain ⟨Ωm,rm,φm,Ωb,rb,φb,heB,hsB,hCone,hLower,eb,hm,hSmooth,hCentre⟩ :=
    b0Sol_negative_of_inputs n hn Λ C_I hΛ hC uIn huIn hP1
      ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41
  refine ⟨Ωb,rb,φb,heB,hsB,?_⟩
  intro ΩE rE φE hB0In51 hB0Hyp51
  let B := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
  let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  let P := Ico uIn 0 ×ˢ Icc 0 V0
  have hBD : B ⊆ D := by
    intro p hp
    rcases hp with hp | hp
    · have hsub : B0.regionII n Λ uIn ⊆ b0D uIn := by
        rw [← regionI_union_regionII hΛ (glue_curve_gap hΛ huIn hP1)]
        exact subset_union_right
      have hh : p ∈ toUV n '' b0D uIn := image_mono hsub hp
      rw [toUV_image_b0D (by omega : 1 ≤ n)] at hh
      exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.le⟩
    · exact ⟨hp.1,hp.2.1,hp.2.2 ▸ (b0Vchart_neg (n := n) hp.2.1).le,hp.2.2.le⟩
  have hjet := b0Jet_of_sourceInputs hn hΛ huIn hV0 hCone hB0In51 hB0Hyp51
  have hP := negative_pureV_transfer hBD hsB.2.1 hm.2.1
    hsB.2.2.2.2.1 hm.2.2.2.2.1 eb.2.2
  have hR := negative_pureV_transfer hBD hsB.2.1 hm.2.1
    hsB.2.2.2.1 hm.2.2.2.1 eb.2.1
  have hlB : ContDiffOn ℝ 3 (fun p => Real.log (Ωb p)) B :=
    hsB.2.2.1.log (fun p hp => (hsB.2.2.2.2.2.1 p hp).ne')
  have hlD : ContDiffOn ℝ 3 (fun p => Real.log (Ωm p)) D :=
    hm.2.2.1.log (fun p hp => (hm.2.2.2.2.2.1 p hp).ne')
  have hL := negative_pureV_transfer hBD hsB.2.1 hm.2.1 hlB hlD
    (show EqOn (fun p => Real.log (Ωm p)) (fun p => Real.log (Ωb p)) B from
      fun p hp => congrArg Real.log (eb.1 hp))
  have hφ : ∀ j : ℕ, j ≤ 3 → ∀ u ∈ Ico uIn 0,
      (partialV D)^[j] φm (u,0) = (partialV P)^[j] φE (u,0) := by
    intro j hj u hu
    apply (hP j hj (u,0) (Or.inr ⟨hu.1,hu.2,rfl⟩)).trans
    by_cases hz : j = 0
    · subst j
      exact (hB0In51.2.1 u hu).2.2.symm
    · exact ((hjet.2.1 u hu j (by omega) hj).1).symm
  have hl : ∀ j : ℕ, j ≤ 3 → ∀ u ∈ Ico uIn 0,
      (partialV D)^[j] (fun p => Real.log (Ωm p)) (u,0) =
        (partialV P)^[j] (fun p => Real.log (ΩE p)) (u,0) := by
    intro j hj u hu
    apply (hL j hj (u,0) (Or.inr ⟨hu.1,hu.2,rfl⟩)).trans
    by_cases hz : j = 0
    · subst j
      exact congrArg Real.log (hB0In51.2.1 u hu).1.symm
    · exact ((hjet.2.1 u hu j (by omega) hj).2).symm
  have hr : ∀ j : ℕ, j ≤ 4 → ∀ u ∈ Ico uIn 0,
      (partialV D)^[j] rm (u,0) = (partialV P)^[j] rE (u,0) := by
    intro j hj u hu
    apply (hR j hj (u,0) (Or.inr ⟨hu.1,hu.2,rfl⟩)).trans
    by_cases hz : j = 0
    · subst j
      exact (hB0In51.2.1 u hu).2.1.symm
    · exact (hjet.2.2 u hu j (by omega) hj).symm
  exact bn02_paste_same_exterior (by omega : 1 ≤ n) huIn hV0 hm hB0In51.1
    hφ hl hr ⟨hSmooth,hCentre⟩


/-- Graph node BN-02, same-field background assembly:
retain the actual exterior field identification through the landed physical pasting
argument. All predecessor contracts are retained in full. -/
private theorem bn02_global_same_exterior_discharged (n : ℕ) (hn : 4 ≤ n)
    (Λ C_I C_E : ℝ) (hΛ : Λ < 0) (hC : 0 < C_I)
    : ∃ U > 0, ∀ (uIn : ℝ) (huIn : uIn < 0), |uIn| ≤ U →
    ∀ (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1),
    ∀ (V0 : ℝ) (hV0 : 0 < V0),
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
    ∃ Ωb rb φb : ℝ × ℝ → ℝ,
      (EqOn Ωb ΩV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn rb rV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn φb φV (toUV n '' B0.regionII n Λ uIn)) ∧
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ωb rb φb ∧
      ∀ (ΩE rE φE : ℝ × ℝ → ℝ),
      ∀ (hB0In51 :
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
      (EqOn Ω ΩE (Ico uIn 0 ×ˢ Icc 0 V0) ∧
        EqOn r rE (Ico uIn 0 ×ˢ Icc 0 V0) ∧ EqOn φ φE (Ico uIn 0 ×ˢ Icc 0 V0)) ∧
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
    bn02_global_same_exterior n hn Λ C_I C_E CH hΛ hC uIn huIn hP1 V0 hV0
      ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41
  have hRows := hSelected uIn huIn hsmall hP1
    ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41 Ωb rb φb he hs
  refine ⟨Ωb,rb,φb,he,hs,?_⟩
  intro ΩE rE φE hB0In51
  exact hConsumer ΩE rE φE hB0In51 hRows


/-- Graph node BN-02, actual same-field background construction
: the landed
full IN51 source producer and physical pasting construct ONE global SOL
triple with its quantitative positive exterior derivative. Agreement with
the selected exterior is retained, rather than inferred from separately
chosen existential global witnesses. No named predecessor is assumed. -/
theorem bn02_background_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) ∧
    ∀ p ∈ regionExt uIn V0,
      (kappaLN n (b0c n) Λ)/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < (kappaLN n (b0c n) Λ)/4*|p.1|^(b0c n^2+2) := by
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    dsimp [κ]; unfold kappaLN
    have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  obtain ⟨UE,VE,CI,CH,CE,hUE,hVE,hCI,hCH,hCE,provide⟩ :=
    B0ChainANinth.b0In51_source n hn Λ hΛ
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  obtain ⟨US,hUS,assemble⟩ := bn02_global_same_exterior_discharged n hn Λ CI CE hΛ hCI
  let w := b0c n^2+1
  let UP := (1/(2*b0K n Λ))^(1/w)
  let UX := min (1/2) ((κ/(4*(CE*(κ/2))))^(1/(2-b0alpha n)))
  have hK := b0K_pos n hΛ
  have hw : 0 < w := by dsimp [w]; positivity
  have hbase : 0 < 1/(2*b0K n Λ) := by positivity
  have hUP : 0 < UP := Real.rpow_pos_of_pos hbase _
  have hUX : 0 < UX := by dsimp [UX]; positivity
  have hpow : UP^w=1/(2*b0K n Λ) := by
    dsimp only [UP]
    simpa only [one_div] using Real.rpow_inv_rpow hbase.le hw.ne'
  refine ⟨min UE (min US (min UP UX)),VE,
    lt_min hUE (lt_min hUS (lt_min hUP hUX)),hVE,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  have huE : |uIn| ≤ UE := hu.trans (min_le_left _ _)
  have huS : |uIn| ≤ US := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huP : |uIn| ≤ UP := hu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huX : |uIn| ≤ UX := hu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hP1 : b0K n Λ*|uIn|^(b0c n^2+1)<1 := by
    have hp := Real.rpow_le_rpow (abs_nonneg uIn) huP hw.le
    rw [hpow] at hp
    have hm := mul_le_mul_of_nonneg_left hp hK.le
    have he : b0K n Λ*(1/(2*b0K n Λ))=1/2 := by field_simp
    rw [he] at hm
    exact hm.trans_lt (by norm_num)
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,B,hD,eΩ,er,eφ,ΩE,rE,φE,hsE,hzero,hrows⟩ :=
    provide uIn V0 huE huIn hV0 hVstar
  obtain ⟨Ωb,rb,φb,he,hs,consume⟩ := assemble uIn huIn huS hP1 V0 hV0
    ΩI rI φI ΩI rI φI ΩV rV φV h31 h41
  have hsB : IsDoubleNullSolution 3 Λ
      (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) B.lapse B.radius B.scalar := by
    rw [← hD]; exact B.solution
  have eo := reg41_extension_unique (by omega : 1≤n) hΛ
    hsB.2.2.1.continuousOn hs.2.2.1.continuousOn
    (fun p hp => (eΩ hp).trans (he.1 hp).symm)
  have er' := reg41_extension_unique (by omega : 1≤n) hΛ
    hsB.2.2.2.1.continuousOn hs.2.2.2.1.continuousOn
    (fun p hp => (er hp).trans (he.2.1 hp).symm)
  have ep := reg41_extension_unique (by omega : 1≤n) hΛ
    hsB.2.2.2.2.1.continuousOn hs.2.2.2.2.1.continuousOn
    (fun p hp => (eφ hp).trans (he.2.2 hp).symm)
  have hz : ∀ u ∈ Ico uIn 0,
      ΩE (u,0)=Ωb (u,0) ∧ rE (u,0)=rb (u,0) ∧ φE (u,0)=φb (u,0) := by
    intro u hu
    have hp : (u,0) ∈ toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn :=
      Or.inr ⟨hu.1,hu.2,rfl⟩
    exact ⟨(hzero u hu).1.trans (eo hp),(hzero u hu).2.1.trans (er' hp),
      (hzero u hu).2.2.trans (ep hp)⟩
  obtain ⟨Ω2,r,φ,hagree,hsol⟩ := consume ΩE rE φE ⟨hsE,hz,hrows⟩
  have hDE : regionExt uIn V0=Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp only [regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
    tauto
  have hsE' := hsE
  have hrows' := hrows
  rw [← hDE] at hsE' hrows'
  have hagree' := hagree.2.1
  rw [← hDE] at hagree'
  have hExt := b0Extpos_fromSource_of_inputs κ CE hκ hCEpos huX
    (show IsDoubleNullSolution 3 Λ (regionExt uIn V0) ΩE rE φE ∧
      EqOn ΩE Ωb (coneC0minus uIn) ∧ EqOn rE rb (coneC0minus uIn) ∧
      EqOn φE φb (coneC0minus uIn) ∧ _ from
      ⟨hsE',(fun p hp => by
          have he : p=(p.1,0) := Prod.ext rfl hp.2.2
          rw [he]; exact (hz p.1 ⟨hp.1,hp.2.1⟩).1),
       (fun p hp => by
          have he : p=(p.1,0) := Prod.ext rfl hp.2.2
          rw [he]; exact (hz p.1 ⟨hp.1,hp.2.1⟩).2.1),
       (fun p hp => by
          have he : p=(p.1,0) := Prod.ext rfl hp.2.2
          rw [he]; exact (hz p.1 ⟨hp.1,hp.2.1⟩).2.2),
       by simpa only [neg_div,sub_neg_eq_add] using hrows'⟩) hn
  refine ⟨Ω2,r,φ,hsol,?_⟩
  intro p hp
  have hd : partialV (regionExt uIn V0) r p=partialV (regionExt uIn V0) rE p :=
    DoubleNull.partialV_congr hagree' hp
  rw [hd]
  exact hExt p hp

end CriticalCollapse.BnChainA
