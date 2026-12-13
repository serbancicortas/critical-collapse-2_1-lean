module

public import CriticalCollapse.Proofs.B0ChainA.In41Extension
public import CriticalCollapse.Proofs.B0ChainA.NegativeExtension
public import CriticalCollapse.Proofs.B0ChainA.SolFromNegative

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainC

open Set Filter Topology B0 B0x287 Elem B0ChainA
open scoped ContDiff

/-- Graph node B0-SOL (BRANCH-ZERO L.392-404), negative-side producer:
the ENTIRE named IN31/IN41 conclusions produce the actual closed negative
solution, its paper-chart smoothness and ALL FOUR centre clauses. The selected
REG41 fields are returned as well, with same-field ConeInputs, the cone radius
bound, and exact agreement on their whole domain. Every geometric, equation,
chart and centre step is proved; no hm/hnegativeData premise remains. -/
theorem b0Sol_negative_retained_of_inputs (n : ℕ) (hn : 4 ≤ n)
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
    ∃ Ωm rm φm Ωb rb φb : ℝ × ℝ → ℝ,
      (EqOn (fun p => rm (toUV n p)) rI (B0.regionI n Λ uIn) ∧
       EqOn (fun p => φm (toUV n p)) φI (B0.regionI n Λ uIn)) ∧
      let B := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
      (EqOn Ωb ΩV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn rb rV (toUV n '' B0.regionII n Λ uIn) ∧
        EqOn φb φV (toUV n '' B0.regionII n Λ uIn)) ∧
      IsDoubleNullSolution 3 Λ B Ωb rb φb ∧
      B0.Hyp51.ConeInputs n Λ uIn rb (fun p => Real.log (Ωb p)) φb ∧
      (∀ u ∈ Ico uIn 0, |u|/2 ≤ rb (u,0)) ∧
      (EqOn Ωm Ωb B ∧ EqOn rm rb B ∧ EqOn φm φb B) ∧
      IsDoubleNullSolution 3 Λ D Ωm rm φm ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ωm) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rm (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φm (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        rm (u,b0VGamma n u) = 0 ∧ hawkingMass Λ D Ωm rm (u,b0VGamma n u) = 0 ∧
        φm (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
        partialV D rm (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2 := by
  obtain ⟨Ωg,rg,φg,heI,heG,hsG,hcG,hgG,_⟩ :=
    b0Sol_glue_across_C_of_inputs n hn Λ C_I hΛ hC uIn huIn hP1
      ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41
  obtain ⟨Ωb,rb,φb,ebO,ebR,ebP,hsB,hCone,hLower⟩ :=
    b0In41_regularExtension_of_inputs n hn Λ C_I hΛ hC uIn huIn hP1
      ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41
  dsimp only at hB0In41
  obtain ⟨_,_,hchart,_,_,_,_⟩ := hB0In41
  let E := toUV n '' b0D uIn
  let B := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
  let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1,b0vOfV n q.2)
  let J : ℝ × ℝ → ℝ := fun q => 2*(n : ℝ)*|q.2|^(2*(n : ℝ)-1)
  let Ωa : ℝ × ℝ → ℝ := fun q => J q*Ωg (w q)
  let ra : ℝ × ℝ → ℝ := fun q => rg (w q)
  let φa : ℝ × ℝ → ℝ := fun q => φg (w q)
  obtain ⟨hsA,hpaper,hjet⟩ := negativeChart_transport hn huIn (hsG 3 (by norm_num))
  change IsDoubleNullSolution 3 Λ E Ωa ra φa at hsA
  have hw : ∀ p ∈ b0D uIn, w (toUV n p) = p := by
    intro p hp
    exact Prod.ext rfl (b0vOfV_b0Vchart hn hp.2.2)
  have hRII : B0.regionII n Λ uIn ⊆ b0D uIn := by
    rw [← regionI_union_regionII hΛ (glue_curve_gap hΛ huIn hP1)]
    exact subset_union_right
  have heA : EqOn Ωb Ωa (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn rb ra (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn φb φa (toUV n '' B0.regionII n Λ uIn) := by
    refine ⟨?_,?_,?_⟩ <;> rintro q ⟨p,hp,rfl⟩
    · rw [ebO (mem_image_of_mem _ hp),(hchart p hp).1]
      dsimp only [Ωa]
      rw [hw p (hRII hp),heG.1 hp]
      rfl
    · rw [ebR (mem_image_of_mem _ hp),(hchart p hp).2.1]
      dsimp only [ra]
      rw [hw p (hRII hp),heG.2.1 hp]
    · rw [ebP (mem_image_of_mem _ hp),(hchart p hp).2.2]
      dsimp only [φa]
      rw [hw p (hRII hp),heG.2.2 hp]
  obtain ⟨Ωm,rm,φm,em,eb,hm⟩ := negative_extension_paste hn hΛ huIn hP1 hsA hsB heA
  have hED : E ⊆ D := by
    dsimp only [E]
    rw [toUV_image_b0D (by omega : 1 ≤ n)]
    exact fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le⟩
  have eU : EqOn (partialU D rm) (partialU E ra) E := by
    intro p hp
    exact (Model2.partialU_subset hED hsA.2.1 hp
      (hm.2.2.2.1.differentiableOn (by norm_num) p (hED hp))).symm.trans
      (DoubleNull.partialU_congr em.2.1 hp)
  have eV : EqOn (partialV D rm) (partialV E ra) E := by
    intro p hp
    exact (Model2.partialV_subset hED hsA.2.1 hp
      (hm.2.2.2.1.differentiableOn (by norm_num) p (hED hp))).symm.trans
      (DoubleNull.partialV_congr em.2.1 hp)
  have hRI : B0.regionI n Λ uIn ⊆ b0D uIn := by
    rw [← regionI_union_regionII hΛ (glue_curve_gap hΛ huIn hP1)]
    exact subset_union_left
  have hret : EqOn (fun p => rm (toUV n p)) rI (B0.regionI n Λ uIn) ∧
      EqOn (fun p => φm (toUV n p)) φI (B0.regionI n Λ uIn) := by
    constructor
    · intro p hp
      exact (em.2.1 (mem_image_of_mem _ (hRI hp))).trans
        ((hpaper p (hRI hp)).2.1.trans (heI.2.1 hp))
    · intro p hp
      exact (em.2.2 (mem_image_of_mem _ (hRI hp))).trans
        ((hpaper p (hRI hp)).2.2.trans (heI.2.2 hp))
  refine ⟨Ωm,rm,φm,Ωb,rb,φb,hret,⟨ebO,ebR,ebP⟩,hsB,hCone,hLower,eb,hm,?_,?_⟩
  · intro k
    have hs := hsG (max 3 k) (by omega)
    have hOk : ContDiffOn ℝ k Ωg (b0D uIn) := hs.2.2.1.of_le (by exact_mod_cast (le_max_right 3 k))
    have hRk : ContDiffOn ℝ k rg (b0D uIn) := hs.2.2.2.1.of_le
      (by exact_mod_cast (show k ≤ max 3 k + 1 by omega))
    have hPk : ContDiffOn ℝ k φg (b0D uIn) := hs.2.2.2.2.1.of_le (by exact_mod_cast (le_max_right 3 k))
    refine ⟨hOk.congr ?_,hRk.congr ?_,hPk.congr ?_⟩
    · intro p hp
      have hpE := mem_image_of_mem (toUV n) hp
      have heO : paperLapse n Ωm p = paperLapse n Ωa p := by
        unfold paperLapse
        rw [em.1 hpE]
      exact heO.trans (hpaper p hp).1
    · intro p hp
      exact (em.2.1 (mem_image_of_mem _ hp)).trans (hpaper p hp).2.1
    · intro p hp
      exact (em.2.2 (mem_image_of_mem _ hp)).trans (hpaper p hp).2.2
  · intro u hu
    have hp : (u,u) ∈ b0D uIn := ⟨hu.1,le_rfl,hu.2⟩
    have hpE : (u,b0VGamma n u) ∈ E := mem_image_of_mem _ hp
    have hc := hcG.2 (u,u) hp rfl
    have hJ := (CovRootA.centreChartJacobian hn hu.2).1
    have hR : rm (u,b0VGamma n u) = 0 :=
      (em.2.1 hpE).trans ((hpaper (u,u) hp).2.1.trans (hgG u hu).1)
    have hP : φm (u,b0VGamma n u) = -b0c n*Real.log (-u) :=
      (em.2.2 hpE).trans ((hpaper (u,u) hp).2.2.trans hc.2.1)
    have hU : partialU D rm (u,b0VGamma n u) = -(1/2) :=
      (eU hpE).trans ((hjet (u,u) hp).1.trans (hgG u hu).2.1)
    have hjet' := hjet (u,u) hp
    change partialU E ra (u,b0VGamma n u) = partialU (b0D uIn) rg (u,u) ∧
      partialV E ra (u,b0VGamma n u) = J (u,b0VGamma n u)*partialV (b0D uIn) rg (u,u) at hjet'
    have hV : partialV D rm (u,b0VGamma n u) = J (u,b0VGamma n u)/2 := by
      rw [eV hpE,hjet'.2,hc.1]
      change J (u,b0VGamma n u)*(1/2) = _
      ring
    have hO : Ωm (u,b0VGamma n u) = J (u,b0VGamma n u) := by
      rw [em.1 hpE]
      change J (toUV n (u,u))*Ωg (w (toUV n (u,u))) = _
      rw [hw (u,u) hp,hc.2.2.2.2.1,mul_one]
      rfl
    refine ⟨hR,?_,hP,?_⟩
    · change hawkingMass Λ D Ωm rm _ = 0
      unfold hawkingMass
      rw [hR,hU,hV,hO]
      have hJ0 : J (u,b0VGamma n u) ≠ 0 := hJ.ne'
      field_simp [hJ0]
      ring
    · change partialV D rm _ / J (u,b0VGamma n u) = _
      rw [hV]
      have hJ0 : J (u,b0VGamma n u) ≠ 0 := hJ.ne'
      field_simp [hJ0]

end CriticalCollapse.B0ChainC
