module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.In41Source
public import CriticalCollapse.Proofs.CovRootA.Restriction
public import CriticalCollapse.Proofs.CovRootA.In41Restriction
public import CriticalCollapse.Proofs.CovRootA.StandingPaperInterior
public import CriticalCollapse.Proofs.Phias301.FaCancellation
public import CriticalCollapse.Proofs.B0ChainC.EnergyCongr

@[expose] public section

namespace CriticalCollapse.FrontierCut

open Set B0 B0x287 Elem CovRootA
open scoped ContDiff

/-- Graph node COV-RESTRICT-BG(a,b) (COVERING L.100–101, L.107–110).
Restrict both native charts of the same interior solution and preserve the
Region II coefficient, curve matching, and scalar approximation and energy. -/
theorem covRestrictInterior {n : ℕ} (hn : 4 ≤ n) {Λ CI uIn u1 : ℝ}
    (hΛ : Λ < 0) (hu1 : u1 ∈ Ico uIn 0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1)
    {Ω r φ ΩV rV φV : ℝ × ℝ → ℝ}
    (h31 : let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω r φ) ∧
      ContDiffOn ℝ ∞ Ω RI ∧ ContDiffOn ℝ ∞ r RI ∧ ContDiffOn ℝ ∞ φ RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) Ω r φ ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI r p = -(1/2) ∧
        hawkingMass Λ RI Ω r p = 0))
    (h41 : let RI := B0.regionI n Λ uIn;
      let R := B0.regionII n Λ uIn;
      let RV := toUV n '' R;
      let q := b0c n ^ 2;
      let N : ℝ := n;
      let l : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p);
      let dU := partialU RV;
      let dV := partialV RV;
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n));
      let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φ,fun p => Real.log (Ω p),r];
      let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φ,fun p => Real.log (Ω p),r];
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (r (uCurve (b0c n) Λ v,v)) *
          partialV RI φ (uCurve (b0c n) Λ v,v) /
          partialV RI r (uCurve (b0c n) Λ v,v);
      let φC : ℝ → ℝ := fun u => φ (u,b0vC n Λ u);
      let φa := phiA (b0c n) Λ θC φC;
      let ψ : ℝ × ℝ → ℝ := fun p => φV p - φa (p.1,-|p.2|^(2*n));
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R Ω r φ) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RV ΩV rV φV) ∧
      (∀ p ∈ R,
        ΩV (toUV n p) = 2*N* |b0Vchart n p.2|^(2*N-1)*Ω p ∧
        rV (toUV n p) = r p ∧ φV (toUV n p) = φ p) ∧
      (∀ i, ∀ u ∈ Ico uIn 0,
        X1 i (u,b0vC n Λ u) = X2 i (u,b0vC n Λ u) ∧
        partialU RI (X1 i) (u,b0vC n Λ u) = partialU R (X2 i) (u,b0vC n Λ u) ∧
        partialV RI (X1 i) (u,b0vC n Λ u) = partialV R (X2 i) (u,b0vC n Λ u)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j φV) ∧
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j l)) ∧
      (∀ p ∈ RV,
        CI⁻¹* |p.1| ≤ rV p ∧ rV p ≤ CI* |p.1| ∧
        CI⁻¹*(|p.1|^(q+2)+|p.2|^(2*N-1)) ≤ dV rV p ∧
        dV rV p ≤ CI*(|p.1|^(q+2)+|p.2|^(2*N-1)) ∧
        CI⁻¹* |p.1|^q ≤ ΩV p ∧ ΩV p ≤ CI* |p.1|^q ∧
        |dU φV p-b0c n/(|p.1|)| ≤ CI* |p.1|^(1-b0alpha n) ∧
        |dU l p| ≤ CI* |p.1|^(-1 : ℝ) ∧
        |rV p - -p.1/2| ≤ CI* |p.1|^(q+2) ∧
        |dU rV p+1/2| ≤ CI* |p.1|^2 ∧
        |dU (dU rV) p| ≤ CI* |p.1| ∧
        |dU (dU (dV rV)) p| ≤ CI* |p.1|^q ∧
        |dV φV p| ≤ CI * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φV) p| ≤ CI * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ CI * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV rV) p| ≤ CI * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ CI * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φV)) p| ≤ CI * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ CI * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ CI * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV rV)) p| ≤ CI * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV rV)) p| ≤ CI * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤ CI * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ CI * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV rV))) p| ≤ CI * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3))) ∧
      (∀ p ∈ R,
        |partialV R r p - dvRA (b0c n) Λ p| ≤
          CI*(|dvRA (b0c n) Λ p| * |p.1|^(2-b0alpha n))) ∧
      (∀ p ∈ R,
        |φa p-(-b0c n*Real.log (-p.1)+2*b0c n*Real.log 2)| ≤
          CI* |p.1|^(2-b0alpha n)) ∧
      EqOn φa φ (B0.curveC n Λ uIn) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n (b0c n) Λ uIn p.1 p.2;
        let ψV := partialV E ψ;
        (∫ W in b0VC n Λ p.1..p.2, ψV (p.1,W)^2) +
          (∫ u in p.1..uC p.2, ∫ W in b0VC n Λ u..p.2,
            |u|⁻¹*ψV (u,W)^2) ≤
          |p.1|^(2+(4*N-1)/(8*N^2)))) :
    ( let RI := B0.regionI n Λ u1;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω r φ) ∧
      ContDiffOn ℝ ∞ Ω RI ∧ ContDiffOn ℝ ∞ r RI ∧ ContDiffOn ℝ ∞ φ RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) Ω r φ ∧
      (∀ t ∈ Ico u1 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI r p = -(1/2) ∧
        hawkingMass Λ RI Ω r p = 0)) ∧
    ( let RI := B0.regionI n Λ u1;
      let R := B0.regionII n Λ u1;
      let RV := toUV n '' R;
      let q := b0c n ^ 2;
      let N : ℝ := n;
      let l : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p);
      let dU := partialU RV;
      let dV := partialV RV;
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n));
      let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φ,fun p => Real.log (Ω p),r];
      let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φ,fun p => Real.log (Ω p),r];
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (r (uCurve (b0c n) Λ v,v)) *
          partialV RI φ (uCurve (b0c n) Λ v,v) /
          partialV RI r (uCurve (b0c n) Λ v,v);
      let φC : ℝ → ℝ := fun u => φ (u,b0vC n Λ u);
      let φa := phiA (b0c n) Λ θC φC;
      let ψ : ℝ × ℝ → ℝ := fun p => φV p - φa (p.1,-|p.2|^(2*n));
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R Ω r φ) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RV ΩV rV φV) ∧
      (∀ p ∈ R,
        ΩV (toUV n p) = 2*N* |b0Vchart n p.2|^(2*N-1)*Ω p ∧
        rV (toUV n p) = r p ∧ φV (toUV n p) = φ p) ∧
      (∀ i, ∀ u ∈ Ico u1 0,
        X1 i (u,b0vC n Λ u) = X2 i (u,b0vC n Λ u) ∧
        partialU RI (X1 i) (u,b0vC n Λ u) = partialU R (X2 i) (u,b0vC n Λ u) ∧
        partialV RI (X1 i) (u,b0vC n Λ u) = partialV R (X2 i) (u,b0vC n Λ u)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext RV (coneC0minus u1) (reg41PureVWord RV j φV) ∧
        Reg41Ext RV (coneC0minus u1) (reg41PureVWord RV j l)) ∧
      (∀ p ∈ RV,
        CI⁻¹* |p.1| ≤ rV p ∧ rV p ≤ CI* |p.1| ∧
        CI⁻¹*(|p.1|^(q+2)+|p.2|^(2*N-1)) ≤ dV rV p ∧
        dV rV p ≤ CI*(|p.1|^(q+2)+|p.2|^(2*N-1)) ∧
        CI⁻¹* |p.1|^q ≤ ΩV p ∧ ΩV p ≤ CI* |p.1|^q ∧
        |dU φV p-b0c n/(|p.1|)| ≤ CI* |p.1|^(1-b0alpha n) ∧
        |dU l p| ≤ CI* |p.1|^(-1 : ℝ) ∧
        |rV p - -p.1/2| ≤ CI* |p.1|^(q+2) ∧
        |dU rV p+1/2| ≤ CI* |p.1|^2 ∧
        |dU (dU rV) p| ≤ CI* |p.1| ∧
        |dU (dU (dV rV)) p| ≤ CI* |p.1|^q ∧
        |dV φV p| ≤ CI * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φV) p| ≤ CI * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ CI * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV rV) p| ≤ CI * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ CI * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φV)) p| ≤ CI * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ CI * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ CI * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV rV)) p| ≤ CI * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV rV)) p| ≤ CI * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤ CI * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ CI * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV rV))) p| ≤ CI * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3))) ∧
      (∀ p ∈ R,
        |partialV R r p - dvRA (b0c n) Λ p| ≤
          CI*(|dvRA (b0c n) Λ p| * |p.1|^(2-b0alpha n))) ∧
      (∀ p ∈ R,
        |φa p-(-b0c n*Real.log (-p.1)+2*b0c n*Real.log 2)| ≤
          CI* |p.1|^(2-b0alpha n)) ∧
      EqOn φa φ (B0.curveC n Λ u1) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n (b0c n) Λ u1 p.1 p.2;
        let ψV := partialV E ψ;
        (∫ W in b0VC n Λ p.1..p.2, ψV (p.1,W)^2) +
          (∫ u in p.1..uC p.2, ∫ W in b0VC n Λ u..p.2,
            |u|⁻¹*ψV (u,W)^2) ≤
          |p.1|^(2+(4*N-1)/(8*N^2)))) := by
  have h31' := covRestrictBg_in31 hn hΛ hu1 hP1 h31
  have hRI := (h31.1 2 le_rfl).2.1
  have hRI' := (h31'.1 2 le_rfl).2.1
  obtain ⟨hRIeq, hReq, hCeq, hC0eq, _, _, _, _⟩ := covReg n Λ hu1 0
  have hIS : B0.regionI n Λ u1 ⊆ B0.regionI n Λ uIn := hRIeq ▸ inter_subset_left
  have hRS : B0.regionII n Λ u1 ⊆ B0.regionII n Λ uIn := hReq ▸ inter_subset_left
  have hVS := image_mono (f := toUV n) hRS
  let R := B0.regionII n Λ uIn
  let R₁ := B0.regionII n Λ u1
  let D := toUV n '' R
  let Q := toUV n '' R₁
  have hR₁ : UniqueDiffOn ℝ R₁ := by
    rw [show R₁ = CriticalCollapse.regionII (b0c n) Λ u1 from covRegionII_eq_source hn Λ u1]
    exact Phias301.regionII_uniqueDiffOn (b0Par_c_pos n hn).ne' hΛ
  have hD : UniqueDiffOn ℝ D := (h41.2.1 2 le_rfl).2.1
  have hQ : UniqueDiffOn ℝ Q := (s1Region_domain hn (uIn := u1) hΛ).unique
  have hSol := covRestrictBg_in41_qualitative hn hΛ hu1.1 ⟨h41.2.1, h41.2.2.2.2.1⟩
  have hSheet (u : ℝ) (hu : u ∈ Ico u1 0) : (u, b0vC n Λ u) ∈ B0.regionI n Λ u1 := by
    have hK := b0K_pos n hΛ
    have habs : |u| ≤ |uIn| := by
      rw [abs_of_neg hu.2, abs_of_neg (hu1.1.trans_lt hu1.2)]
      linarith only [hu1.1,hu.1]
    have hpow := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg u) habs (by positivity : 0 ≤ b0c n ^ 2 + 1)) hK.le).trans_lt hP1
    have he : |u|^(b0c n^2+2) = |u|^(b0c n^2+1)*|u| := by
      rw [show b0c n^2+2 = (b0c n^2+1)+1 by ring,
        Real.rpow_add (abs_pos.mpr hu.2.ne),Real.rpow_one]
    have hc := mul_lt_mul_of_pos_right hpow (abs_pos.mpr hu.2.ne)
    have hvc : u ≤ b0vC n Λ u := by
      dsimp only [b0vC]
      rw [he]
      rw [abs_of_neg hu.2] at hc ⊢
      nlinarith only [hc]
    exact ⟨hu.1,hu.2,hvc,le_rfl⟩
  have hApprox :
      let θ (S : Set (ℝ × ℝ)) (v : ℝ) :=
        Real.sqrt (r (uCurve (b0c n) Λ v,v)) *
          partialV S φ (uCurve (b0c n) Λ v,v) /
          partialV S r (uCurve (b0c n) Λ v,v)
      let φC := fun u => φ (u,b0vC n Λ u)
      EqOn (phiA (b0c n) Λ (θ (B0.regionI n Λ u1)) φC)
        (phiA (b0c n) Λ (θ (B0.regionI n Λ uIn)) φC) R₁ := by
    intro θ φC p hp
    have hc : 0 < b0c n ^ 2 := sq_pos_of_pos (b0Par_c_pos n hn)
    have hCurve : ∀ t, b0vC n Λ t = vCurve (b0c n) Λ t := by
      intro t
      have hexp : b0c n ^ 2 + 2 = 1 + alphaC (b0c n) / b0c n ^ 2 := by
        rw [alphaC, mul_div_cancel_left₀ _ hc.ne']
        ring
      unfold b0vC vCurve
      rw [hexp, ← neg_mul]
      rfl
    have hθ : EqOn (θ (B0.regionI n Λ u1)) (θ (B0.regionI n Λ uIn))
        (Ico (vCurve (b0c n) Λ u1) 0) := by
      intro v hv
      have hpC := (Riid288.mem_curveC_iff_uCurve hc hΛ hu1.2
        (p := (uCurve (b0c n) Λ v,v))).2 ⟨hv, rfl⟩
      have huC := (Riid288.mem_curveC_iff_vCurve.mp hpC).1
      have he := (Riid288.mem_curveC_iff_vCurve.mp hpC).2
      have hpRI : (uCurve (b0c n) Λ v,v) ∈ B0.regionI n Λ u1 := by
        have hPair : (uCurve (b0c n) Λ v,v) =
            (uCurve (b0c n) Λ v,b0vC n Λ (uCurve (b0c n) Λ v)) :=
          Prod.ext rfl (he.trans (hCurve _).symm)
        rw [hPair]
        exact hSheet _ huC
      dsimp only [θ]
      rw [Model2.partialV_subset hIS hRI' hpRI
        (h31.2.2.2.1.differentiableOn (by simp) _ (hIS hpRI)),
        Model2.partialV_subset hIS hRI' hpRI
          (h31.2.2.1.differentiableOn (by simp) _ (hIS hpRI))]
    have hpC : (p.1,vCurve (b0c n) Λ p.1) ∈ CriticalCollapse.curveC (b0c n) Λ u1 :=
      Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hp.1,hp.2.1⟩,rfl⟩
    have hvLower := ((Riid288.mem_curveC_iff_uCurve hc hΛ hu1.2).1 hpC).1.1
    have hvUpper : vCurve (b0c n) Λ p.1 ≤ p.2 := (hCurve p.1).symm ▸ hp.2.2.1
    unfold phiA
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hvUpper] at hv
    dsimp only [thetaA]
    rw [hθ ⟨hvLower.trans hv.1,hv.2.trans_lt hp.2.2.2⟩]
  refine ⟨h31', fun k hk => Model2.isDoubleNullSolution_mono (h41.1 k hk) hRS hR₁,
    hSol.1, fun p hp => h41.2.2.1 p (hRS hp), ?_, hSol.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u hu
    let f := (![φ, fun p => Real.log (Ω p), r] : Fin 3 → ℝ × ℝ → ℝ) i
    have hSmooth (k : ℕ) (hk : 2 ≤ k) : ContDiffOn ℝ k f (B0.regionI n Λ uIn) ∧
        ContDiffOn ℝ k f R := by
      fin_cases i
      · exact ⟨(h31.1 k hk).2.2.2.2.1, (h41.1 k hk).2.2.2.2.1⟩
      · exact ⟨(h31.1 k hk).2.2.1.log (fun p hp => ((h31.1 k hk).2.2.2.2.2.1 p hp).ne'),
          (h41.1 k hk).2.2.1.log (fun p hp => ((h41.1 k hk).2.2.2.2.2.1 p hp).ne')⟩
      · exact ⟨(h31.1 k hk).2.2.2.1.of_le (by norm_cast; omega),
          (h41.1 k hk).2.2.2.1.of_le (by norm_cast; omega)⟩
    have hi := hSheet u hu
    have hj : (u,b0vC n Λ u) ∈ R₁ := ⟨hu.1,hu.2,le_rfl,b0vC_neg n hΛ hu.2⟩
    have hd₁ := (hSmooth 2 le_rfl).1.differentiableOn (by norm_num) _ (hIS hi)
    have hd₂ := (hSmooth 2 le_rfl).2.differentiableOn (by norm_num) _ (hRS hj)
    have h := h41.2.2.2.1 i u ⟨hu1.1.trans hu.1,hu.2⟩
    change f _ = f _ ∧ partialU _ f _ = partialU _ f _ ∧ partialV _ f _ = partialV _ f _
    rw [Model2.partialU_subset hIS hRI' hi hd₁, Model2.partialU_subset hRS hR₁ hj hd₂,
      Model2.partialV_subset hIS hRI' hi hd₁, Model2.partialV_subset hRS hR₁ hj hd₂]
    exact h
  · have hΩ (k : ℕ) : ContDiffOn ℝ k (fun p => Real.log (ΩV p)) D :=
      ((h41.2.1 (max 2 k) (le_max_left _ _)).2.2.1.of_le (by exact_mod_cast le_max_right 2 k)).log
        (fun p hp => ((h41.2.1 2 le_rfl).2.2.2.2.2.1 p hp).ne')
    have hr (k : ℕ) : ContDiffOn ℝ k rV D := (h41.2.1 (max 2 k) (le_max_left _ _)).2.2.2.1.of_le
      (by exact_mod_cast (show k ≤ max 2 k + 1 by omega))
    have hφ (k : ℕ) : ContDiffOn ℝ k φV D := (h41.2.1 (max 2 k) (le_max_left _ _)).2.2.2.2.1.of_le
      (by exact_mod_cast le_max_right 2 k)
    have smoothU {f : ℝ × ℝ → ℝ} (hf : ∀ k : ℕ, ContDiffOn ℝ k f D) (k : ℕ) :
        ContDiffOn ℝ k (partialU D f) D := Calc.contDiffOn_partialU hD (hf (k + 1))
    have smoothV {f : ℝ × ℝ → ℝ} (hf : ∀ k : ℕ, ContDiffOn ℝ k f D) (k : ℕ) :
        ContDiffOn ℝ k (partialV D f) D := Calc.contDiffOn_partialV hD (hf (k + 1))
    have jetU {f g : ℝ × ℝ → ℝ} (hf : ∀ k : ℕ, ContDiffOn ℝ k f D) (he : EqOn g f Q) :
        EqOn (partialU Q g) (partialU D f) Q := fun p hp =>
      (Calc.partialU_congr he hp).trans
        (Model2.partialU_subset hVS hQ hp ((hf 1).differentiableOn (by norm_num) p (hVS hp)))
    have jetV {f g : ℝ × ℝ → ℝ} (hf : ∀ k : ℕ, ContDiffOn ℝ k f D) (he : EqOn g f Q) :
        EqOn (partialV Q g) (partialV D f) Q := fun p hp =>
      (Calc.partialV_congr he hp).trans
        (Model2.partialV_subset hVS hQ hp ((hf 1).differentiableOn (by norm_num) p (hVS hp)))
    intro p hp
    have hpCurve : (uCurve (b0c n) Λ (-|p.2| ^ (2 * n)), p.2) ∈ Q := by
      rcases hp with ⟨q,hq,rfl⟩
      have hv : b0vOfV n (b0Vchart n q.2) = q.2 := b0vOfV_b0Vchart hn hq.2.2.2
      have hqR : q ∈ CriticalCollapse.regionII (b0c n) Λ u1 :=
        covRegionII_eq_source hn Λ u1 ▸ hq
      have hc := sq_pos_of_pos (b0Par_c_pos n hn)
      have hqC : (uCurve (b0c n) Λ q.2,q.2) ∈ CriticalCollapse.curveC (b0c n) Λ u1 := by
        apply (Riid288.mem_curveC_iff_uCurve hc hΛ hu1.2).2
        have hBase : (q.1, vCurve (b0c n) Λ q.1) ∈ CriticalCollapse.curveC (b0c n) Λ u1 :=
          Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hq.1,hq.2.1⟩,rfl⟩
        exact ⟨⟨((Riid288.mem_curveC_iff_uCurve hc hΛ hu1.2).1 hBase).1.1.trans hqR.2.2.1,
          hq.2.2.2⟩,rfl⟩
      have hq' : (uCurve (b0c n) Λ q.2,q.2) ∈ R₁ := by
        change _ ∈ B0.regionII n Λ u1
        rw [covRegionII_eq_source hn Λ u1]
        obtain ⟨huC, hvEq⟩ := Riid288.mem_curveC_iff_vCurve.mp hqC
        exact ⟨huC.1,huC.2,hvEq.ge,hq.2.2.2⟩
      have hPow (x : ℝ) : -|x| ^ (2 * n) = b0vOfV n x := by
        rw [b0vOfV, show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      change (uCurve (b0c n) Λ (-|b0Vchart n q.2| ^ (2 * n)), b0Vchart n q.2) ∈ Q
      rw [hPow, hv]
      exact ⟨_,hq',rfl⟩
    have h := h41.2.2.2.2.2.1 p (hVS hp)
    have eUφ := jetU hφ (fun _ _ => rfl) hp
    have eVφ := jetV hφ (fun _ _ => rfl) hp
    have eUVφ := jetU (smoothV hφ) (jetV hφ (fun _ _ => rfl)) hp
    have eVVφ := jetV (smoothV hφ) (jetV hφ (fun _ _ => rfl)) hp
    have eUVVφ := jetU (smoothV (smoothV hφ)) (jetV (smoothV hφ) (jetV hφ (fun _ _ => rfl))) hp
    have eVVVφ := jetV (smoothV (smoothV hφ)) (jetV (smoothV hφ) (jetV hφ (fun _ _ => rfl))) hp
    have eUl := jetU hΩ (fun _ _ => rfl) hp
    have eVl := jetV hΩ (fun _ _ => rfl) hp
    have eVlCurve := jetV hΩ (fun _ _ => rfl) hpCurve
    have eUVl := jetU (smoothV hΩ) (jetV hΩ (fun _ _ => rfl)) hp
    have eVVl := jetV (smoothV hΩ) (jetV hΩ (fun _ _ => rfl)) hp
    have eVVVl := jetV (smoothV (smoothV hΩ)) (jetV (smoothV hΩ) (jetV hΩ (fun _ _ => rfl))) hp
    have eUr := jetU hr (fun _ _ => rfl) hp
    have eVr := jetV hr (fun _ _ => rfl) hp
    have eUUr := jetU (smoothU hr) (jetU hr (fun _ _ => rfl)) hp
    have eVVr := jetV (smoothV hr) (jetV hr (fun _ _ => rfl)) hp
    have eUUVr := jetU (smoothU (smoothV hr)) (jetU (smoothV hr) (jetV hr (fun _ _ => rfl))) hp
    have eUVVr := jetU (smoothV (smoothV hr)) (jetV (smoothV hr) (jetV hr (fun _ _ => rfl))) hp
    have eVVVr := jetV (smoothV (smoothV hr)) (jetV (smoothV hr) (jetV hr (fun _ _ => rfl))) hp
    have eVVVVr := jetV (smoothV (smoothV (smoothV hr)))
        (jetV (smoothV (smoothV hr)) (jetV (smoothV hr) (jetV hr (fun _ _ => rfl)))) hp
    dsimp only [Q,D,R₁,R] at eUφ eVφ eUVφ eVVφ eUVVφ eVVVφ eUl eVl eVlCurve eUVl eVVl eVVVl eUr eVr eUUr eVVr eUUVr eUVVr eVVVr eVVVVr
    simpa only [eUφ, eVφ, eUVφ, eVVφ, eUVVφ, eVVVφ, eUl, eVl, eVlCurve, eUVl,
      eVVl, eVVVl, eUr, eVr, eUUr, eVVr, eUUVr, eUVVr, eVVVr, eVVVVr] using h
  · intro p hp
    rw [Model2.partialV_subset hRS hR₁ hp
      ((h41.1 2 le_rfl).2.2.2.1.differentiableOn (by norm_num) _ (hRS hp))]
    exact h41.2.2.2.2.2.2.1 p (hRS hp)
  · intro p hp
    rw [hApprox hp]
    exact h41.2.2.2.2.2.2.2.1 p (hRS hp)
  · intro p hp
    have hpc : p ∈ R₁ := ⟨hp.1, hp.2.1, hp.2.2.ge, hp.2.2 ▸ b0vC_neg n hΛ hp.2.1⟩
    rw [hApprox hpc]
    exact h41.2.2.2.2.2.2.2.2.1 (show p ∈ B0.curveC n Λ uIn from ⟨hu1.1.trans hp.1, hp.2⟩)
  · intro p hp
    have hc : b0c n^2 = (2 * (n : ℝ) - 1) / (2 * n) := b0c_sq_eq n hn
    have hpRV : p ∈ regionIIV n (b0c n) Λ u1 := by
      rcases hp with ⟨q,hq,rfl⟩
      exact ⟨q,covRegionII_eq_source hn Λ u1 ▸ hq,rfl⟩
    have hp1 : u1 ≤ p.1 := by rcases hp with ⟨q,hq,rfl⟩; exact hq.1
    have hRect : regionIIRect n (b0c n) Λ u1 p.1 p.2 = regionIIRect n (b0c n) Λ uIn p.1 p.2 := by
      ext q
      simp only [regionIIRect, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨x,hx,hxq⟩, hq⟩
        exact ⟨⟨x,⟨hu1.1.trans hx.1,hx.2⟩,hxq⟩,hq⟩
      · rintro ⟨⟨x,hx,rfl⟩, hq⟩
        exact ⟨⟨x,⟨hp1.trans hq.1,hx.2⟩,rfl⟩,hq⟩
    let θ (S : Set (ℝ × ℝ)) (v : ℝ) :=
      Real.sqrt (r (uCurve (b0c n) Λ v,v)) *
        partialV S φ (uCurve (b0c n) Λ v,v) / partialV S r (uCurve (b0c n) Λ v,v)
    let ψ (u : ℝ) (q : ℝ × ℝ) := φV q -
      phiA (b0c n) Λ (θ (B0.regionI n Λ u)) (fun t => φ (t,b0vC n Λ t))
        (q.1, -|q.2| ^ (2 * n))
    have he : EqOn (ψ u1) (ψ uIn) (regionIIRect n (b0c n) Λ u1 p.1 p.2) := by
      intro q hq
      rcases hq.1 with ⟨x,hx,rfl⟩
      have hxR : x ∈ R₁ := by
        change x ∈ B0.regionII n Λ u1
        rw [covRegionII_eq_source hn Λ u1]
        exact hx
      have hv : b0vOfV n (b0Vchart n x.2) = x.2 :=
        b0vOfV_b0Vchart hn hx.2.2.2
      have hpv : -|coordV n x.2| ^ (2 * n) = x.2 := by
        calc
          -|coordV n x.2| ^ (2 * n) = b0vOfV n (b0Vchart n x.2) := by
            change -|b0Vchart n x.2| ^ (2 * n) = _
            rw [b0vOfV, show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
          _ = x.2 := hv
      dsimp only [ψ]
      rw [hpv, hApprox hxR]
    have hEnergy := B0ChainC.b0_energy_congr hn hc hΛ hpRV he
    have hOld := h41.2.2.2.2.2.2.2.2.2 p (hVS hp)
    dsimp only at hEnergy hOld ⊢
    rw [hRect] at hEnergy
    have hVcurve : ∀ t, b0VC n Λ t = coordV n (vCurve (b0c n) Λ t) := by
      intro t
      have hcs := sq_pos_of_pos (b0Par_c_pos n hn)
      have hexp : b0c n ^ 2 + 2 = 1 + alphaC (b0c n) / b0c n ^ 2 := by
        rw [alphaC, mul_div_cancel_left₀ _ hcs.ne']
        ring
      unfold b0VC b0vC vCurve
      rw [hexp, ← neg_mul]
      rfl
    simp only [hVcurve, hRect]
    change (∫ W in coordV n (vCurve (b0c n) Λ p.1)..p.2,
        partialV (regionIIRect n (b0c n) Λ uIn p.1 p.2) (ψ u1) (p.1,W)^2) +
      (∫ t in p.1..uCurve (b0c n) Λ (-|p.2|^(2*n)), ∫ W in coordV n (vCurve (b0c n) Λ t)..p.2,
        |t|⁻¹ * partialV (regionIIRect n (b0c n) Λ uIn p.1 p.2) (ψ u1) (t,W)^2) ≤ _
    rw [hEnergy]
    simpa only [hVcurve] using hOld

end CriticalCollapse.FrontierCut
