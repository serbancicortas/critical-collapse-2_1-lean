module

public import CriticalCollapse.Proofs.BnChainA.JacobianChart
public import CriticalCollapse.Proofs.B0ChainB.SourceInputs
public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem B0.Hyp51 P51x289
open scoped ContDiff

/-- Graph node BN-10#i: derive the actual
closed-interval coordinate bounds and uniform limit from the ENTIRE
B0-IN51 source conclusion, rather than requiring the larger B0-BG export.
All exterior rows and order-zero matching clauses remain in the named
predecessor; no quantitative row fragment replaces that conclusion. -/
theorem bn10i_of_full_exterior_source {n : ℕ} {Λ : ℝ}
    (κ C : ℝ) (hκ : 0 < κ) (hC : 0 < C)
    {uIn V0 : ℝ} {Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
    (hn : 4 ≤ n) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hsmall : |uIn| ≤ min (1/2)
      ((κ/(4*(C*(κ/2))))^(1/(2-b0alpha n))))
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω2 r φ ∧
      EqOn Ω2 Ωminus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn φ φminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) :
    (∃ εStar > 0, ∃ κ₁ > 0, ∃ κ₂ > 0,
      ∀ ε ∈ Ioo 0 εStar, ∀ V ∈ Icc 0 V0,
        HasDerivWithinAt (bnTildeV n uIn V0 Ω2 r ε)
          (bnTildeJacobian n uIn V0 Ω2 r ε V) (Icc 0 V0) V ∧
        κ₁ ≤ derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ∧
        derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ≤ κ₂) ∧
    TendstoUniformlyOn
      (fun ε V => derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V)
      (fun _ => (4:ℝ)^(-(b0c n^2+2))) (𝓝[>] 0) (Icc 0 V0) ∧
    Tendsto (fun ε => bnTildeV n uIn V0 Ω2 r ε V0)
      (𝓝[>] 0) (𝓝 ((4:ℝ)^(-(b0c n^2+2))*V0)) := by
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  have hSol := hB0IN51.1
  have hRows := hB0IN51.2.2.2.2
  have hΩE : ContDiffOn ℝ 3 Ω2 (regionExt uIn V0) := hSol.2.2.1
  have hrE : ContDiffOn ℝ 4 r (regionExt uIn V0) := hSol.2.2.2.1
  have huEvent : ∀ᶠ ε : ℝ in 𝓝[>] 0, uEps ε ∈ Ico uIn 0 := by
    have hu := (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds huIn)
    filter_upwards [hu,self_mem_nhdsWithin] with ε he hε
    exact ⟨he.le,uEps_neg hε⟩
  have hBase : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      κ/(2*C)*|uEps ε|^(b0c n^2+2) ≤
        2*|uEps ε|^(b0c n^2)/(Ω2 (uEps ε,V)/partialV (regionExt uIn V0) r (uEps ε,V)) ∧
      2*|uEps ε|^(b0c n^2)/(Ω2 (uEps ε,V)/partialV (regionExt uIn V0) r (uEps ε,V)) ≤
        2*C^2*|uEps ε|^(b0c n^2+2) := by
    filter_upwards [huEvent] with ε hu V hV
    have hp : (uEps ε,V) ∈ regionExt uIn V0 := ⟨hu.1,hu.2,hV.1,hV.2⟩
    rcases hRows _ hp with ⟨-,-,-,-,-,-,-,-,-,hRv,-,-,hΩlo,hΩhi,-⟩
    have hrhi : partialV (regionExt uIn V0) r (uEps ε,V) ≤
        C*|uEps ε|^(b0c n^2+2) := by
      apply (le_abs_self _).trans
      simpa only [Function.iterate_one,Nat.cast_one,one_mul,add_assoc,one_add_one_eq_two]
        using hRv 1 (by norm_num)
    exact bn10i_base_comparison (abs_pos.mpr hu.2.ne) hκ hC
      hΩlo hΩhi (hExt _ hp).1 hrhi
  have hj : TendstoUniformlyOn (bnTildeJacobian n uIn V0 Ω2 r)
      (fun _ => (4:ℝ)^(-(b0c n^2+2))) (𝓝[>] 0) (Icc 0 V0) :=
    bn10i_uniform_limit_of_comparison (by positivity) (by positivity) hBase
  have hDer : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (bnTildeV n uIn V0 Ω2 r ε)
        (bnTildeJacobian n uIn V0 Ω2 r ε V) (Icc 0 V0) V ∧
      derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V =
        bnTildeJacobian n uIn V0 Ω2 r ε V := by
    filter_upwards [huEvent] with ε hu
    exact bn10i_coordinate_derivative hV0 hu hΩE hrE
      (fun V hV => hSol.2.2.2.2.2.1 _ ⟨hu.1,hu.2,hV.1,hV.2⟩)
      (fun V hV => (hExt _ ⟨hu.1,hu.2,hV.1,hV.2⟩).2.trans_le (hExt _ ⟨hu.1,hu.2,hV.1,hV.2⟩).1)
  have hdj : TendstoUniformlyOn
      (fun ε V => derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V)
      (fun _ => (4:ℝ)^(-(b0c n^2+2))) (𝓝[>] 0) (Icc 0 V0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hj δ hδ,hDer] with ε he hd V hV
    rw [(hd V hV).2]
    exact he V hV
  obtain ⟨ε₀,hε₀,κ₁,hκ₁,κ₂,hκ₂,hBound⟩ := bn10i_positive_bounds_of_uniform_limit hdj
  obtain ⟨ε₁,hε₁,hDiff⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hDer
  have hend : Tendsto (fun ε => bnTildeV n uIn V0 Ω2 r ε V0)
      (𝓝[>] 0) (𝓝 ((4:ℝ)^(-(b0c n^2+2))*V0)) :=
    bn10i_endpoint_limit hV0 (fun ε => by simp [bnTildeV])
      (hDer.mono (fun ε hε V hV => (hε V hV).1)) hj
  refine ⟨⟨min ε₀ ε₁,lt_min hε₀ hε₁,κ₁,hκ₁,κ₂,hκ₂,?_⟩,hdj,hend⟩
  intro ε hε V hV
  have h0 : ε ∈ Ioo 0 ε₀ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have h1 : ε ∈ Ioo 0 ε₁ := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  exact ⟨(hDiff h1 V hV).1,(hBound ε h0 V hV).1,(hBound ε h0 V hV).2⟩

/-- Graph node BN-10#i: the landed full
exterior producer supplies the actual characteristic background, and all
coordinate derivative bounds, uniform convergence and endpoint convergence
are proved for those SAME fields. The ENTIRE IN31/IN41/IN51 construction
is retained in the conclusion. All constants precede the cone and fields;
no named predecessor, comparison bound or limit is assumed. -/
theorem bn10i_from_landed_exterior (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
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
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) ∧
    (∃ εStar > 0, ∃ κ₁ > 0, ∃ κ₂ > 0,
      ∀ ε ∈ Ioo 0 εStar, ∀ V ∈ Icc 0 V₀,
        HasDerivWithinAt (bnTildeV n uIn V₀ Ω2E rE ε)
          (bnTildeJacobian n uIn V₀ Ω2E rE ε V) (Icc 0 V₀) V ∧
        κ₁ ≤ derivWithin (bnTildeV n uIn V₀ Ω2E rE ε) (Icc 0 V₀) V ∧
        derivWithin (bnTildeV n uIn V₀ Ω2E rE ε) (Icc 0 V₀) V ≤ κ₂) ∧
    TendstoUniformlyOn
      (fun ε V => derivWithin (bnTildeV n uIn V₀ Ω2E rE ε) (Icc 0 V₀) V)
      (fun _ => (4:ℝ)^(-(b0c n^2+2))) (𝓝[>] 0) (Icc 0 V₀) ∧
    Tendsto (fun ε => bnTildeV n uIn V₀ Ω2E rE ε V₀)
      (𝓝[>] 0) (𝓝 ((4:ℝ)^(-(b0c n^2+2))*V₀)) := by
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    dsimp [κ]; unfold kappaLN
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  obtain ⟨UE,VE,CI,CH,C,hUE,hVE,hCI,hCH,hC,provide⟩ :=
    B0ChainANinth.b0In51_source n hn Λ hΛ
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let UX := min (1/2) ((κ/(4*(C*(κ/2))))^(1/(2-b0alpha n)))
  have hUX : 0 < UX := by dsimp only [UX]; positivity
  refine ⟨min UE UX,VE,CI,CH,C,lt_min hUE hUX,hVE,hCI,hCH,hC,?_⟩
  intro uIn V₀ hu huIn hV₀ hVstar
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,B,hD,eΩ,er,eφ,Ω2E,rE,φE,hsE,hzero,hrows⟩ :=
    provide uIn V₀ (hu.trans (min_le_left _ _)) huIn hV₀ hVstar
  refine ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,B,hD,eΩ,er,eφ,Ω2E,rE,φE,hsE,hzero,hrows,?_⟩
  have hDE : regionExt uIn V₀=Ico uIn 0 ×ˢ Icc 0 V₀ := by
    ext p
    simp only [regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
    tauto
  have hsE' := hsE
  have hrows' := hrows
  rw [← hDE] at hsE' hrows'
  apply bn10i_of_full_exterior_source κ C hκ hCpos
    (Ωminus := B.lapse) (rminus := B.radius) (φminus := B.scalar) hn huIn hV₀
    (hu.trans (min_le_right _ _))
  refine ⟨hsE',?_,?_,?_,?_⟩
  · intro p hp
    have he : p=(p.1,0) := Prod.ext rfl hp.2.2
    rw [he]; exact (hzero p.1 ⟨hp.1,hp.2.1⟩).1
  · intro p hp
    have he : p=(p.1,0) := Prod.ext rfl hp.2.2
    rw [he]; exact (hzero p.1 ⟨hp.1,hp.2.1⟩).2.1
  · intro p hp
    have he : p=(p.1,0) := Prod.ext rfl hp.2.2
    rw [he]; exact (hzero p.1 ⟨hp.1,hp.2.1⟩).2.2
  · simpa only [neg_div,sub_neg_eq_add] using hrows'

end CriticalCollapse.BnChainA
