module

public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.PhysicalExterior

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set B0 B0x287 B0ChainA B0ChainB B0ChainC DoubleNull Elem P51x289
open scoped ContDiff

/-- Graph node B0-IN51 (BRANCH-ZERO L.146–158). Retain the exterior family
and convergence when assembling the same limit and exterior estimates. -/
private theorem exteriorWithLimits
    (n : ℕ) (hn : 4 ≤ n) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U Vstar C : ℝ, 0 < U ∧ 0 < Vstar ∧ 1 ≤ C ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
    let k : ℕ := 3
    let w := Elem.b0c n^2+1
    let χ := w/6
    let η₄ := 2*w/3
    (hP53GConv : ∀ F : ExteriorAuxiliaryFamily B V₀,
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
    let c := Elem.b0c n
    let α := Elem.b0alpha n
        ∃ F : ExteriorAuxiliaryFamily B V₀, ∃ Ω2E rE φE : ℝ × ℝ → ℝ,
          localCkLimit 3 uIn V₀ F.lapse Ω2E ∧
          localCkLimit 4 uIn V₀ F.radius rE ∧
          localCkLimit 3 uIn V₀ F.scalar φE ∧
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
  obtain ⟨U_A,V_A,hUA,hVA,hfamily⟩ := B0ChainARecovery.Prio5.exteriorAuxiliaryFamily_exists
    n 3 hn (by norm_num) Λ κ C_H hΛ hκ hCH
  obtain ⟨U_E,V_E,A,hUE,hVE,hA,hrows⟩ := B0ChainARecovery.Prio5.p51e3_of_full_convergence
    n 3 hn (by norm_num) Λ κ C_H hΛ hκ hCH
  let C := max A (2*A/κ)
  have hAC : A ≤ C := le_max_left _ _
  have hC : 1 ≤ C := hA.trans hAC
  have hAp : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hrel : A ≤ C*(κ/2) := by
    have hh := mul_le_mul_of_nonneg_right (le_max_right A (2*A/κ)) (show 0 ≤ κ/2 by positivity)
    have he : (2*A/κ)*(κ/2) = A := by field_simp
    exact he ▸ hh
  refine ⟨min U_A U_E,min V_A V_E,C,lt_min hUA hUE,lt_min hVA hVE,hC,?_⟩
  intro uIn V₀ huIn hu hV₀ hV B
  dsimp only
  intro hConv
  obtain ⟨F⟩ := hfamily uIn V₀ (huIn.trans (min_le_left _ _)) hu
    hV₀ (hV.trans (min_le_left _ _)) B
  obtain ⟨Ω2,r,φ,hlimit⟩ :=
    ExtOwnerC.mainPropositionExteriorRegion_convergenceAndLimitSolution_of_inputs
      3 Λ uIn V₀ ((Elem.b0c n^2+1)/6) (2*(Elem.b0c n^2+1)/3)
      B.domain B.lapse B.radius B.scalar F.lapse F.radius F.scalar (hConv F)
  obtain ⟨Ω0,r0,φ0,_hs0,_hO0,hR0,_hP0,_hL0,hpos0,_hjets0⟩ := (hConv F).2.1
  have hpos : ∀ p ∈ exterior uIn V₀, 0 < r p := by
    intro p hp
    have he := localCkLimit_unique hlimit.2.2.1 hR0 hp
    have hpa : 0 < |p.1|/4 := by have := hp.1.2; rw [abs_of_neg this]; linarith
    exact hpa.trans_le ((hpos0 p hp).trans_eq he.symm)
  have hm := exterior_mixed_words hu hV₀ hlimit.1 hpos
  have hb := (hrows uIn V₀ (huIn.trans (min_le_right _ _)) hu hV₀
    (hV.trans (min_le_right _ _)) B F Ω2 r φ hlimit).1
  simp only [exterior, add_assoc, show (1:ℝ)+1=2 by norm_num] at hb
  have widen {x s u : ℝ} (hx : |x| ≤ A*|u|^s) : |x| ≤ C*|u|^s :=
    hx.trans (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg (abs_nonneg u) s))
  have lower {x y : ℝ} (hy : 0 ≤ y) (hx : A⁻¹*y ≤ x) : C⁻¹*y ≤ x :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hAp hAC) hy).trans hx
  refine ⟨F, Ω2, r, φ, hlimit.2.1, hlimit.2.2.1, hlimit.2.2.2.1,
    hlimit.1, hlimit.2.2.2.2.2.2, ?_⟩
  intro p hp
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hb p hp
  refine ⟨lower (abs_nonneg _) h1.1,?_,lower (inv_nonneg.mpr (abs_nonneg _)) h2.1,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,lower (Real.rpow_nonneg (abs_nonneg _) _) ?_,?_,?_,?_,?_⟩
  · exact h1.2.trans (mul_le_mul_of_nonneg_right hAC (abs_nonneg _))
  · exact h2.2.trans (mul_le_mul_of_nonneg_right hAC (inv_nonneg.mpr (abs_nonneg _)))
  · intro j hj hj3; exact widen (h3 j hj hj3)
  · intro j hj hj3
    rw [← (hm.1 j hj hj3 p hp).1]
    exact widen (h4 j hj hj3)
  · simpa only [neg_div,sub_neg_eq_add] using widen h5
  · exact widen h6
  · have hn : 0 ≤ κ/2*|p.1|^(Elem.b0c n^2+2) := by positivity
    rw [abs_of_nonneg hn]
    calc
      _ ≤ A*|p.1|^(Elem.b0c n^2+2)*|p.1|^(2-Elem.b0alpha n) := by
        exact h7
      _ ≤ (C*(κ/2))*|p.1|^(Elem.b0c n^2+2)*|p.1|^(2-Elem.b0alpha n) := by
        gcongr
      _ = _ := by ring
  · intro i hi; exact widen (h8 i hi)
  · have hh := h9 0 (by norm_num)
    rw [hm.2.2 p hp] at hh
    simpa only [Nat.cast_zero,zero_mul,Real.rpow_zero,mul_one] using widen hh
  · intro i hi hi4
    rw [← hm.2.1 i hi hi4 p hp]
    exact widen (h9 i hi4)
  · simpa only [add_sub_cancel_right] using h10.1
  · simpa only [add_sub_cancel_right] using h10.2.trans
      (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg (abs_nonneg _) _))
  · (convert widen h11 using 1; congr 2; ring)
  · intro j hj hj3; exact widen (h12 j hj hj3)
  · intro j hj hj3
    rw [← (hm.1 j hj hj3 p hp).2]
    exact widen (h13 j hj hj3)


/-- Graph node B0-IN51 (BRANCH-ZERO L.146–158). Apply the physical
interior extension and keep the approximants used by its exterior. -/
private theorem physicalExteriorWithLimits
    (n : ℕ) (hn : 4 ≤ n) (Λ C_I : ℝ) (hΛ : Λ < 0) (hCI : 0 < C_I) :
    ∃ U Vstar C_H C : ℝ,
      0 < U ∧ 0 < Vstar ∧ 1 ≤ C_H ∧ 1 ≤ C ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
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
        ∃ F : ExteriorAuxiliaryFamily B V₀, ∃ Ω2E rE φE : ℝ × ℝ → ℝ,
          localCkLimit 3 uIn V₀ F.lapse Ω2E ∧
          localCkLimit 4 uIn V₀ F.radius rE ∧
          localCkLimit 3 uIn V₀ F.scalar φE ∧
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
  obtain ⟨U_H,C_H,hUH,hCH,hBackground⟩ :=
    B0ChainARecovery.Prio5.physicalBackground_of_full_in41 n hn Λ C_I hΛ hCI
  have hκ : 0 < kappaLN n (b0c n) Λ := by
    unfold kappaLN
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  obtain ⟨U_E,Vstar,C,hUE,hVstar,hC,hExterior⟩ :=
    exteriorWithLimits n hn Λ (kappaLN n (b0c n) Λ) C_H hΛ hκ hCH
  let wP := b0c n^2+1
  let UP := (1/(2*b0K n Λ))^(1/wP)
  have hK : 0 < b0K n Λ := b0K_pos n hΛ
  have hwP : 0 < wP := by dsimp [wP]; positivity
  have hbase : 0 < 1/(2*b0K n Λ) := by positivity
  have hUP : 0 < UP := Real.rpow_pos_of_pos hbase _
  have heq : UP^wP = 1/(2*b0K n Λ) := by
    dsimp only [UP]
    simpa only [one_div] using Real.rpow_inv_rpow hbase.le hwP.ne'
  refine ⟨min UP (min U_H U_E),Vstar,C_H,C,
    lt_min hUP (lt_min hUH hUE),hVstar,hCH,hC,?_⟩
  intro uIn V₀ hu huIn hV₀ hV ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41
  have hP1 : b0K n Λ * |uIn|^(b0c n^2+1) < 1 := by
    have hp := Real.rpow_le_rpow (abs_nonneg uIn)
      (hu.trans (min_le_left _ _)) hwP.le
    rw [heq] at hp
    have hm := mul_le_mul_of_nonneg_left hp hK.le
    have hh : b0K n Λ * (1/(2*b0K n Λ)) = 1/2 := by field_simp
    rw [hh] at hm
    exact hm.trans_lt (by norm_num)
  dsimp only
  intro hConv
  obtain ⟨B,hD,eΩ,er,eφ⟩ := hBackground uIn huIn
    (hu.trans ((min_le_right _ _).trans (min_le_left _ _))) hP1
    ΩI rI φI ΩII rII φII ΩV rV φV hB0In31 hB0In41
  obtain ⟨F,Ω2,r,φ,hΩlim,hRlim,hΦlim,hs,hzero,hrows⟩ := hExterior uIn V₀
    (hu.trans ((min_le_right _ _).trans (min_le_right _ _))) huIn hV₀ hV B (hConv B)
  exact ⟨B,hD,eΩ,er,eφ,F,Ω2,r,φ,hΩlim,hRlim,hΦlim,hs,hzero,hrows⟩


/-- Transfer the exterior limit through equality on each compact
rectangle (TeX L.2288). The iterated derivatives are within the rectangle. -/
private theorem localCkLimit_eqOn {m : ℕ} {uIn V₀ : ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (h : localCkLimit m uIn V₀ F f) (he : EqOn f g (exterior uIn V₀)) :
    localCkLimit m uIn V₀ F g := by
  intro ε hε hεu j hj
  apply (h ε hε hεu j hj).congr_right
  have hsub : exteriorAux uIn ε V₀ ⊆ exterior uIn V₀ := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans_lt (neg_neg_of_pos hε)⟩, hp.2⟩
  intro p hp
  exact iteratedFDerivWithin_congr (he.mono hsub) hp j

/-- Graph node B0-BG (BRANCH-ZERO L.188–195), retaining the exterior
approximants to the very fields pasted into the background. All background
conditions are witnessed on every allowed cone and width. -/
theorem b0Bg_source_with_exterior_limits (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar C C_I C_H : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < C ∧ 0 < C_I ∧ 1 ≤ C_H ∧
      let κ := kappaLN n (b0c n) Λ
      ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      ∃ B : ExteriorBackground 3 n Λ κ C_H uIn,
      ∃ F : ExteriorAuxiliaryFamily B V0,
      localCkLimit 3 uIn V0 F.lapse Ω2 ∧
      localCkLimit 4 uIn V0 F.radius r ∧
      localCkLimit 3 uIn V0 F.scalar φ ∧
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => r (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u',p.2) * r (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ r (toUV n p)) ∧
    (∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
    ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1,0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF uIn r Vflat / 2
      let rBg := gaugeF uIn r V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n uIn V0 r φ ρ =
        φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n uIn V0 r φ) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω2 p / dV r p
      let logQ := fun p => Real.log (Ω2 p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φ leading asymptotic`
        |dU φ p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φ II`
        |dV φ p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV r)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |r p+p.1/2| ≤ C_I*|p.1|^((b0c n)^(2 : ℕ)+2) ∧
        |dU r p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV r p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c n) Λ v,v)
         Real.sqrt (r (toUV n p))*partialV RI (φ ∘ toUV n) p /
           partialV RI (r ∘ toUV n) p
       let phiC := fun u => φ (u,b0VC n Λ u)
       let approx := phiA (b0c n) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φ p-approx (p.1,b0vOfV n p.2)
       (∀ p ∈ D,
         |approx (p.1,b0vOfV n p.2)+b0c n*Real.log (-p.1)-2*b0c n*Real.log 2| ≤
           C_I*|p.1|^(2-b0alpha n) ∧
         let E := regionIIRect n (b0c n) Λ uIn p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico uIn 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))) := by
  obtain ⟨UI,hUI,C_I,hCI,hInterior⟩ := b0In41_retained_source n hn Λ hΛ
  obtain ⟨UE,Vstar,CH,CE,hUE,hVstar,hCH,hCE,hExterior⟩ :=
    physicalExteriorWithLimits n hn Λ C_I hΛ hCI
  have hCEpos : 0 < CE := lt_of_lt_of_le zero_lt_one hCE
  obtain ⟨US,hUS,hSol⟩ := b0Sol_withAgreements_of_full_in41_in51 n hn Λ C_I CE hΛ hCI
  let w := b0c n^2+1
  let UP := (1/(2*b0K n Λ))^(1/w)
  have hK : 0 < b0K n Λ := b0K_pos n hΛ
  have hw : 0 < w := by dsimp [w]; positivity
  have hb : 0 < 1/(2*b0K n Λ) := by positivity
  have hUP : 0 < UP := Real.rpow_pos_of_pos hb _
  have hpow : UP^w = 1/(2*b0K n Λ) := by
    dsimp only [UP]
    simpa only [one_div] using Real.rpow_inv_rpow hb.le hw.ne'
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    dsimp [κ]
    unfold kappaLN
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  let Uκ := min (1 / 2) ((κ / (4 * (CE * (κ / 2)))) ^ (1 / (2 - b0alpha n)))
  have hUκ : 0 < Uκ := b0Extpos_threshold_pos n κ CE hκ hCEpos
  obtain ⟨UC,hUC,VC,hVC,hConvergence⟩ := B0ChainANinth.b0_convergence_source n hn Λ CH hΛ hCH
  let Ubase := min UP (min UE US)
  have hUbase : 0 < Ubase := lt_min hUP (lt_min hUE hUS)
  refine ⟨min UI (min UC (min Uκ Ubase)),min Vstar VC,CE,C_I,CH,
    lt_min hUI (lt_min hUC (lt_min hUκ hUbase)),lt_min hVstar hVC,hCEpos,hCI,hCH,?_⟩
  dsimp only
  intro uIn V₀ huAll huIn hV₀ hV
  have huI : |uIn| ≤ UI := huAll.trans (min_le_left _ _)
  have huC : |uIn| ≤ UC := huAll.trans ((min_le_right _ _).trans (min_le_left _ _))
  have husmall : |uIn| ≤ Uκ := huAll.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hu : |uIn| ≤ Ubase := huAll.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have huInterior : uIn ∈ Ico (-UI) 0 := by
    refine ⟨?_,huIn⟩
    rw [abs_of_neg huIn] at huI
    linarith
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,hTable,hB0In31,hB0In41⟩ := hInterior uIn huInterior
  have hConv := hConvergence uIn V₀ huC huIn hV₀ (hV.trans (min_le_right _ _))
  have hVE : V₀ ≤ Vstar := hV.trans (min_le_left _ _)
  have hP1 : b0K n Λ * |uIn|^(b0c n^2+1) < 1 := by
    have hp := Real.rpow_le_rpow (abs_nonneg uIn) (hu.trans (min_le_left _ _)) hw.le
    rw [hpow] at hp
    have hm := mul_le_mul_of_nonneg_left hp hK.le
    have he : b0K n Λ * (1/(2*b0K n Λ)) = 1/2 := by field_simp
    rw [he] at hm
    exact hm.trans_lt (by norm_num)
  have huE : |uIn| ≤ UE := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huS : |uIn| ≤ US := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Ωb,rb,φb,he,hs,hConsumer⟩ := hSol uIn huIn huS hP1 V₀ hV₀
    ΩI rI φI ΩI rI φI ΩV rV φV hB0In31 hB0In41
  obtain ⟨B,hD,eΩ,er,eφ,F,ΩE,rE,φE,hΩlim,hRlim,hΦlim,hsE,hzero,hrows⟩ :=
    hExterior uIn V₀ huE huIn hV₀ hVE
      ΩI rI φI ΩI rI φI ΩV rV φV hB0In31 hB0In41 hConv
  have hsB : IsDoubleNullSolution 3 Λ
      (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) B.lapse B.radius B.scalar := by
    rw [← hD]
    exact B.solution
  have eo := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.1.continuousOn hs.2.2.1.continuousOn
    (fun p hp => (eΩ hp).trans (he.1 hp).symm)
  have er' := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.2.1.continuousOn hs.2.2.2.1.continuousOn
    (fun p hp => (er hp).trans (he.2.1 hp).symm)
  have ep := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.2.2.1.continuousOn hs.2.2.2.2.1.continuousOn
    (fun p hp => (eφ hp).trans (he.2.2 hp).symm)
  have hZero : ∀ u ∈ Ico uIn 0,
      ΩE (u,0) = Ωb (u,0) ∧ rE (u,0) = rb (u,0) ∧ φE (u,0) = φb (u,0) := by
    intro u hu
    have hp : (u,0) ∈ toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn :=
      Or.inr ⟨hu.1,hu.2,rfl⟩
    exact ⟨(hzero u hu).1.trans (eo hp),
      (hzero u hu).2.1.trans (er' hp),(hzero u hu).2.2.trans (ep hp)⟩
  have hDE : regionExt uIn V₀ = Ico uIn 0 ×ˢ Icc 0 V₀ := by
    ext p
    simp only [regionExt, mem_ofPred_eq, mem_prod, mem_Ico, mem_Icc]
    tauto
  have hsExt : IsDoubleNullSolution 3 Λ (regionExt uIn V₀) ΩE rE φE := by
    rw [hDE]
    exact hsE
  obtain ⟨Ω2,r,φ,eII,ePaper,hAgreement,hSOL⟩ := hConsumer ΩE rE φE ⟨hsE,hZero,hrows⟩

  have heE : EqOn Ω2 ΩE (regionExt uIn V₀) ∧
      EqOn r rE (regionExt uIn V₀) ∧ EqOn φ φE (regionExt uIn V₀) := by
    rw [hDE]
    exact hAgreement
  have hIN51 : (
      IsDoubleNullSolution 3 Λ (regionExt uIn V₀) Ω2 r φ ∧
      EqOn Ω2 Ω2 (coneC0minus uIn) ∧ EqOn r r (coneC0minus uIn) ∧
      EqOn φ φ (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V₀,
        CE⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V₀) φ p| ∧
        |partialU (regionExt uIn V₀) φ p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j] φ) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j - 1]
            (partialU (regionExt uIn V₀) (partialV (regionExt uIn V₀) φ))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V₀) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V₀) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          CE * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V₀))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V₀) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V₀))^[i - 1]
            (partialU (regionExt uIn V₀) (partialV (regionExt uIn V₀) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V₀) Ω2 p| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j - 1]
            (partialU (regionExt uIn V₀)
              (partialV (regionExt uIn V₀) (fun q => Real.log (Ω2 q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))) := by
    refine ⟨GarfProv.solution_congr heE.1 heE.2.1 heE.2.2 hsExt,
      (fun _ _ => rfl),(fun _ _ => rfl),(fun _ _ => rfl),?_⟩
    apply b0In51_rows_congr heE.1 heE.2.1 heE.2.2
    simpa only [hDE,neg_div,sub_neg_eq_add,Nat.reduceAdd,κ] using hrows
  refine ⟨Ω2, r, φ, B, F, ?_, ?_, ?_, ?_⟩
  · apply localCkLimit_eqOn hΩlim
    simpa only [hDE, exterior] using heE.1.symm
  · apply localCkLimit_eqOn hRlim
    simpa only [hDE, exterior] using heE.2.1.symm
  · apply localCkLimit_eqOn hΦlim
    simpa only [hDE, exterior] using heE.2.2.symm
  · exact b0Bg_selected_of_inputs n hn Λ hΛ κ CE C_I hκ hCEpos hCI huIn hV₀
      husmall hP1 hB0In41 hTable eII ePaper hSOL hIN51


end CriticalCollapse.BnChainB
