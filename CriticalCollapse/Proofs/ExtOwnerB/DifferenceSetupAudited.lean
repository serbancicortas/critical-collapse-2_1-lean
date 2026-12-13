module

public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceEdgeJets
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceSmallness
public import CriticalCollapse.Proofs.P5a288.Energies
public import CriticalCollapse.Proofs.Cm232.Residual
public import CriticalCollapse.Proofs.P51x289.Restriction

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P:main-proposition-exterior-region#difference-bootstrap-setup
(source L2196–2204): all four difference bootstrap bounds hold on the
bottom and outgoing data edges, with one independent threshold. The
complete difference-system, both W conclusions and the full delta closure
are retained as predecessor inputs on the common rectangle. Derivatives
stay on that original rectangle, so degenerate bootstrap subrectangles
are included. -/
theorem mainPropositionExteriorRegion_differenceBootstrapSetup_of_endpointClosure
    (n k : ℕ) (Λ κ C_H Cw Mw Caux χ η₁ η₂ η₃ η₄ : ℝ)
    (_hχ : 0 < χ) (_hη₁ : 0 < η₁) (_hη₂ : 0 < η₂) (_hη₄ : 0 < η₄)
    (hgap₁ : χ+η₁ < Elem.b0c n^2+1)
    (hgap₂ : χ+η₂ < Elem.b0c n^2+1)
    (hgap₄ : χ+η₄ < Elem.b0c n^2+1) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1/2 ∧
    ∀ (a0 δ ε T : ℝ), 0 < δ → δ < ε → 0 < ε → a0 < -ε → |a0| ≤ U → 0 < T → T ≤ 1 →
    ∀ b : P51x289.ExteriorBackground k n Λ κ C_H a0,
    ∀ (Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ),
    let Dδ := Icc a0 (-δ) ×ˢ Icc 0 T
    let D := Icc a0 (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let Φ := fun p => φδ p-φε p
    let Δr := fun p => rδ p-rε p
    let ΔΩ := fun p => Ωδ p-Ωε p
    let Δℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    let ψδ := Ren227.renormalizedScalarField k b.domain b.scalar φδ
    IsDoubleNullSolution k Λ Dδ Ωδ rδ φδ →
    IsDoubleNullSolution k Λ D Ωε rε φε →
    (hDifferenceSystem :
    (∀ p, Φ p = φδ p - φε p ∧ Δr p = rδ p - rε p ∧ ΔΩ p = Ωδ p - Ωε p) ∧
    (∀ u ∈ Icc a0 (-ε),
      (∀ j ≤ k, ((partialV D)^[j] Φ) (u,0) = 0) ∧
      (∀ j ≤ k+1, ((partialV D)^[j] Δr) (u,0) = 0) ∧
      (∀ j ≤ k, ((partialV D)^[j] ΔΩ) (u,0) = 0)) ∧
    (∀ V ∈ Icc 0 T, Φ (-ε,V) = Ren227.renormalizedScalarField k b.domain b.scalar φδ (-ε,V)) ∧
    (∀ i : ℕ, i+1 ≤ k → ∀ p ∈ D,
      2 * Cm232.mixedV (Icc a0 (-ε)) D (i+1) Φ p +
        partialU D rδ p / rδ p * ((partialV D)^[i+1] Φ) p +
        partialV D rδ p / rδ p * Cm232.mixedV (Icc a0 (-ε)) D i Φ p =
        ((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) p -
          Cm232.waveCommutator (Icc a0 (-ε)) D rδ Φ i p)) →
    (hP5IMPWδ : ∀ u ∈ Icc a0 (-δ), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV Dδ)^[i] (fun p => Real.log (Ωδ p))) (u,V)-
        ((partialV b.domain)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
      |((partialV Dδ)^[i+1] rδ) (u,V)-((partialV b.domain)^[i+1] b.radius) (u,0)| ≤
        Mw*V*|u|^(((i:ℝ)+2)*w+1)) →
    (hP5IMPWε : ∀ u ∈ Icc a0 (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ωε p))) (u,V)-
        ((partialV b.domain)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
      |((partialV D)^[i+1] rε) (u,V)-((partialV b.domain)^[i+1] b.radius) (u,0)| ≤
        Mw*V*|u|^(((i:ℝ)+2)*w+1)) →
    (hBootstrapClosureδ : Dδ ⊆ Dδ ∧
      (∀ u ∈ Icc a0 (-δ), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV Dδ)^[i+1] rδ) (u,V)-((partialV b.domain)^[i+1] b.radius) (u,0)| ≤ Caux*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV Dδ)^[i] (fun p => Real.log (Ωδ p))) (u,V)-
          ((partialV b.domain)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Caux*V*|u|^(((i:ℝ)+1)*w) ∧
        P5a288.exteriorFluxU Dδ ψδ (-δ) i (u,V) ≤ Caux*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        P5a288.exteriorEnergyV Dδ ψδ (-δ) i (u,V) ≤ Caux*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing {v | (v,V) ∈ Dδ} Dδ rδ ψδ i (u,V)| ≤
          Caux*V*|u|^(((i:ℝ)+2)*w-1))) →
    ∀ u ∈ Icc a0 (-ε), ∀ V ∈ Icc 0 T, V = 0 ∨ u = -ε → ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Δℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      P51x289.incomingDifferenceEnergy D Φ a0 ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) := by
  let w := Elem.b0c n^2+1
  obtain ⟨U₁,hU₁,_hU₁1,hs₁⟩ := P52gData.datar_smallness
    (by dsimp [w]; linarith : 0 < w-χ-η₁) zero_lt_one (2*Mw)
  obtain ⟨U₂,hU₂,_hU₂1,hs₂⟩ := P52gData.datar_smallness
    (by dsimp [w]; linarith : 0 < w-χ-η₂) zero_lt_one (2*Cw)
  obtain ⟨U₄,hU₄,_hU₄1,hs₄⟩ := P52gData.datar_smallness
    (by dsimp [w]; linarith : 0 < 2*(w-χ-η₄)) zero_lt_one Caux
  let U := min (1/2) (min U₁ (min U₂ U₄))
  have hU : 0 < U := lt_min (by norm_num) (lt_min hU₁ (lt_min hU₂ hU₄))
  refine ⟨U,hU,min_le_left _ _,?_⟩
  intro a0 δ ε T hδ hδε hε ha hUin hT hT1 b Ωδ rδ φδ Ωε rε φε
  dsimp only
  intro hsδoriginal hsε hsys hWδoriginal hWε hClosure
  let Dδ := Icc a0 (-δ) ×ˢ Icc 0 T
  let D := Icc a0 (-ε) ×ˢ Icc 0 T
  let Φ := fun p => φδ p-φε p
  let Δr := fun p => rδ p-rε p
  let Δℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
  let ψδ := Ren227.renormalizedScalarField k b.domain b.scalar φδ
  have hk := hsδoriginal.1
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hT)
  have hDD : D ⊆ Dδ := prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
  have hsδ := Model2.isDoubleNullSolution_mono hsδoriginal hDD hD
  have husub : Icc a0 (-ε) ⊆ Icc a0 (-δ) := Icc_subset_Icc le_rfl (by linarith)
  have hεU : ε ≤ U := by
    have ha0 : a0 < 0 := ha.trans (neg_neg_of_pos hε)
    rw [abs_of_neg ha0] at hUin
    linarith
  have hε1 : ε ≤ 1 := (hεU.trans (min_le_left _ _)).trans (by norm_num)
  have hsmall₁ := hs₁ ε hε (hεU.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsmall₂ := hs₂ ε hε (hεU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hsmall₄ := hs₄ ε hε (hεU.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hΦ : ContDiffOn ℝ k Φ D := hsδ.2.2.2.2.1.sub hsε.2.2.2.2.1
  have hlogδ := hsδ.2.2.1.log (fun p hp => (hsδ.2.2.2.2.2.1 p hp).ne')
  have hlogε := hsε.2.2.1.log (fun p hp => (hsε.2.2.2.2.2.1 p hp).ne')
  have hnormalR (j : ℕ) (hj : j ≤ k+1) (p : ℝ × ℝ) (hp : p ∈ D) :=
    Cm232.normal_sub hD j (hsδ.2.2.2.1.of_le (by exact_mod_cast hj))
      (hsε.2.2.2.1.of_le (by exact_mod_cast hj)) hp
  have hnormalL (j : ℕ) (hj : j ≤ k) (p : ℝ × ℝ) (hp : p ∈ D) :=
    Cm232.normal_sub hD j (hlogδ.of_le (by exact_mod_cast hj))
      (hlogε.of_le (by exact_mod_cast hj)) hp
  have hnR (j : ℕ) (hj : j ≤ k+1) := P51x289.normal_subset hDD hD hsδoriginal.2.1 j
    (hsδoriginal.2.2.2.1.of_le (by exact_mod_cast hj))
  have hlogδoriginal := hsδoriginal.2.2.1.log (fun p hp => (hsδoriginal.2.2.2.2.2.1 p hp).ne')
  have hnL (j : ℕ) (hj : j ≤ k) := P51x289.normal_subset hDD hD hsδoriginal.2.1 j
    (hlogδoriginal.of_le (by exact_mod_cast hj))
  have hnφ (j : ℕ) (hj : j ≤ k) := P51x289.normal_subset hDD hD hsδoriginal.2.1 j
    (hsδoriginal.2.2.2.2.1.of_le (by exact_mod_cast hj))
  have hWδ : ∀ u ∈ Icc a0 (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ωδ p))) (u,V)-
        ((partialV b.domain)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
      |((partialV D)^[i+1] rδ) (u,V)-((partialV b.domain)^[i+1] b.radius) (u,0)| ≤
        Mw*V*|u|^(((i:ℝ)+2)*w+1) := by
    intro u hu V hV i hi
    rw [hnL i (by omega) ⟨hu,hV⟩,hnR (i+1) (by omega) ⟨hu,hV⟩]
    exact hWδoriginal u (husub hu) V hV i hi
  let c := fun j u => ((partialV b.domain)^[j] b.scalar) (u,0)
  have hcε := background_scalar_coefficients hε b
  have hcδ := background_scalar_coefficients hδ b
  have hψeq : ψδ = fun p => φδ p-Ren227.taylorVPart k c 0 p := by
    funext p
    rw [Ren227.taylorVPart_eq]
    rfl
  have hnψ (j : ℕ) (hj : j ≤ k) (p : ℝ × ℝ) (hp : p ∈ D) :
      ((partialV D)^[j] ψδ) p = ((partialV Dδ)^[j] ψδ) p := by
    rw [hψeq,Ren227.iterate_partialV_sub_taylor
      (show D ⊆ Icc a0 (-ε) ×ˢ (univ : Set ℝ) from fun p hp => ⟨hp.1,mem_univ _⟩)
      hD hsδ.2.2.2.2.1 c hcε hj hp,
      Ren227.iterate_partialV_sub_taylor
      (show Dδ ⊆ Icc a0 (-δ) ×ˢ (univ : Set ℝ) from fun p hp => ⟨hp.1,mem_univ _⟩)
      hsδoriginal.2.1 hsδoriginal.2.2.2.2.1 c hcδ hj (hDD hp)]
    dsimp only
    rw [hnφ j hj hp]
  have hzero : ∀ u ∈ Icc a0 (-ε), ∀ j ≤ k, ((partialV D)^[j] Φ) (u,0) = 0 :=
    fun u hu j hj => (hsys.2.1 u hu).1 j hj
  have hmixed := difference_mixed_bottom_zero hzero
  have hedge := difference_outgoing_renormalized_jets ha hT hsδ.2.2.2.2.1 hΦ
    (background_scalar_coefficients hε b) hsys.2.2.1
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  intro u hu V hV hdata i hi
  rcases hdata with hVzero | huzero
  · subst V
    have hRzero := (hsys.2.1 u hu).2.1 (i+1) (by omega)
    have hLzero : ((partialV D)^[i] Δℓ) (u,0) = 0 := by
      rw [hnormalL i (by omega) (u,0) ⟨hu,hz⟩]
      have hd := (hWδ u hu 0 hz i hi).1
      have he := (hWε u hu 0 hz i hi).1
      simp only [mul_zero,zero_mul] at hd he
      have hd' := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))
      have he' := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))
      dsimp only
      rw [hd',he',sub_self]
    have hEzero : P51x289.incomingDifferenceEnergy D Φ a0 ε i u 0 = 0 := by
      unfold P51x289.incomingDifferenceEnergy
      have heq : (∫ s in u..(-ε), |s| *(Cm232.mixedV (Icc a0 (-ε)) D i Φ (s,0))^2) =
          ∫ s in u..(-ε), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hu.2] at hs
        dsimp only
        rw [hmixed s ⟨hu.1.trans hs.1,hs.2⟩ i (by omega)]
        simp
      rw [heq]
      simp
    rw [hRzero,hLzero,hEzero]
    simp [P51x289.outgoingDifferenceEnergy]
  · subst u
    have hb : -ε ∈ Icc a0 (-ε) := ⟨ha.le,le_rfl⟩
    have hrawR : |((partialV D)^[i+1] Δr) (-ε,V)| ≤ 2*Mw*V*ε^(((i:ℝ)+2)*w+1) := by
      rw [hnormalR (i+1) (by omega) (-ε,V) ⟨hb,hV⟩]
      have hd := (hWδ (-ε) hb V hV i hi).2
      have he := (hWε (-ε) hb V hV i hi).2
      simp only [abs_neg,abs_of_pos hε] at hd he
      have hh := abs_sub
        (((partialV D)^[i+1] rδ) (-ε,V)-((partialV b.domain)^[i+1] b.radius) (-ε,0))
        (((partialV D)^[i+1] rε) (-ε,V)-((partialV b.domain)^[i+1] b.radius) (-ε,0))
      rw [sub_sub_sub_cancel_right] at hh
      dsimp only
      nlinarith
    have hrawL : |((partialV D)^[i] Δℓ) (-ε,V)| ≤ 2*Cw*V*ε^(((i:ℝ)+1)*w) := by
      rw [hnormalL i (by omega) (-ε,V) ⟨hb,hV⟩]
      have hd := (hWδ (-ε) hb V hV i hi).1
      have he := (hWε (-ε) hb V hV i hi).1
      simp only [abs_neg,abs_of_pos hε] at hd he
      have hh := abs_sub
        (((partialV D)^[i] (fun p => Real.log (Ωδ p))) (-ε,V)-
          ((partialV b.domain)^[i] (fun p => Real.log (b.lapse p))) (-ε,0))
        (((partialV D)^[i] (fun p => Real.log (Ωε p))) (-ε,V)-
          ((partialV b.domain)^[i] (fun p => Real.log (b.lapse p))) (-ε,0))
      rw [sub_sub_sub_cancel_right] at hh
      dsimp only
      nlinarith
    have hRbound := edge_weight_absorption (b := ((i:ℝ)+1)*w+1+η₁)
      hε hV.1 hsmall₁ (by
        rw [show χ+(((i:ℝ)+1)*w+1+η₁)+(w-χ-η₁) = ((i:ℝ)+2)*w+1 by ring]
        exact hrawR)
    have hLbound := edge_weight_absorption (b := (i:ℝ)*w+η₂)
      hε hV.1 hsmall₂ (by
        rw [show χ+((i:ℝ)*w+η₂)+(w-χ-η₂) = ((i:ℝ)+1)*w by ring]
        exact hrawL)
    have hHbound : P51x289.outgoingDifferenceEnergy D Φ ε i (-ε) V ≤
        ε^(2*χ)*V^2*ε^(2*(i:ℝ)*w+2*η₄) := by
      have hf := (P5a288.outgoing_flux_le_energyV Dδ ψδ (b := -δ) (u := -ε)
        (by linarith) hV.1 i).trans ((hClosure.2 (-ε) (husub hb) V hV i hi).2.2.2.1)
      simp only [abs_neg,abs_of_pos hε] at hf
      have heq : P51x289.outgoingDifferenceEnergy D Φ ε i (-ε) V =
          ∫ v in 0..V, (((partialV Dδ)^[i+1] ψδ) (-ε,v))^2 := by
        unfold P51x289.outgoingDifferenceEnergy
        simp only [intervalIntegral.integral_same,add_zero]
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hV.1] at hv
        dsimp only
        rw [hedge v ⟨hv.1,hv.2.trans hV.2⟩ (i+1) (by omega),
          hnψ (i+1) (by omega) (-ε,v) ⟨hb,hv.1,hv.2.trans hV.2⟩]
      rw [heq]
      apply hf.trans
      have he : Caux*V^2*ε^(2*((i:ℝ)+1)*w) =
          (Caux*ε^(2*(w-χ-η₄)))*(ε^(2*χ)*V^2*ε^(2*(i:ℝ)*w+2*η₄)) := by
        rw [show (Caux*ε^(2*(w-χ-η₄)))*(ε^(2*χ)*V^2*ε^(2*(i:ℝ)*w+2*η₄)) =
          Caux*V^2*(ε^(2*(w-χ-η₄))*ε^(2*χ)*ε^(2*(i:ℝ)*w+2*η₄)) by ring,
          ← Real.rpow_add hε,← Real.rpow_add hε]
        congr 2
        ring
      rw [he]
      exact mul_le_of_le_one_left (by positivity) hsmall₄
    simp only [abs_neg,abs_of_pos hε]
    refine ⟨hRbound,hLbound,?_,hHbound⟩
    simp only [P51x289.incomingDifferenceEnergy,intervalIntegral.integral_same]
    positivity

end CriticalCollapse.ExtOwnerB
