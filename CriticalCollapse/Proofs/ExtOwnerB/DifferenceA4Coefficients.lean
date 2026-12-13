module

public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceA4Source
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceA4Induction
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceEnergy
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceSourceRegular
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceEdgeJets
public import CriticalCollapse.Proofs.P51x289.Restriction
public import CriticalCollapse.Proofs.P5a288.Energies
public import CriticalCollapse.Proofs.Cm232.Residual

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Analytic A4 improvement helper (P51-P52-IMPROVE section 4):
only the logarithmic coefficients actually consumed by EE1/EE2 are needed.
This is an internal helper for the actual-family export; it makes no
claim to be the full LR predecessor. All other predecessor conclusions
are preserved, including the complete D-PRE conclusion. -/
theorem difference_a4_of_coefficient_bounds
    (n k : ℕ) (hn : 4 ≤ n) (Λ κ C_H C_PA L C_D Caux : ℝ)
    (hκ : 0 < κ) (hPA : 0 ≤ C_PA) (hL : 0 ≤ L) (hCD : 0 ≤ C_D) (haux : 0 ≤ Caux) :
    ∃ K U : ℝ, 0 < K ∧ 0 < U ∧ U ≤ 1 ∧
    ∀ (a₀ a δ ε T t χ η₁ η₂ η₃ η₄ : ℝ),
    0 < δ → δ < ε → 0 < ε → a₀ < -ε → |a₀| ≤ U → 0 < T → T ≤ 1 →
    a ∈ Icc a₀ (-ε) → t ∈ Icc 0 T →
    0 < χ → 0 < η₁ → η₁ < η₂ → η₂ < η₄ → 0 < η₃ → η₃ < η₄ →
    η₄ < Elem.b0c n^2+1-χ →
    ∀ b : P51x289.ExteriorBackground k n Λ κ C_H a₀,
    ∀ (Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ),
    let Dδ := Icc a₀ (-δ) ×ˢ Icc 0 T
    let D := Icc a₀ (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let Φ := fun p => φδ p-φε p
    let Δr := fun p => rδ p-rε p
    let ΔΩ := fun p => Ωδ p-Ωε p
    let Δℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    let ψδ := Ren227.renormalizedScalarField k b.domain b.scalar φδ
    let F := Cm232.differenceForcing D rδ rε φε
    IsDoubleNullSolution k Λ Dδ Ωδ rδ φδ →
    IsDoubleNullSolution k Λ D Ωε rε φε →
    (hP52GPAδ : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T,
      |partialV D rδ (u,V)-(κ/2)*|u|^(w+1)| ≤ C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
      |rδ (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
      |u|/4 ≤ rδ (u,V) ∧ rδ (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV D)^[i+1] rδ) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] rδ) (u,V)-((partialV b.domain)^[i] b.radius) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
      (C_PA⁻¹*|u|^(w-1) ≤ Ωδ (u,V) ∧ Ωδ (u,V) ≤ C_PA*|u|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV D)^[j] (fun p => Real.log (Ωδ p))) (u,V)| ≤ C_PA*|u|^((j:ℝ)*w)) ∧
      |partialU D rδ (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU D ((partialV D)^[i] rδ) (u,V)-partialU b.domain ((partialV b.domain)^[i] b.radius) (u,0)| ≤
          C_PA*V*|u|^(((i:ℝ)+1)*w))) →
    (hP52GPAε : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T,
      |partialV D rε (u,V)-(κ/2)*|u|^(w+1)| ≤ C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
      |rε (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
      |u|/4 ≤ rε (u,V) ∧ rε (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV D)^[i+1] rε) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] rε) (u,V)-((partialV b.domain)^[i] b.radius) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
      (C_PA⁻¹*|u|^(w-1) ≤ Ωε (u,V) ∧ Ωε (u,V) ≤ C_PA*|u|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV D)^[j] (fun p => Real.log (Ωε p))) (u,V)| ≤ C_PA*|u|^((j:ℝ)*w)) ∧
      |partialU D rε (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU D ((partialV D)^[i] rε) (u,V)-partialU b.domain ((partialV b.domain)^[i] b.radius) (u,0)| ≤
          C_PA*V*|u|^(((i:ℝ)+1)*w))) →
    (hLogCoefficients : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T,
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun p => Real.log (rδ p))) (u,V)| ≤ L*|u|^((j:ℝ)*w)) ∧
      (∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] (fun p => Real.log (rδ p))) (u,V)| ≤ L*|u|^((j:ℝ)*w-1))) →
    (hDifferenceSystem :
    (∀ p, Φ p = φδ p - φε p ∧ Δr p = rδ p - rε p ∧ ΔΩ p = Ωδ p - Ωε p) ∧
    (∀ u ∈ Icc a₀ (-ε),
      (∀ j ≤ k, ((partialV D)^[j] Φ) (u,0) = 0) ∧
      (∀ j ≤ k+1, ((partialV D)^[j] Δr) (u,0) = 0) ∧
      (∀ j ≤ k, ((partialV D)^[j] ΔΩ) (u,0) = 0)) ∧
    (∀ V ∈ Icc 0 T, Φ (-ε,V) = Ren227.renormalizedScalarField k b.domain b.scalar φδ (-ε,V)) ∧
    (∀ i : ℕ, i+1 ≤ k → ∀ p ∈ D,
      2 * Cm232.mixedV (Icc a₀ (-ε)) D (i+1) Φ p +
        partialU D rδ p / rδ p * ((partialV D)^[i+1] Φ) p +
        partialV D rδ p / rδ p * Cm232.mixedV (Icc a₀ (-ε)) D i Φ p =
        ((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) p -
          Cm232.waveCommutator (Icc a₀ (-ε)) D rδ Φ i p)) →
    (hBootstrapClosureδ : Dδ ⊆ Dδ ∧
      (∀ u ∈ Icc a₀ (-δ), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV Dδ)^[i+1] rδ) (u,V)-((partialV b.domain)^[i+1] b.radius) (u,0)| ≤ Caux*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV Dδ)^[i] (fun p => Real.log (Ωδ p))) (u,V)-
          ((partialV b.domain)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Caux*V*|u|^(((i:ℝ)+1)*w) ∧
        P5a288.exteriorFluxU Dδ ψδ (-δ) i (u,V) ≤ Caux*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        P5a288.exteriorEnergyV Dδ ψδ (-δ) i (u,V) ≤ Caux*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing {v | (v,V) ∈ Dδ} Dδ rδ ψδ i (u,V)| ≤
          Caux*V*|u|^(((i:ℝ)+2)*w-1))) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Δℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      P51x289.incomingDifferenceEnergy D Φ a₀ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    (hP53GDPRE : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i] Δr) (u,V)| ≤ C_D*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] ΔΩ) (u,V)| ≤ C_D*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a₀ (-ε)) D i Δr (u,V)| ≤ C_D*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] F) (u,V)| ≤ C_D*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤
        K*ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)) ∧
    (K*(|a₀|^(2*(w-χ-η₄))+|a₀|^(η₄-η₃)+|a₀|^(w-χ-η₂)+
      |a₀|^(η₄-η₂)+|a₀|^(η₂-η₁)+|a₀|^w) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤
        (1/2:ℝ)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) := by
  obtain ⟨E,U,hE,hU,hU1,henergy⟩ := difference_energy_estimates n k hn κ C_PA hκ hPA
  let R := 1+E*(Caux+1+2*C_D^2+8*(k:ℝ)^2*((2:ℝ)^k)^2*L^2)
  have hR : 1 ≤ R := by dsimp [R]; nlinarith [mul_nonneg hE.le (show 0 ≤ Caux+1+2*C_D^2+8*(k:ℝ)^2*((2:ℝ)^k)^2*L^2 by positivity)]
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  refine ⟨R^k,U,pow_pos hRpos k,hU,hU1,?_⟩
  intro a₀ a δ ε T t χ η₁ η₂ η₃ η₄ hδ hδε hε ha₀ ha₀U hT hT1 ha ht
    hχ hη₁ _hη₁₂ _hη₂₄ hη₃ _hη₃₄ hη₄w b Ωδ rδ φδ Ωε rε φε
  dsimp only
  intro hsδoriginal hsε hpaδ hpaε hlr hsys hclosure hboot hpre
  let Dδ := Icc a₀ (-δ) ×ˢ Icc 0 T
  let D := Icc a₀ (-ε) ×ˢ Icc 0 T
  let Φ := fun p => φδ p-φε p
  let ψδ := Ren227.renormalizedScalarField k b.domain b.scalar φδ
  let w := Elem.b0c n^2+1
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc ha₀).prod (uniqueDiffOn_Icc hT)
  have hDD : D ⊆ Dδ := prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
  have hsδ := Model2.isDoubleNullSolution_mono hsδoriginal hDD hD
  have hk := hsδ.1
  have hΦ : ContDiffOn ℝ k Φ D := hsδ.2.2.2.2.1.sub hsε.2.2.2.2.1
  have huQ (u : ℝ) (hu : u ∈ Icc a (-ε)) : u ∈ Icc a₀ (-ε) := ⟨ha.1.trans hu.1,hu.2⟩
  have hVQ (V : ℝ) (hV : V ∈ Icc 0 t) : V ∈ Icc 0 T := ⟨hV.1,hV.2.trans ht.2⟩
  have hx (u : ℝ) (hu : u ∈ Icc a₀ (-ε)) : 0 < |u| ∧ |u| ≤ |a₀| ∧ ε ≤ |u| := by
    have hu0 : u < 0 := hu.2.trans_lt (neg_neg_of_pos hε)
    have ha00 : a₀ < 0 := ha₀.trans (neg_neg_of_pos hε)
    refine ⟨abs_pos.mpr hu0.ne,?_,?_⟩
    · rw [abs_of_neg hu0,abs_of_neg ha00]; linarith [hu.1]
    · rw [abs_of_neg hu0]; linarith [hu.2]
  have hrδ : ∀ p ∈ D, 0 < rδ p := fun p hp =>
    (div_pos (hx p.1 hp.1).1 (by norm_num)).trans_le (hpaδ p.1 hp.1 p.2 hp.2).2.2.1
  have hrε : ∀ p ∈ D, 0 < rε p := fun p hp =>
    (div_pos (hx p.1 hp.1).1 (by norm_num)).trans_le (hpaε p.1 hp.1 p.2 hp.2).2.2.1
  have hlog := hsδ.2.2.2.1.log (fun p hp => (hrδ p hp).ne')
  have hF := difference_forcing_regular hsδ hsε hrδ hrε
  have hw : 1 ≤ w := by dsimp [w]; nlinarith [sq_nonneg (Elem.b0c n)]
  have hnφ (j : ℕ) (hj : j ≤ k) := P51x289.normal_subset hDD hD hsδoriginal.2.1 j
    (hsδoriginal.2.2.2.2.1.of_le (by exact_mod_cast hj))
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
      (show D ⊆ Icc a₀ (-ε) ×ˢ (univ : Set ℝ) from fun p hp => ⟨hp.1,mem_univ _⟩)
      hD hsδ.2.2.2.2.1 c hcε hj hp,
      Ren227.iterate_partialV_sub_taylor
      (show Dδ ⊆ Icc a₀ (-δ) ×ˢ (univ : Set ℝ) from fun p hp => ⟨hp.1,mem_univ _⟩)
      hsδoriginal.2.1 hsδoriginal.2.2.2.2.1 c hcδ hj (hDD hp)]
    dsimp only
    rw [hnφ j hj hp]
  have hedge := difference_outgoing_renormalized_jets ha₀ hT hsδ.2.2.2.2.1 hΦ
    (background_scalar_coefficients hε b) hsys.2.2.1
  have hraw : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤
        R^k*ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ) := by
    intro u hu V hV
    have huB := huQ u hu
    have hVB := hVQ V hV
    have hV01 : V ∈ Icc 0 1 := ⟨hV.1,hVB.2.trans hT1⟩
    have hx1 := (hx u huB).2.1.trans (ha₀U.trans hU1)
    have hRsub : Icc u (-ε) ×ˢ Icc 0 V ⊆ D :=
      fun p hp => ⟨⟨huB.1.trans hp.1.1,hp.1.2⟩,hp.2.1,hp.2.2.trans hVB.2⟩
    have hmajor : ∀ i ≤ k-1, P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤
        R^(i+1)*(ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)) := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        let A := ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)
        have hA : 0 ≤ A := by dsimp [A]; positivity
        have hout : (∫ v in 0..V, (((partialV D)^[i+1] Φ) (-ε,v))^2) ≤ Caux*A := by
          have hb : -ε ∈ Icc a₀ (-ε) := ⟨ha₀.le,le_rfl⟩
          have hf := (P5a288.outgoing_flux_le_energyV Dδ ψδ (b := -δ) (u := -ε)
            (by linarith) hV.1 i).trans ((hclosure.2 (-ε) ⟨ha₀.le,by linarith⟩ V hVB i hi).2.2.2.1)
          simp only [abs_neg,abs_of_pos hε] at hf
          have heq : (∫ v in 0..V, (((partialV D)^[i+1] Φ) (-ε,v))^2) =
              ∫ v in 0..V, (((partialV Dδ)^[i+1] ψδ) (-ε,v))^2 := by
            apply intervalIntegral.integral_congr
            intro v hv
            rw [uIcc_of_le hV.1] at hv
            dsimp only
            rw [hedge v ⟨hv.1,hv.2.trans hVB.2⟩ (i+1) (by omega),
              hnψ (i+1) (by omega) (-ε,v) ⟨hb,hv.1,hv.2.trans hVB.2⟩]
          rw [heq]
          apply hf.trans
          have hp := epsilon_weight_bound (χ := 2*χ) hε (hx u huB).2.2
            (show 2*χ ≤ 2*((i:ℝ)+1)*w by
              have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
              have hχw : χ ≤ w := by dsimp [w]; linarith
              nlinarith [mul_nonneg hi0 (zero_le_one.trans hw)])
          have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ Caux*V^2 by positivity)
          dsimp only [A]
          convert hh using 1; ring
        have hIn := difference_weighted_incoming_bulk hε ha₀ huB hVB (zero_le_one.trans hw) (by omega : i+1 ≤ k) hD hΦ
          (fun v hv => (hboot u hu v ⟨hv.1,hv.2.trans hV.2⟩ i hi).2.2.1)
        have hInA := hIn.trans (difference_cubic_scale_bound hε.le hV01 (hx u huB).1 hx1
          (show 2*((i:ℝ)+1)*w-2*χ ≤ 2*((i:ℝ)+1)*w+2*η₃ by linarith))
        have hSource := difference_a4_source_bound hε ha₀ huB hVB hV01.2 hx1 hw hχ.le hη₁.le hη₃.le hL hCD
          (show 0 ≤ R^i by positivity) (by omega : i+1 ≤ k) hD hΦ hlog
          ((Calc.contDiffOn_iterate_partialV hD i 0 (hF.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn.mono hRsub)
          (fun v hv m hm => (hboot u hu v ⟨hv.1,hv.2.trans hV.2⟩ m hm).2.2.1)
          (by
            intro m hm
            have hh := ih m hm (by omega)
            apply hh.trans
            have hp := pow_le_pow_right₀ hR (by omega : m+1 ≤ i)
            convert mul_le_mul_of_nonneg_right hp
              (show 0 ≤ ε^(2*χ)*V^2*|u|^(2*((m:ℝ)+1)*w-2*χ) by positivity) using 1; ring)
          (fun s hs v hv j hj => (hlr s ⟨huB.1.trans hs.1,hs.2⟩ v ⟨hv.1,hv.2.trans hVB.2⟩).2 j hj)
          (fun s hs v hv j hj hjk => (hlr s ⟨huB.1.trans hs.1,hs.2⟩ v ⟨hv.1,hv.2.trans hVB.2⟩).1 j hj hjk)
          (fun s hs v hv => (hpre s ⟨hu.1.trans hs.1,hs.2⟩ v ⟨hv.1,hv.2.trans hV.2⟩ i hi).2.2.2)
        have he := (henergy a₀ ε T Λ hε ha₀ hT ha₀U Ωδ rδ φδ Ωε rε φε hsδ hsε hrδ hrε
          (fun p hp => ⟨(hpaδ p.1 hp.1 p.2 hp.2).1,(hpaδ p.1 hp.1 p.2 hp.2).2.1⟩)
          (fun p hp => (hpaδ p.1 hp.1 p.2 hp.2).2.2.2.2.2.2.2.1) i hi u huB V hVB).1
        have hUc := (Calc.contDiffOn_partialU hD (Calc.contDiffOn_iterate_partialV hD i 1
          (hΦ.of_le (by exact_mod_cast (show 1+i ≤ k by omega))))).continuousOn.mono hRsub
        have hweight : ContinuousOn (fun p : ℝ × ℝ => |p.1|^(2*w+1)) (Icc u (-ε) ×ˢ Icc 0 V) :=
          continuous_fst.abs.continuousOn.rpow_const
            (fun p hp => Or.inl (abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hε)).ne).ne')
        have hG : ContinuousOn (fun p => ((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) p-
            Cm232.waveCommutator (Icc a₀ (-ε)) D rδ Φ i p) (Icc u (-ε) ×ˢ Icc 0 V) := by
          apply ((Calc.contDiffOn_iterate_partialV hD i 0
            (hF.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn.mono hRsub).sub
          exact (difference_wave_commutator_continuous ha₀ (by omega : i+1 ≤ k) hD hΦ hlog).mono hRsub
        have hadd := rectangle_integral_add
          (f := fun p => |p.1|^(2*w+1)*(partialU D ((partialV D)^[i] Φ) p)^2)
          (g := fun p => |p.1| *(((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) p-
            Cm232.waveCommutator (Icc a₀ (-ε)) D rδ Φ i p)^2)
          hu.2 hV.1 (hweight.mul (hUc.pow 2)) (continuous_fst.abs.continuousOn.mul (hG.pow 2))
        rw [hadd] at he
        apply difference_a4_induction_step hE.le haux hA (by omega : i ≤ k)
        dsimp only [R]
        apply he.trans
        convert mul_le_mul_of_nonneg_left (add_le_add hout (add_le_add hInA hSource)) hE.le using 1; ring
    intro i hi
    apply (hmajor i hi).trans
    have hp := pow_le_pow_right₀ hR (by omega : i+1 ≤ k)
    convert mul_le_mul_of_nonneg_right hp
      (show 0 ≤ ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ) by positivity) using 1; ring
  refine ⟨hraw,?_⟩
  intro hsmall u hu V hV i hi
  have hp : R^k*|a₀|^(2*(w-χ-η₄)) ≤ 1/2 := by
    apply le_trans _ hsmall
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ R^k)
    have h1 := Real.rpow_nonneg (abs_nonneg a₀) (η₄-η₃)
    have h2 := Real.rpow_nonneg (abs_nonneg a₀) (w-χ-η₂)
    have h3 := Real.rpow_nonneg (abs_nonneg a₀) (η₄-η₂)
    have h4 := Real.rpow_nonneg (abs_nonneg a₀) (η₂-η₁)
    have h5 := Real.rpow_nonneg (abs_nonneg a₀) w
    linarith
  exact difference_a4_absorption (show 0 ≤ R^k by positivity) hε.le (hx u (huQ u hu)).1
    (hx u (huQ u hu)).2.1 hη₄w.le hp (hraw u hu V hV i hi)

end CriticalCollapse.ExtOwnerB
