module

public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceA3Bulk
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceEnergy
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceEdgeJets
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceSmallness

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Analytic A3 improvement helper (P51-P52-IMPROVE section 4):
only the logarithmic coefficients actually consumed by EE1/EE2 are needed.
This is an internal helper for the actual-family export; it makes no
claim to be the full LR predecessor. All other predecessor conclusions
are preserved, including the complete D-PRE conclusion. -/
theorem difference_a3_of_coefficient_bounds
    (n k : ℕ) (hn : 4 ≤ n) (Λ κ C_PA L C_D : ℝ)
    (hκ : 0 < κ) (hPA : 0 ≤ C_PA) (hL : 0 ≤ L) (hCD : 0 ≤ C_D) :
    ∃ K U : ℝ, 0 < K ∧ 0 < U ∧ U ≤ 1 ∧
    ∀ (a₀ a ε T t χ η₁ η₂ η₃ η₄ : ℝ) (B : Set (ℝ × ℝ))
      (rb φb Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ),
    0 < ε → a₀ < -ε → |a₀| ≤ U → 0 < T → T ≤ 1 →
    a ∈ Icc a₀ (-ε) → t ∈ Icc 0 T →
    0 < χ → 0 < η₁ → η₁ < η₂ → η₂ < η₄ → 0 < η₃ → η₃ < η₄ →
    η₄ < Elem.b0c n^2+1-χ →
    let D := Icc a₀ (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let Φ := fun p => φδ p-φε p
    let Δr := fun p => rδ p-rε p
    let ΔΩ := fun p => Ωδ p-Ωε p
    let Δℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    let F := Cm232.differenceForcing D rδ rε φε
    IsDoubleNullSolution k Λ D Ωδ rδ φδ →
    IsDoubleNullSolution k Λ D Ωε rε φε →
    (hP52GPAδ : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T,
      |partialV D rδ (u,V)-(κ/2)*|u|^(w+1)| ≤ C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
      |rδ (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
      |u|/4 ≤ rδ (u,V) ∧ rδ (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV D)^[i+1] rδ) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] rδ) (u,V)-((partialV B)^[i] rb) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
      (C_PA⁻¹*|u|^(w-1) ≤ Ωδ (u,V) ∧ Ωδ (u,V) ≤ C_PA*|u|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV D)^[j] (fun p => Real.log (Ωδ p))) (u,V)| ≤ C_PA*|u|^((j:ℝ)*w)) ∧
      |partialU D rδ (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU D ((partialV D)^[i] rδ) (u,V)-partialU B ((partialV B)^[i] rb) (u,0)| ≤
          C_PA*V*|u|^(((i:ℝ)+1)*w))) →
    (hP52GPAε : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T,
      |partialV D rε (u,V)-(κ/2)*|u|^(w+1)| ≤ C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
      |rε (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
      |u|/4 ≤ rε (u,V) ∧ rε (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV D)^[i+1] rε) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] rε) (u,V)-((partialV B)^[i] rb) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
      (C_PA⁻¹*|u|^(w-1) ≤ Ωε (u,V) ∧ Ωε (u,V) ≤ C_PA*|u|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV D)^[j] (fun p => Real.log (Ωε p))) (u,V)| ≤ C_PA*|u|^((j:ℝ)*w)) ∧
      |partialU D rε (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU D ((partialV D)^[i] rε) (u,V)-partialU B ((partialV B)^[i] rb) (u,0)| ≤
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
    (∀ V ∈ Icc 0 T, Φ (-ε,V) = Ren227.renormalizedScalarField k B φb φδ (-ε,V)) ∧
    (∀ i : ℕ, i+1 ≤ k → ∀ p ∈ D,
      2 * Cm232.mixedV (Icc a₀ (-ε)) D (i+1) Φ p +
        partialU D rδ p / rδ p * ((partialV D)^[i+1] Φ) p +
        partialV D rδ p / rδ p * Cm232.mixedV (Icc a₀ (-ε)) D i Φ p =
        ((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) p -
          Cm232.waveCommutator (Icc a₀ (-ε)) D rδ Φ i p)) →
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
      P51x289.incomingDifferenceEnergy D Φ a₀ ε i u V ≤
        K*ε^(2*χ)*V^(5/2:ℝ)*|u|^(2*(i:ℝ)*w+η₃)*(|u|^η₄+|u|^w)) ∧
    (K*(|a₀|^(2*(w-χ-η₄))+|a₀|^(η₄-η₃)+|a₀|^(w-χ-η₂)+
      |a₀|^(η₄-η₂)+|a₀|^(η₂-η₁)+|a₀|^w) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      P51x289.incomingDifferenceEnergy D Φ a₀ ε i u V ≤
        (1/2:ℝ)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃)) := by
  obtain ⟨E,U,hE,hU,hU1,henergy⟩ := difference_energy_estimates n k hn κ C_PA hκ hPA
  let N := 1+C_D+(2:ℝ)^k*L
  let M := E*N
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := mul_pos hE hN
  refine ⟨2*M,U,by positivity,hU,hU1,?_⟩
  intro a₀ a ε T t χ η₁ η₂ η₃ η₄ B rb φb Ωδ rδ φδ Ωε rε φε
    hε ha₀ ha₀U hT hT1 ha ht hχ hη₁ _hη₁₂ _hη₂₄ hη₃ hη₃₄ hη₄w
  dsimp only
  intro hsδ hsε hpaδ hpaε hlr hsys hboot hpre
  let D := Icc a₀ (-ε) ×ˢ Icc 0 T
  let Φ := fun p => φδ p-φε p
  let w := Elem.b0c n^2+1
  have hk := hsδ.1
  have hD := hsδ.2.1
  have hΦ : ContDiffOn ℝ k Φ D := hsδ.2.2.2.2.1.sub hsε.2.2.2.2.1
  have huQ (u : ℝ) (hu : u ∈ Icc a (-ε)) : u ∈ Icc a₀ (-ε) := ⟨ha.1.trans hu.1,hu.2⟩
  have hVQ (V : ℝ) (hV : V ∈ Icc 0 t) : V ∈ Icc 0 T := ⟨hV.1,hV.2.trans ht.2⟩
  have hx (u : ℝ) (hu : u ∈ Icc a₀ (-ε)) : 0 < |u| ∧ |u| ≤ |a₀| := by
    have hu0 : u < 0 := hu.2.trans_lt (neg_neg_of_pos hε)
    have ha00 : a₀ < 0 := ha₀.trans (neg_neg_of_pos hε)
    refine ⟨abs_pos.mpr hu0.ne,?_⟩
    rw [abs_of_neg hu0,abs_of_neg ha00]
    linarith [hu.1]
  have hrδ : ∀ p ∈ D, 0 < rδ p := fun p hp =>
    (div_pos (hx p.1 hp.1).1 (by norm_num)).trans_le (hpaδ p.1 hp.1 p.2 hp.2).2.2.1
  have hrε : ∀ p ∈ D, 0 < rε p := fun p hp =>
    (div_pos (hx p.1 hp.1).1 (by norm_num)).trans_le (hpaε p.1 hp.1 p.2 hp.2).2.2.1
  have hlog := hsδ.2.2.2.1.log (fun p hp => (hrδ p hp).ne')
  have hF := difference_forcing_regular hsδ hsε hrδ hrε
  have hzero := difference_mixed_bottom_zero (fun u hu j hj => (hsys.2.1 u hu).1 j hj)
  have hraw : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      P51x289.incomingDifferenceEnergy D Φ a₀ ε i u V ≤
        M*ε^(2*χ)*V^(5/2:ℝ)*|u|^(2*(i:ℝ)*w+η₃)*(|u|^η₄+|u|^w) := by
    intro u hu V hV i hi
    have huB := huQ u hu
    have hVB := hVQ V hV
    have hR : Icc u (-ε) ×ˢ Icc 0 V ⊆ D :=
      fun p hp => ⟨⟨huB.1.trans hp.1.1,hp.1.2⟩,hp.2.1,hp.2.2.trans hVB.2⟩
    have he := (henergy a₀ ε T Λ hε ha₀ hT ha₀U Ωδ rδ φδ Ωε rε φε hsδ hsε hrδ hrε
      (fun p hp => ⟨(hpaδ p.1 hp.1 p.2 hp.2).1,(hpaδ p.1 hp.1 p.2 hp.2).2.1⟩)
      (fun p hp => (hpaδ p.1 hp.1 p.2 hp.2).2.2.2.2.2.2.2.1) i hi u huB V hVB).2
    have hz : (∫ s in u..(-ε), |s| *(partialU D ((partialV D)^[i] Φ) (s,0))^2) = 0 := by
      calc
        _ = ∫ s in u..(-ε), (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hu.2] at hs
          dsimp only
          rw [← Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha₀) hD
            (hΦ.of_le (by exact_mod_cast (show i+1 ≤ k by omega)))
            (show (s,0) ∈ D from ⟨⟨huB.1.trans hs.1,hs.2⟩,le_rfl,hT.le⟩),
            hzero s ⟨huB.1.trans hs.1,hs.2⟩ i (by omega)]
          simp
        _ = 0 := by simp
    rw [hz,zero_add] at he
    have hb := difference_a3_bulk_bound hε ha₀ hT huB hVB (hVB.2.trans hT1)
      ((hx u huB).2.trans (ha₀U.trans hU1))
      (by dsimp [w]; nlinarith [sq_nonneg (Elem.b0c n)] : 1 ≤ w) hη₁.le hη₃.le hL hCD
      (by omega : i+1 ≤ k) hD hΦ hlog
      ((Calc.contDiffOn_iterate_partialV hD i 0 (hF.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn.mono hR)
      (fun v hv m hm => (hboot u hu v ⟨hv.1,hv.2.trans hV.2⟩ m hm).2.2.1)
      (fun m hm => (hboot u hu V hV m hm).2.2.2)
      (fun s hs v hv j hj => (hlr s ⟨huB.1.trans hs.1,hs.2⟩ v ⟨hv.1,hv.2.trans hVB.2⟩).2 j hj)
      (fun s hs v hv j hj hjk => (hlr s ⟨huB.1.trans hs.1,hs.2⟩ v ⟨hv.1,hv.2.trans hVB.2⟩).1 j hj hjk)
      (fun s hs v hv => (hpre s ⟨hu.1.trans hs.1,hs.2⟩ v ⟨hv.1,hv.2.trans hV.2⟩ i hi).2.2.2)
    apply he.trans
    convert mul_le_mul_of_nonneg_left hb hE.le using 1; dsimp [M,N]; ring
  constructor
  · intro u hu V hV i hi
    have hV0 : 0 ≤ V := hV.1
    exact (hraw u hu V hV i hi).trans (by gcongr; linarith)
  · intro hsmall u hu V hV i hi
    have hp : (2*M)*|a₀|^(η₄-η₃) ≤ 1/2 := by
      apply le_trans _ hsmall
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*M)
      have h1 := Real.rpow_nonneg (abs_nonneg a₀) (2*(w-χ-η₄))
      have h2 := Real.rpow_nonneg (abs_nonneg a₀) (w-χ-η₂)
      have h3 := Real.rpow_nonneg (abs_nonneg a₀) (η₄-η₂)
      have h4 := Real.rpow_nonneg (abs_nonneg a₀) (η₂-η₁)
      have h5 := Real.rpow_nonneg (abs_nonneg a₀) w
      linarith
    exact difference_a3_absorption hM.le hε.le (hx u (huQ u hu)).1
      (hx u (huQ u hu)).2 (ha₀U.trans hU1) ⟨hV.1,(hVQ V hV).2.trans hT1⟩
      hη₃₄.le (by dsimp [w]; linarith : η₄ ≤ w) hp (hraw u hu V hV i hi)

end CriticalCollapse.ExtOwnerB
