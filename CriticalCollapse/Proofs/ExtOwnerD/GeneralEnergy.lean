module

public import CriticalCollapse.Proofs.ExtOwnerA.RenormalizedRough
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralJets
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralNormal
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralMixed
public import CriticalCollapse.Proofs.ExtOwnerA.EnergyWeights
public import CriticalCollapse.Proofs.Ext252.RenormalizedPhi

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set P5a288

/-- Graph node P52P: logarithmic radius
coefficients, A4 flux and FB give both cubic energy improvements with
nonzero outgoing L1 data and general radius comparability on a rectangle. All commuted derivatives and lower scalar
weights are derived internally. The coefficient precedes delta and every
field and endpoint. -/
theorem generalized_energy_from_flux (k : ℕ) (w L H A R C_L : ℝ)
    (hk : 2 ≤ k) (hw : 1 ≤ w) (hL : 0 ≤ L) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hR : 1 ≤ R) (hCL : 0 ≤ C_L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b T Λ δ : ℝ) (Ω r φ : ℝ × ℝ → ℝ)
      (c : ℕ → ℝ → ℝ), a < b → b < 0 → |a| ≤ 1 → 0 < T → T ≤ 1 →
    0 < δ → δ ≤ w →
    let D := Icc a b ×ˢ Icc 0 T
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, |u|/R ≤ r (u,V) ∧ r (u,V) ≤ R*|u|) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] (fun p => Real.log (r p))) (u,V)| ≤
        L*|u|^((j:ℝ)*w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun p => Real.log (r p))) (u,V)| ≤ L*|u|^((j:ℝ)*w))) →
    (∀ j ≤ k, DifferentiableOn ℝ (c j) (Icc a b)) →
    (∀ u ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k → |c j u| ≤ H*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a b, ∀ j ≤ k,
      |derivWithin (c j) (Icc a b) u| ≤ H*|u|^((j:ℝ)*w-1)) →
    (∀ u ∈ Icc a b, ∀ j ≤ k, ((partialV D)^[j] φ) (u,0) = c j u) →
    (∀ V ∈ Icc 0 T, |((partialV D)^[k] ψ) (b,V)| ≤ C_L*V*|b|^(((k:ℝ)+1)*w)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      (∫ t in 0..V, (((partialV D)^[i+1] ψ) (u,t))^2) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |Cm232.renormalizedForcing (Icc a b) D r ψ i (u,V)| ≤ A*V*|u|^(((i:ℝ)+1)*w+δ-1)) →
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorEnergyV D ψ b i (u,V) ≤ K*V^3*|u|^(2*((i:ℝ)+1)*w+2*δ) ∧
      exteriorFluxU D ψ b i (u,V) ≤ K*V^3*|u|^(2*((i:ℝ)+1)*w+δ) := by
  obtain ⟨C₀,hC₀,hrough⟩ := ExtOwnerA.renormalized_rough_from_flux k w L H hk (by linarith) hL hH
  obtain ⟨Cn,hCn,hnormal⟩ := generalized_normal_improvement k w L C₀ A R C_L hk hw hL hC₀.le hA hR hCL
  obtain ⟨Cg,hCg,hmixed⟩ := generalized_mixed_improvement k w L C₀ Cn A hk hw hL hC₀.le hCn.le hA
  let K := 2*Cn^2+Cg^2+1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro a b T Λ δ Ω r φ c hab hb ha1 hT hT1 hδ hδw
  dsimp only
  intro hs hrange hlog hc hcoef hdc hjets hedge hflux hforcing
  let D := Icc a b ×ˢ Icc 0 T
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  let f := fun j => ((partialV D)^[j] ψ)
  let g := fun j => Cm232.mixedV (Icc a b) D j ψ
  let alpha := fun j => partialU D ((partialV D)^[j] (fun p => Real.log (r p)))
  let beta := fun j => ((partialV D)^[j] (fun p => Real.log (r p)))
  let F := fun i => Cm232.renormalizedForcing (Icc a b) D r ψ i
  have hx (u : ℝ) (hu : u ∈ Icc a b) : 0 < |u| ∧ |u| ≤ 1 := by
    refine ⟨abs_pos.mpr (hu.2.trans_lt hb).ne,?_⟩
    rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)] at *
    linarith [hu.1]
  have hr : ∀ p ∈ D, 0 < r p := fun p hp =>
    (div_pos (hx p.1 hp.1).1 (by linarith : 0 < R)).trans_le (hrange p.1 hp.1 p.2 hp.2).1
  have hcalc := generalized_scalar_jet_calculus hab hT hs hr c hc hjets
  have hrough' := hrough a b T Λ Ω r φ c hab hb ha1 hT hT1 hs hr hlog hc hcoef hdc hjets hflux
  have hrd := hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))
  have hα : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, alpha 0 (u,V) = partialU D r (u,V)/r (u,V) :=
    fun u hu V hV => (Cm232.log_coefficients hs.2.1 hrd hr ⟨hu,hV⟩).1
  have heq : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      2*g (i+1) (u,V)+alpha 0 (u,V)*f (i+1) (u,V)+beta 1 (u,V)*g i (u,V) =
        -(∑ j ∈ Finset.Icc 1 i, (i.choose j:ℝ)*
          (alpha j (u,V)*f (i-j+1) (u,V)+beta (j+1) (u,V)*g (i-j) (u,V)))+F i (u,V) := by
    intro u hu V hV i hi
    have hh := Cm232.ScalarOnly.renormalizedPhiLemma_commutedEquation (Icc a b) D r ψ i (u,V)
    rw [Ext252.waveCommutator_eq_sum_Icc,← (Cm232.log_coefficients hs.2.1 hrd hr ⟨hu,hV⟩).1,
      ← (Cm232.log_coefficients hs.2.1 hrd hr ⟨hu,hV⟩).2] at hh
    exact hh
  have hN := hnormal a b T δ r (partialU D r) f g alpha beta F hab hb ha1 hT hT1 hδ hδw
    hrange (fun u hu V hV => Calc.hasDerivWithinAt_slice_partialU hV (hrd (u,V) ⟨hu,hV⟩))
    (fun u hu V hV => hcalc.2.2.1 u hu V hV k le_rfl)
    hedge hα hlog
    hrough'.1 hrough'.2 hforcing heq
  have hG := hmixed a b T δ f g alpha beta F hab hb ha1 hT hδ hδw hlog hN hrough'.2
    hforcing heq hcalc.2.2.2.1 (fun u hu i hi => hcalc.2.2.2.2 u hu i (by omega))
  have hgfrozen (i : ℕ) (hi : i ≤ k-1) (p : ℝ × ℝ) (hp : p ∈ D) :
      g i p = partialU D (f i) p := by
    have hn := Ren227.iterate_partialV_sub_taylor
      (show D ⊆ Icc a b ×ˢ (univ : Set ℝ) from fun q hq => ⟨hq.1,mem_univ _⟩)
      hs.2.1 hs.2.2.2.2.1 c hc (show i ≤ k by omega)
    have hd := ((Calc.contDiffOn_iterate_partialV hs.2.1 i 1
      (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 1+i ≤ k by omega)))).differentiableOn one_ne_zero).sub
      (Ren227.taylorVPart_differentiable
        (show D ⊆ Icc a b ×ˢ (univ : Set ℝ) from fun q hq => ⟨hq.1,mem_univ _⟩) k c hc i)
    have hd' : DifferentiableOn ℝ (f i) D := hd.congr hn
    exact (Calc.hasDerivWithinAt_slice_partialU hp.2 (hd' p hp)).derivWithin
      (uniqueDiffOn_Icc hab p.1 hp.1)
  intro u hu V hV i hi
  have hiR : 1 ≤ 2*(((i:ℝ)+1)*w+δ) := by
    have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
    nlinarith
  constructor
  · have hh := ExtOwnerA.outgoing_bulk_energy_of_pointwise hab hb hT hiR hCn.le
      (hcalc.1 (i+1) (by omega)) (fun s hs' v hv => by simpa only [Nat.cast_add,Nat.cast_one] using hN s hs' v hv (i+1) (by omega) (by omega))
      u hu V hV
    change exteriorEnergyV D ψ b i (u,V) ≤ _ at hh
    have hp : 2*(((i:ℝ)+1)*w+δ) = 2*((i:ℝ)+1)*w+2*δ := by ring
    rw [hp] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp [K]; nlinarith [sq_nonneg Cg] : 2*Cn^2 ≤ K) (pow_nonneg hV.1 3)) (by positivity))
  · have hh := ExtOwnerA.incoming_energy_of_pointwise hb hiR hCg.le (hcalc.2.1 i (by omega))
      (fun s hs' v hv => hG s hs' v hv i hi) u hu V hV
    have he : exteriorFluxU D ψ b i (u,V) = ∫ s in u..b, |s| *(g i (s,V))^2 := by
      apply intervalIntegral.integral_congr
      intro s hs'
      rw [uIcc_of_le hu.2] at hs'
      dsimp only
      rw [hgfrozen i hi (s,V) ⟨⟨hu.1.trans hs'.1,hs'.2⟩,hV⟩]
    rw [he]
    have hhh := ExtOwnerA.incoming_cubic_weight (hx u hu).1 (hx u hu).2
      ⟨hV.1,hV.2.trans hT1⟩ (show 0 ≤ Cg^2 by positivity) (by linarith : 0 ≤ δ) hh
    exact hhh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp [K]; nlinarith [sq_nonneg Cn] : Cg^2 ≤ K) (pow_nonneg hV.1 3)) (by positivity))

end CriticalCollapse.ExtOwnerD
