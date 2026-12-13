module

public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceIntegral
public import CriticalCollapse.Proofs.ExtOwnerC.DifferencePureIntegral
public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceConvolution
public import CriticalCollapse.Proofs.P51x289.DuGronwall

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-du,
source L2267–2275: for the actual difference of two classical solutions,
A4, the forcing bound and logarithmic radius coefficients imply all mixed
pointwise bounds. The weighted L1 estimate, normalized integral inequality,
Gronwall argument and vanishing bottom mixed traces are proved internally.
The coefficient is selected before all domains and solutions. -/
theorem difference_mixed_pointwise_of_coefficients (k : ℕ) (w η₁ η₄ L C_F : ℝ)
    (hw : 0 ≤ w) (hη : η₄ ≤ w+η₁) (hL : 0 ≤ L) (hC : 0 ≤ C_F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a ε T Λ χ : ℝ)
      (Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ),
    0 < ε → a < -ε → |a| ≤ 1 → 0 < T → T ≤ 1 →
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let Φ := fun p => φδ p-φε p
    IsDoubleNullSolution k Λ D Ωδ rδ φδ → IsDoubleNullSolution k Λ D Ωε rε φε →
    (∀ p ∈ D, 0 < rδ p) → (∀ p ∈ D, 0 < rε p) →
    (∀ u ∈ Icc a (-ε), ∀ j ≤ k, ((partialV D)^[j] Φ) (u,0) = 0) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] (fun p => Real.log (rδ p))) (u,V)| ≤
        L*|u|^((j:ℝ)*w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun p => Real.log (rδ p))) (u,V)| ≤ L*|u|^((j:ℝ)*w))) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) (u,V)| ≤
        C_F*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |partialU D ((partialV D)^[i] Φ) (u,V)| ≤ C*ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄-1) := by
  let A := C_F+(2:ℝ)^k*L
  let B := (2:ℝ)^k*L
  let C := (k:ℝ)*A*Real.exp (B*(k:ℝ))+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hCpos,?_⟩
  intro a ε T Λ χ Ωδ rδ φδ Ωε rε φε hε ha ha1 hT hT1
  dsimp only
  intro hsδ hsε hrδ hrε hzero hcoeff hA4 hforce
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let Φ := fun p => φδ p-φε p
  have hΦ : ContDiffOn ℝ k Φ D := hsδ.2.2.2.2.1.sub hsε.2.2.2.2.1
  have hjreg (j : ℕ) (hj : j+1 ≤ k) : ContDiffOn ℝ 1 ((partialV D)^[j] Φ) D :=
    Calc.contDiffOn_iterate_partialV hsδ.2.1 j 1 (hΦ.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))
  have hpure := difference_pure_integral_of_a4 hε hsδ.2.1 hΦ hA4
  obtain ⟨hH,heH⟩ := difference_scalar_source hsδ hsε hrδ hrε
  have hbottom (u : ℝ) (hu : u ∈ Icc a (-ε)) (j : ℕ) (hj : j+1 ≤ k) :
      partialU D ((partialV D)^[j] Φ) (u,0) = 0 := by
    have hd := Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
      ((hjreg j hj).differentiableOn one_ne_zero (u,0) ⟨hu,le_rfl,hT.le⟩)
    have hz := (hasDerivWithinAt_const u (Icc a (-ε)) (0:ℝ)).congr
      (fun s hs => hzero s hs j (by omega)) (hzero u hu j (by omega))
    exact (hd.derivWithin (uniqueDiffOn_Icc ha u hu)).symm.trans
      (hz.derivWithin (uniqueDiffOn_Icc ha u hu))
  intro u hu
  have hu0 : u < 0 := hu.2.trans_lt (neg_neg_of_pos hε)
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hx1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0,abs_of_neg (ha.trans (neg_neg_of_pos hε))] at *
    linarith [hu.1]
  let z := fun j t => |partialU D ((partialV D)^[j] Φ) (u,t)|/(ε^χ*|u|^((j:ℝ)*w+η₄-1))
  have hzc (j : ℕ) (hj : j < k) : ContinuousOn (z j) (Icc 0 T) :=
    ((Calc.contDiffOn_partialU hsδ.2.1 (hjreg j (by omega))).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hu,ht⟩)).abs.div_const _
  have hzp (j : ℕ) (t : ℝ) : 0 ≤ z j t := div_nonneg (abs_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hx.le _))
  have htri : ∀ i < k, ∀ V ∈ Icc 0 T,
      z i V ≤ A*V^(3/2:ℝ)+B*(∫ t in 0..V, ∑ j ∈ Finset.range (i+1), z j t) := by
    intro i hi V hV
    have hsub : Icc 0 V ⊆ Icc 0 T := Icc_subset_Icc le_rfl hV.2
    let H := fun t => ((partialV D)^[i]
      (fun p => Ode4.bn08PhiSource D rδ φδ p-Ode4.bn08PhiSource D rε φε p)) (u,t)
    have hHc : ContinuousOn H (Icc 0 V) :=
      (Calc.contDiffOn_iterate_partialV hsδ.2.1 i 0
        (hH.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hu,hsub ht⟩)
    have hinc : partialU D ((partialV D)^[i] Φ) (u,V) = ∫ t in 0..V, H t := by
      have hh := difference_mixed_increment (i := i) ha hT hsδ hsε hrδ hrε (by omega) hu hV
      dsimp only at hh
      rw [hbottom u hu i (by omega),sub_zero] at hh
      exact hh
    have hb := difference_normalized_convolution i H
      (fun t => ((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) (u,t))
      (fun j t => ((partialV D)^[j] Φ) (u,t))
      (fun j t => partialU D ((partialV D)^[j] Φ) (u,t))
      (fun j t => partialU D ((partialV D)^[j] (fun p => Real.log (rδ p))) (u,t))
      (fun j t => ((partialV D)^[j] (fun p => Real.log (rδ p))) (u,t))
      hx hx1 (Real.rpow_pos_of_pos hε χ) hw hη hL hC ⟨hV.1,hV.2.trans hT1⟩ hHc
      (by
        intro j hj hjk
        exact (Calc.contDiffOn_iterate_partialV hsδ.2.1 j 0
          (hΦ.of_le (by exact_mod_cast (show 0+j ≤ k by omega)))).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hu,hsub ht⟩))
      (by
        intro j hj
        exact (Calc.contDiffOn_partialU hsδ.2.1 (hjreg j (by omega))).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hu,hsub ht⟩))
      (fun t ht j hj => (hcoeff u hu t (hsub ht)).1 j (by omega))
      (fun t ht j hj hjk => (hcoeff u hu t (hsub ht)).2 j hj (by omega))
      (fun j hj => hpure u hu V hV j (by omega))
      (fun t ht => hforce u hu t (hsub ht) i (by omega))
      (by
        intro t ht
        have hh := difference_source_convolution (i := i) (p := (u,t)) ha hT hsδ hsε hrδ hrε (by omega) ⟨hu,hsub ht⟩
        dsimp only at hh
        convert hh using 1
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hji := Finset.mem_range.mp hj
        rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hsδ.2.1
          (hΦ.of_le (by exact_mod_cast (show i-j+1 ≤ k by omega))) ⟨hu,hsub ht⟩])
    rw [← hinc] at hb
    apply hb.trans
    have hpow : (2:ℝ)^i*L ≤ B := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi.le) hL
    have hInt : 0 ≤ ∫ t in 0..V, ∑ j ∈ Finset.range (i+1), z j t :=
      intervalIntegral.integral_nonneg_of_forall hV.1 (fun t => Finset.sum_nonneg (fun j hj => hzp j t))
    dsimp only [A]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hV.1 _))
      (mul_le_mul_of_nonneg_right hpow hInt)
  have hg := P51x289.triangular_gronwall hA hB (by norm_num : (0:ℝ) ≤ 3/2)
    hzc (fun i hi t ht => hzp i t) htri
  intro V hV i hi
  have hh := hg i (by omega) V hV
  have hden : 0 < ε^χ*|u|^((i:ℝ)*w+η₄-1) :=
    mul_pos (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hx _)
  have hexp : Real.exp (B*(k:ℝ)*T) ≤ Real.exp (B*(k:ℝ)) := Real.exp_le_exp.mpr
    (by nlinarith [mul_nonneg hB (Nat.cast_nonneg k)])
  have hcoef : (k:ℝ)*A*Real.exp (B*(k:ℝ)*T) ≤ C := by
    have hm := mul_le_mul_of_nonneg_left hexp (mul_nonneg (Nat.cast_nonneg k) hA)
    dsimp only [C]
    linarith
  have hh' : z i V ≤ C*V^(3/2:ℝ) := hh.trans
    (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hV.1 _))
  have hh'' := (div_le_iff₀ hden).mp hh'
  nlinarith

end CriticalCollapse.ExtOwnerC
