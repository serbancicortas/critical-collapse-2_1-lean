module

public import CriticalCollapse.Proofs.ExtOwnerB.ForcingSquares

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA3, incoming L2 amplitude
(P51-P52-IMPROVE section 4.2): integrate the actual A3d incoming
energy with its exact cubic V power. -/
theorem difference_incoming_square_bulk {a ε T u V w χ η₃ : ℝ} {k i : ℕ}
    {Φ : ℝ × ℝ → ℝ} (hε : 0 < ε) (ha : a < -ε)
    (hu : u ∈ Icc a (-ε)) (hV : V ∈ Icc 0 T) (hi : i+1 ≤ k)
    (hD : UniqueDiffOn ℝ (Icc a (-ε) ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ k Φ (Icc a (-ε) ×ˢ Icc 0 T))
    (hA3 : ∀ v ∈ Icc 0 V,
      P51x289.incomingDifferenceEnergy (Icc a (-ε) ×ˢ Icc 0 T) Φ a ε i u v ≤
        ε^(2*χ)*v^2*|u|^(2*(i:ℝ)*w+2*η₃)) :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    (∫ s in u..(-ε), ∫ v in 0..V, |s| *(partialU D ((partialV D)^[i] Φ) (s,v))^2) ≤
      (ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₃))^2 := by
  dsimp only
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let U := partialU D ((partialV D)^[i] Φ)
  have hR : Icc u (-ε) ×ˢ Icc 0 V ⊆ D :=
    fun p hp => ⟨⟨hu.1.trans hp.1.1,hp.1.2⟩,hp.2.1,hp.2.2.trans hV.2⟩
  have hUc : ContinuousOn U (Icc u (-ε) ×ˢ Icc 0 V) :=
    (Calc.contDiffOn_partialU hD (Calc.contDiffOn_iterate_partialV hD i 1
      (hΦ.of_le (by exact_mod_cast (show 1+i ≤ k by omega))))).continuousOn.mono hR
  have hflux : ∀ v ∈ Icc 0 V, (∫ s in u..(-ε), |s| *(U (s,v))^2) ≤
      (ε^χ*|u|^((i:ℝ)*w+η₃))^2*v^2 := by
    intro v hv
    have hh := hA3 v hv
    unfold P51x289.incomingDifferenceEnergy at hh
    have heq : (∫ s in u..(-ε), |s| *(U (s,v))^2) =
        ∫ s in u..(-ε), |s| *(Cm232.mixedV (Icc a (-ε)) D i Φ (s,v))^2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hu.2] at hs
      dsimp only [U]
      rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hD (hΦ.of_le (by exact_mod_cast hi))
        ⟨⟨hu.1.trans hs.1,hs.2⟩,hv.1,hv.2.trans hV.2⟩]
    rw [heq]
    convert hh using 1
    rw [show 2*(i:ℝ)*w+2*η₃ = 2*((i:ℝ)*w+η₃) by ring,
      difference_energy_square hε.le (abs_nonneg u)]
    ring
  have hh := incoming_square_bulk hu.2 hV.1
    (show 0 ≤ ε^χ*|u|^((i:ℝ)*w+η₃) by positivity) hUc hflux
  apply hh.trans_eq
  have hV3 : (V^(3/2:ℝ))^2 = V^3 := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hV.1]
    norm_num
  simp only [mul_pow,hV3]
  ring

/-- Graph node P5IMP-DA3, S2d
(P51-P52-IMPROVE section 4.2): DF and A3d give the forcing/incoming
cross term with its full cubic V power and exact eta exponents. -/
theorem difference_forcing_incoming_cross {a ε T u V w χ η₁ η₃ C_D : ℝ} {k i : ℕ}
    {Φ F : ℝ × ℝ → ℝ} (hε : 0 < ε) (ha : a < -ε)
    (hu : u ∈ Icc a (-ε)) (hV : V ∈ Icc 0 T) (hi : i+1 ≤ k)
    (hw : 1 ≤ w) (hη₁ : 0 ≤ η₁) (hCD : 0 ≤ C_D)
    (hD : UniqueDiffOn ℝ (Icc a (-ε) ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ k Φ (Icc a (-ε) ×ˢ Icc 0 T))
    (hF : ContinuousOn F (Icc u (-ε) ×ˢ Icc 0 V))
    (hA3 : ∀ v ∈ Icc 0 V,
      P51x289.incomingDifferenceEnergy (Icc a (-ε) ×ˢ Icc 0 T) Φ a ε i u v ≤
        ε^(2*χ)*v^2*|u|^(2*(i:ℝ)*w+2*η₃))
    (hDF : ∀ s ∈ Icc u (-ε), ∀ v ∈ Icc 0 V,
      |F (s,v)| ≤ C_D*ε^χ*v*|s|^(((i:ℝ)+1)*w+η₁-1)) :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    (∫ s in u..(-ε), ∫ v in 0..V,
      |s| *|F (s,v)*partialU D ((partialV D)^[i] Φ) (s,v)|) ≤
        C_D*ε^(2*χ)*V^3*|u|^((2*(i:ℝ)+1)*w+η₁+η₃) := by
  dsimp only
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let U := partialU D ((partialV D)^[i] Φ)
  let A := ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₃)
  let B := C_D*ε^χ*V^(3/2:ℝ)*|u|^(((i:ℝ)+1)*w+η₁)
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt (neg_neg_of_pos hε)).ne
  have hR : Icc u (-ε) ×ˢ Icc 0 V ⊆ D :=
    fun p hp => ⟨⟨hu.1.trans hp.1.1,hp.1.2⟩,hp.2.1,hp.2.2.trans hV.2⟩
  have hUc : ContinuousOn U (Icc u (-ε) ×ˢ Icc 0 V) :=
    (Calc.contDiffOn_partialU hD (Calc.contDiffOn_iterate_partialV hD i 1
      (hΦ.of_le (by exact_mod_cast (show 1+i ≤ k by omega))))).continuousOn.mono hR
  have hIn := difference_incoming_square_bulk hε ha hu hV hi hD hΦ hA3
  have hForce := difference_forcing_square_bulk hu.2 (neg_neg_of_pos hε) hV.1 hε hw hη₁ hCD hF hDF
  have hmoment : (∫ s in u..(-ε), ∫ v in 0..V, |s|⁻¹*(|s| *F (s,v))^2) ≤ B^2 := by
    apply le_trans _ hForce
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro s _
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    field_simp
  have hV0 := hV.1
  have hh := weighted_rectangle_cs hu.2 (neg_neg_of_pos hε) hV.1
    (show 0 ≤ A by dsimp [A]; positivity) (show 0 ≤ B by dsimp [B]; positivity)
    hUc (continuous_fst.abs.continuousOn.mul hF) hIn hmoment
  have heq : (∫ s in u..(-ε), ∫ v in 0..V, |s| *|F (s,v)*U (s,v)|) =
      ∫ s in u..(-ε), ∫ v in 0..V, |U (s,v)*(|s| *F (s,v))| := by
    apply intervalIntegral.integral_congr
    intro s _
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    rw [show U (s,v)*(|s| *F (s,v)) = |s| *(F (s,v)*U (s,v)) by ring]
    simp only [abs_mul,abs_abs]
  rw [heq]
  apply hh.trans_eq
  have hV3 : (V^(3/2:ℝ))^2 = V^3 := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hV.1]
    norm_num
  dsimp only [A,B]
  rw [show (ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₃))*(C_D*ε^χ*V^(3/2:ℝ)*|u|^(((i:ℝ)+1)*w+η₁)) =
    C_D*(ε^χ*ε^χ)*(V^(3/2:ℝ))^2*(|u|^((i:ℝ)*w+η₃)*|u|^(((i:ℝ)+1)*w+η₁)) by ring,
    ← Real.rpow_add hε,hV3,← Real.rpow_add hx]
  congr 2 <;> ring_nf

end CriticalCollapse.ExtOwnerB
