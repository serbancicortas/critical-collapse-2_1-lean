module

public import CriticalCollapse.Proofs.ExtOwnerB.EnergyIntegrals
public import CriticalCollapse.Proofs.ExtOwnerB.ScalarCrossBounds

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA3, S1d/S3d/S4d cross estimates
(P51-P52-IMPROVE section 4.2): A3d and A4d control every incoming/pure
cross integral and every pair of incoming derivatives. The exact
three-halves incoming amplitude yields V^(5/2), while the incoming pair
yields V^3. Derivatives remain on the original solution domain. -/
theorem difference_energy_cross_terms {a ε T u V w χ η₃ η₄ : ℝ} {k j l : ℕ}
    {Φ : ℝ × ℝ → ℝ} (hε : 0 < ε) (ha : a < -ε) (_hT : 0 < T)
    (hu : u ∈ Icc a (-ε)) (hV : V ∈ Icc 0 T) (hj : j+1 ≤ k) (hl : l+1 ≤ k)
    (hD : UniqueDiffOn ℝ (Icc a (-ε) ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ k Φ (Icc a (-ε) ×ˢ Icc 0 T))
    (hA3 : ∀ v ∈ Icc 0 V, ∀ m ∈ ({j,l} : Finset ℕ),
      P51x289.incomingDifferenceEnergy (Icc a (-ε) ×ˢ Icc 0 T) Φ a ε m u v ≤
        ε^(2*χ)*v^2*|u|^(2*(m:ℝ)*w+2*η₃))
    (hA4 : P51x289.outgoingDifferenceEnergy (Icc a (-ε) ×ˢ Icc 0 T) Φ ε l u V ≤
      ε^(2*χ)*V^2*|u|^(2*(l:ℝ)*w+2*η₄)) :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    (∫ s in u..(-ε), ∫ v in 0..V,
      |partialU D ((partialV D)^[j] Φ) (s,v)*((partialV D)^[l+1] Φ) (s,v)|) ≤
        ε^(2*χ)*V^(5/2:ℝ)*|u|^(((j:ℝ)+(l:ℝ))*w+η₃+η₄) ∧
    (∫ s in u..(-ε), ∫ v in 0..V,
      |s| *|partialU D ((partialV D)^[j] Φ) (s,v)*partialU D ((partialV D)^[l] Φ) (s,v)|) ≤
        ε^(2*χ)*V^3*|u|^(((j:ℝ)+(l:ℝ))*w+2*η₃) := by
  dsimp only
  by_cases hVzero : V = 0
  · subst V
    simp
  have hVp : 0 < V := lt_of_le_of_ne hV.1 (Ne.symm hVzero)
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let R := Icc u (-ε) ×ˢ Icc 0 V
  let U := fun m => partialU D ((partialV D)^[m] Φ)
  let Z := ((partialV D)^[l+1] Φ)
  let A := fun (m : ℕ) => ε^χ*V^(3/2:ℝ)*|u|^((m:ℝ)*w+η₃)
  let B := ε^χ*V*|u|^((l:ℝ)*w+η₄)
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt (neg_neg_of_pos hε)).ne
  have hR : R ⊆ D := fun p hp => ⟨⟨hu.1.trans hp.1.1,hp.1.2⟩,hp.2.1,hp.2.2.trans hV.2⟩
  have hUc (m : ℕ) (hm : m+1 ≤ k) : ContinuousOn (U m) R :=
    (Calc.contDiffOn_partialU hD (Calc.contDiffOn_iterate_partialV hD m 1
      (hΦ.of_le (by exact_mod_cast (show 1+m ≤ k by omega))))).continuousOn.mono hR
  have hZc : ContinuousOn Z R := (Calc.contDiffOn_iterate_partialV hD (l+1) 0
    (hΦ.of_le (by exact_mod_cast (show 0+(l+1) ≤ k by omega)))).continuousOn.mono hR
  have hA (m : ℕ) : 0 ≤ A m := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hV3 : (V^(3/2:ℝ))^2 = V^3 := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hV.1]
    norm_num
  have hIn (m : ℕ) (hm : m+1 ≤ k) (hmem : m ∈ ({j,l} : Finset ℕ)) :
      (∫ s in u..(-ε), ∫ v in 0..V, |s| *(U m (s,v))^2) ≤ (A m)^2 := by
    have hflux (v : ℝ) (hv : v ∈ Icc 0 V) :
        (∫ s in u..(-ε), |s| *(U m (s,v))^2) ≤ (ε^χ*|u|^((m:ℝ)*w+η₃))^2*v^2 := by
      have hh := hA3 v hv m hmem
      unfold P51x289.incomingDifferenceEnergy at hh
      have heq : (∫ s in u..(-ε), |s| *(U m (s,v))^2) =
          ∫ s in u..(-ε), |s| *(Cm232.mixedV (Icc a (-ε)) D m Φ (s,v))^2 := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hu.2] at hs
        dsimp only [U]
        rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hD
          (hΦ.of_le (by exact_mod_cast hm)) ⟨⟨hu.1.trans hs.1,hs.2⟩,hv.1,hv.2.trans hV.2⟩]
      rw [heq]
      convert hh using 1
      rw [show 2*(m:ℝ)*w+2*η₃ = 2*((m:ℝ)*w+η₃) by ring,
        difference_energy_square hε.le (abs_nonneg u)]
      ring_nf
    have hh := incoming_square_bulk hu.2 hV.1
      (show 0 ≤ ε^χ*|u|^((m:ℝ)*w+η₃) by positivity) (hUc m hm) hflux
    apply hh.trans_eq
    dsimp only [A]
    simp only [mul_pow,hV3]
    ring_nf
  have hOut : (∫ s in u..(-ε), ∫ v in 0..V, |s|⁻¹*(Z (s,v))^2) ≤ B^2 := by
    have hflux : 0 ≤ ∫ v in 0..V, (((partialV D)^[l+1] Φ) (u,v))^2 :=
      intervalIntegral.integral_nonneg_of_forall hV.1 (fun v => sq_nonneg _)
    have hh := hA4
    unfold P51x289.outgoingDifferenceEnergy at hh
    apply le_trans (by linarith : (∫ s in u..(-ε), ∫ v in 0..V, |s|⁻¹*(Z (s,v))^2) ≤
      ε^(2*χ)*V^2*|u|^(2*(l:ℝ)*w+2*η₄))
    rw [show 2*(l:ℝ)*w+2*η₄ = 2*((l:ℝ)*w+η₄) by ring,
      difference_energy_square hε.le (abs_nonneg u)]
  have hJ : j ∈ ({j,l} : Finset ℕ) := by simp
  have hL : l ∈ ({j,l} : Finset ℕ) := by simp
  constructor
  · have hh := weighted_rectangle_cs hu.2 (neg_neg_of_pos hε) hV.1 (hA j) hB
      (hUc j hj) hZc (hIn j hj hJ) hOut
    apply hh.trans_eq
    dsimp only [A,B]
    rw [show (ε^χ*V^(3/2:ℝ)*|u|^((j:ℝ)*w+η₃))*(ε^χ*V*|u|^((l:ℝ)*w+η₄)) =
      (ε^χ*ε^χ)*(V^(3/2:ℝ)*V)*(|u|^((j:ℝ)*w+η₃)*|u|^((l:ℝ)*w+η₄)) by ring,
      ← Real.rpow_add hε,← Real.rpow_add_one hVp.ne',← Real.rpow_add hx]
    congr 2 <;> ring_nf
  · have hwc : ContinuousOn (fun p : ℝ × ℝ => |p.1| *U l p) R :=
      continuous_fst.abs.continuousOn.mul (hUc l hl)
    have hmoment : (∫ s in u..(-ε), ∫ v in 0..V, |s|⁻¹*(|s| *U l (s,v))^2) ≤ (A l)^2 := by
      apply le_trans _ (hIn l hl hL)
      apply le_of_eq
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hu.2] at hs
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      field_simp
    have hh := weighted_rectangle_cs hu.2 (neg_neg_of_pos hε) hV.1 (hA j) (hA l)
      (hUc j hj) hwc (hIn j hj hJ) hmoment
    have heq : (∫ s in u..(-ε), ∫ v in 0..V, |s| *|U j (s,v)*U l (s,v)|) =
        ∫ s in u..(-ε), ∫ v in 0..V, |U j (s,v)*(|s| *U l (s,v))| := by
      apply intervalIntegral.integral_congr
      intro s _
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      rw [show U j (s,v)*(|s| *U l (s,v)) = |s| *(U j (s,v)*U l (s,v)) by ring]
      simp only [abs_mul,abs_abs]
    rw [heq]
    apply hh.trans_eq
    dsimp only [A]
    rw [show (ε^χ*V^(3/2:ℝ)*|u|^((j:ℝ)*w+η₃))*(ε^χ*V^(3/2:ℝ)*|u|^((l:ℝ)*w+η₃)) =
      (ε^χ*ε^χ)*(V^(3/2:ℝ))^2*(|u|^((j:ℝ)*w+η₃)*|u|^((l:ℝ)*w+η₃)) by ring,
      ← Real.rpow_add hε,hV3,← Real.rpow_add hx]
    congr 2 <;> ring_nf

end CriticalCollapse.ExtOwnerB
