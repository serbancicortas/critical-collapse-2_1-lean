module

public import CriticalCollapse.Proofs.NonColl.ExteriorIncomingRadius
public import CriticalCollapse.Proofs.Cont180.DnAlgebra2

@[expose] public section

namespace CriticalCollapse.NonColl

open Set DoubleNull

set_option autoImplicit false

private theorem abs_product_difference {a b c d A B E F : ℝ}
    (ha : |a| ≤ A) (hd : |d| ≤ B) (hab : |a-b| ≤ E) (hcd : |c-d| ≤ F) :
    |a*c-b*d| ≤ A*F + E*B := by
  calc
    |a*c-b*d| = |a*(c-d)+(a-b)*d| := by ring_nf
    _ ≤ |a*(c-d)| + |(a-b)*d| := abs_add_le _ _
    _ ≤ A*F + E*B := by
      rw [abs_mul,abs_mul]
      exact add_le_add
        (mul_le_mul ha hcd (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul hab hd (abs_nonneg _) ((abs_nonneg _).trans hab))

private theorem exteriorNormalizedScalarDifferences
    {A Aε P Pε Q Qε B Bε κ C δ s : ℝ}
    (hκ : 0 < κ) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hs : |s| ≤ 1)
    (hA : κ ≤ A) (hAε : κ ≤ Aε)
    (hP : |P| ≤ C) (hQ : |Q| ≤ C) (hBε : |Bε| ≤ C) (hB : |B| ≤ C)
    (hdA : |Aε-A| ≤ δ) (hdP : |Pε-s*P| ≤ δ)
    (hdQ : |Qε-s*Q| ≤ δ) (hdB : |Bε-B| ≤ δ) :
    |Pε/Aε - s*(P/A)| ≤ (κ⁻¹ + C*κ⁻¹^2)*δ ∧
    |(Qε/Aε^2 - Bε*Pε/Aε^3) - s*(Q/A^2 - B*P/A^3)| ≤
      (κ⁻¹^2 + 2*C*κ⁻¹^3 + 2*C*κ⁻¹^3 + 3*C^2*κ⁻¹^4)*δ := by
  let k := κ⁻¹
  let i := A⁻¹
  let ie := Aε⁻¹
  have hkp : 0 ≤ k := (inv_pos.mpr hκ).le
  have hi : |i| ≤ k := by
    rw [abs_of_pos (inv_pos.mpr (hκ.trans_le hA))]
    exact inv_anti₀ hκ hA
  have hie : |ie| ≤ k := by
    rw [abs_of_pos (inv_pos.mpr (hκ.trans_le hAε))]
    exact inv_anti₀ hκ hAε
  have hdi : |ie-i| ≤ δ*k^2 := by
    have he : ie-i = (A-Aε)*(ie*i) := by
      dsimp [i,ie]
      field_simp [(hκ.trans_le hA).ne', (hκ.trans_le hAε).ne']
    rw [he,abs_mul,abs_mul,abs_sub_comm A Aε, pow_two]
    exact mul_le_mul hdA (mul_le_mul hie hi (abs_nonneg _) hkp) (by positivity) hδ
  have hsq : |ie^2| ≤ k^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hie _
  have hcub : |ie^3| ≤ k^3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hie _
  have hdsq : |ie^2-i^2| ≤ 2*δ*k^3 := by
    have hb := abs_product_difference hie hi hdi hdi
    rw [← pow_two,← pow_two] at hb
    exact hb.trans_eq (by ring)
  have hdcub : |ie^3-i^3| ≤ 3*δ*k^4 := by
    have hh : |i^2| ≤ k^2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hb := abs_product_difference hie hh hdi hdsq
    rw [← pow_succ',← pow_succ'] at hb
    exact hb.trans_eq (by ring)
  have hsP : |s*P| ≤ C := by
    rw [abs_mul]
    exact (mul_le_mul hs hP (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsQ : |s*Q| ≤ C := by
    rw [abs_mul]
    exact (mul_le_mul hs hQ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hFirst := abs_product_difference hie hsP hdi hdP
  have hSecond := abs_product_difference hsq hsQ hdsq hdQ
  have hBP := abs_product_difference hBε hsP hdB hdP
  have hSizeBP : |B*(s*P)| ≤ C^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hB hsP (abs_nonneg _) hC
  have hThird := abs_product_difference hcub hSizeBP hdcub hBP
  constructor
  · have he : ie*Pε-i*(s*P) = Pε/Aε-s*(P/A) := by
      simp only [ie,i,div_eq_mul_inv]
      ring
    rw [← he]
    exact hFirst.trans_eq (by ring)
  · have he : (ie^2*Qε-i^2*(s*Q)) - (ie^3*(Bε*Pε)-i^3*(B*(s*P))) =
        (Qε/Aε^2 - Bε*Pε/Aε^3) - s*(Q/A^2 - B*P/A^3) := by
      simp only [ie,i,div_eq_mul_inv,inv_pow]
      ring
    rw [← he]
    have h := abs_add_le (ie^2*Qε-i^2*(s*Q)) (-(ie^3*(Bε*Pε)-i^3*(B*(s*P))))
    rw [← sub_eq_add_neg, abs_neg] at h
    exact h.trans <| (add_le_add hSecond hThird).trans_eq (by ring)

private theorem exteriorRadialSecond {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hr : DifferentiableWithinAt ℝ (partialV D r) D p)
    (hφ : DifferentiableWithinAt ℝ (partialV D φ) D p)
    (hv : partialV D r p ≠ 0) :
    BdBondi.radial D r (BdBondi.radial D r φ) p =
      partialV D (partialV D φ) p / (partialV D r p)^2 -
      partialV D (partialV D r) p * partialV D φ p / (partialV D r p)^3 := by
  unfold BdBondi.radial
  rw [Cont180.partialV_div' hD hv hφ hr]
  field_simp

/-- Graph nodes EXT-BD2 and BN-05e (EXTE-CLOSE §§5.2–5.3 and TeX
L.2838). On the common exterior label, the first and second radial scalar
differences follow from the outgoing radius and scalar comparison rows.
The factors used to normalize the first and second null jets cancel
against the radial denominators, leaving the powers `-1-η` and `-2-η`.
Both radial derivatives use their actual within-domain carriers. -/
theorem exteriorDifference_radialScalar
    {D Dε : Set (ℝ × ℝ)} {r rε φ φε : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {β η ε κ C B : ℝ} (hx : 0 < |p.1|) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hD : UniqueDiffWithinAt ℝ D p) (hDε : UniqueDiffWithinAt ℝ Dε p)
    (hr : DifferentiableWithinAt ℝ (partialV D r) D p)
    (hrε : DifferentiableWithinAt ℝ (partialV Dε rε) Dε p)
    (hφ : DifferentiableWithinAt ℝ (partialV D φ) D p)
    (hφε : DifferentiableWithinAt ℝ (partialV Dε φε) Dε p) :
    let x := |p.1|
    let v := partialV D
    let ve := partialV Dε
    κ*x^(β+1) ≤ v r p → κ*x^(β+1) ≤ ve rε p →
    |v φ p| ≤ C*x^β → |v (v φ) p| ≤ C*x^(2*β) →
    |v (v r) p| ≤ C*x^(2*β+1) → |ve (ve rε) p| ≤ C*x^(2*β+1) →
    |ve rε p-v r p| ≤ B*ε*x^(β+1-η) →
    |ve (ve rε) p-v (v r) p| ≤ B*ε*x^(2*β+1-η) →
    |ve φε p-(1-ε)*v φ p| ≤ B*ε*x^(β-η) →
    |ve (ve φε) p-(1-ε)*v (v φ) p| ≤ B*ε*x^(2*β-η) →
    |BdBondi.radial Dε rε φε p-(1-ε)*BdBondi.radial D r φ p| ≤
      (κ⁻¹+C*κ⁻¹^2)*B*ε*x^(-1-η) ∧
    |BdBondi.radial Dε rε (BdBondi.radial Dε rε φε) p -
        (1-ε)*BdBondi.radial D r (BdBondi.radial D r φ) p| ≤
      (κ⁻¹^2+4*C*κ⁻¹^3+3*C^2*κ⁻¹^4)*B*ε*x^(-2-η) := by
  intro x v ve ha hae hp hq hb hbe hda hdb hdp hdq
  have hx' : 0 < x := hx
  let s := 1-ε
  let δ := B*ε*x^(-η)
  have hpow (i : ℝ) : 0 < x^i := Real.rpow_pos_of_pos hx' _
  have hNormalize {a i : ℝ} (h : |a| ≤ C*x^i) : |a/x^i| ≤ C := by
    rw [abs_div,abs_of_pos (hpow i)]
    exact (div_le_iff₀ (hpow i)).2 h
  have hDiffNormalize {a b i : ℝ} (h : |a-b| ≤ B*ε*x^(i-η)) :
      |a/x^i-b/x^i| ≤ δ := by
    rw [← sub_div,abs_div,abs_of_pos (hpow i)]
    refine (div_le_iff₀ (hpow i)).2 (h.trans_eq ?_)
    dsimp [δ]
    rw [mul_assoc (B*ε), ← Real.rpow_add hx']
    congr 2
    ring
  have hNormalizeScalar {a b i : ℝ} (h : |a-s*b| ≤ B*ε*x^(i-η)) :
      |a/x^i-s*(b/x^i)| ≤ δ := by
    rw [← mul_div_assoc]
    exact hDiffNormalize h
  have hs : |s| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hε.2)]
    exact sub_le_self _ hε.1
  obtain ⟨hOne,hTwo⟩ := exteriorNormalizedScalarDifferences hκ hC (by positivity [hε.1] : 0 ≤ δ)
    hs ((le_div_iff₀ (hpow (β+1))).2 ha) ((le_div_iff₀ (hpow (β+1))).2 hae)
    (hNormalize hp) (hNormalize hq) (hNormalize hbe) (hNormalize hb)
    (hDiffNormalize hda) (hNormalizeScalar hdp) (hNormalizeScalar hdq) (hDiffNormalize hdb)
  have hSlope : 0 < v r p := (mul_pos hκ (hpow _)).trans_le ha
  have hSlopeε : 0 < ve rε p := (mul_pos hκ (hpow _)).trans_le hae
  have h1 (a b : ℝ) (hn : b ≠ 0) :
      (a/x^β)/(b/x^(β+1)) = x*(a/b) := by
    rw [Real.rpow_add hx', Real.rpow_one]
    field_simp [(hpow β).ne', hx'.ne']
  have h2 (a b d e : ℝ) (hn : b ≠ 0) :
      (a/x^(2*β))/(b/x^(β+1))^2 -
          (d/x^(2*β+1))*(e/x^β)/(b/x^(β+1))^3 =
        x^2*(a/b^2-d*e/b^3) := by
    rw [Real.rpow_add hx' (2*β) 1, Real.rpow_add hx' β 1, Real.rpow_one,
      show 2*β = β*(2:ℕ) by norm_num [mul_comm], Real.rpow_mul_natCast hx'.le]
    field_simp [(hpow β).ne', hx'.ne']
  rw [h1 _ _ hSlopeε.ne',h1 _ _ hSlope.ne',mul_left_comm s,← mul_sub,
    abs_mul,abs_of_pos hx'] at hOne
  rw [h2 _ _ _ _ hSlopeε.ne',h2 _ _ _ _ hSlope.ne',mul_left_comm s,← mul_sub,
    abs_mul,abs_of_nonneg (sq_nonneg x)] at hTwo
  have hUnscale (i : ℕ) {A K : ℝ} (hb : x^i*|A| ≤ K*δ) :
      |A| ≤ K*B*ε*x^(-(i:ℝ)-η) := by
    refine (le_of_mul_le_mul_left (hb.trans_eq ?_) (pow_pos hx' i))
    dsimp [δ]
    calc
      K * (B*ε*x^(-η)) = K*B*ε*x^(-η) := by ring
      _ = x^i*(K*B*ε*x^(-(i:ℝ)-η)) := by
        rw [← Real.rpow_natCast x i, ← mul_assoc (x^(i:ℝ)),
          mul_comm (x^(i:ℝ)) (K*B*ε), mul_assoc (K*B*ε), ← Real.rpow_add hx',
          show (i:ℝ)+(-(i:ℝ)-η) = -η by ring]
  constructor
  · unfold BdBondi.radial
    simpa only [Nat.cast_one,pow_one] using hUnscale 1 (by simpa only [pow_one] using hOne)
  · rw [exteriorRadialSecond hD hr hφ hSlope.ne', exteriorRadialSecond hDε hrε hφε hSlopeε.ne']
    have h := hUnscale 2 hTwo
    norm_num only [Nat.cast_ofNat] at h
    convert h using 1
    ring

/-- Graph node BN-05e (BNASM-CLOSE §5.2 and TeX L.2830–2845).
The exterior term of the four-region assembly has the same-label
radius and positive scalar-jet comparisons on the full incoming radial
domains. The comparison interval starts at zero in the outgoing label.
The radius row is obtained by integrating from the zero ray and has the
printed loss `2*η`. -/
theorem bn05e_exteriorIncomingPaired_fromNullJets
    {D Dε : Set (ℝ × ℝ)} {r rε φ φε : ℝ × ℝ → ℝ}
    {a l l₀ W V₀ β η ε κ C B Bzero : ℝ}
    (ha : a < 0) (ha₁ : |a| ≤ 1) (hη : 0 ≤ η)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hBzero : 0 ≤ Bzero)
    (hε : ε ∈ Icc (0 : ℝ) 1)
    (hl : l ≤ 0) (hl₀ : l₀ ≤ 0) (hW : W ∈ Ioc (0 : ℝ) 1) (hWV : W ≤ V₀)
    (hD : UniqueDiffOn ℝ D) (hDε : UniqueDiffOn ℝ Dε)
    (hCone : MapsTo (fun w => (a,w)) (Icc l₀ V₀) D)
    (hConeε : MapsTo (fun w => (a,w)) (Icc l W) Dε)
    (hr : ContDiffOn ℝ 3 r D) (hrε : ContDiffOn ℝ 3 rε Dε)
    (hφ : ContDiffOn ℝ 2 φ D) (hφε : ContDiffOn ℝ 2 φε Dε)
    (hSlope : ∀ w ∈ Icc l₀ V₀, 0 < partialV D r (a,w))
    (hSlopeε : ∀ w ∈ Icc l W, 0 < partialV Dε rε (a,w)) :
    let x := |a|
    let v := partialV D
    let ve := partialV Dε
    let J := Icc (r (a,l₀)) (r (a,V₀))
    let Jε := Icc (rε (a,l)) (rε (a,W))
    let f := BnChainB.coneDatum a l₀ V₀ r φ
    let fε := BnChainB.coneDatum a l W rε φε
    let K := max ((κ⁻¹+C*κ⁻¹^2)*B*x^(-1-η))
      ((κ⁻¹^2+4*C*κ⁻¹^3+3*C^2*κ⁻¹^4)*B*x^(-2-η))
    |rε (a,0)-r (a,0)| ≤ Bzero * ε * x^(β+1-η) →
    (∀ w ∈ Icc 0 W, let p := (a,w)
      κ*x^(β+1) ≤ v r p ∧ κ*x^(β+1) ≤ ve rε p ∧
      |v φ p| ≤ C*x^β ∧ |v (v φ) p| ≤ C*x^(2*β) ∧
      |v (v r) p| ≤ C*x^(2*β+1) ∧ |ve (ve rε) p| ≤ C*x^(2*β+1) ∧
      |ve rε p-v r p| ≤ B*ε*x^(β+1-η) ∧
      |ve (ve rε) p-v (v r) p| ≤ B*ε*x^(2*β+1-η) ∧
      |ve φε p-(1-ε)*v φ p| ≤ B*ε*x^(β-η) ∧
      |ve (ve φε) p-(1-ε)*v (v φ) p| ≤ B*ε*x^(2*β-η)) →
    ∀ w ∈ Icc 0 W,
      |rε (a,w)-r (a,w)| ≤ (Bzero+B)*ε*x^(β+1-2*η) ∧
      ∀ j ∈ Icc (1 : ℕ) 2,
        |iteratedDerivWithin j fε Jε (rε (a,w)) -
          (1-ε)*iteratedDerivWithin j f J (r (a,w))| ≤ K*ε := by
  intro x v ve J Jε f fε K hZero hRows w hw
  have hx : 0 < x := abs_pos.mpr ha.ne
  have hInc : Icc 0 W ⊆ Icc l₀ V₀ := Icc_subset_Icc hl₀ hWV
  have hIncε : Icc 0 W ⊆ Icc l W := Icc_subset_Icc_left hl
  have hSub : Icc a a ×ˢ Icc 0 W ⊆ D := by
    rintro ⟨u,z⟩ hz
    have hu : u = a := le_antisymm hz.1.2 hz.1.1
    subst u
    exact hCone (hInc hz.2)
  have hSubε : Icc a a ×ˢ Icc 0 W ⊆ Dε := by
    rintro ⟨u,z⟩ hz
    have hu : u = a := le_antisymm hz.1.2 hz.1.1
    subst u
    exact hConeε (hIncε hz.2)
  have hRadius := exteriorRadiusDifference_fromZeroRay hε.1 hB hW.1.le hSubε hSub
    (hrε.differentiableOn (by norm_num)) (hr.differentiableOn (by norm_num))
    (fun u hu => by simpa only [le_antisymm hu.2 hu.1] using hZero)
    (fun u hu z hz => by simpa only [le_antisymm hu.2 hu.1] using (hRows z hz).2.2.2.2.2.2.1)
    a ⟨le_rfl,le_rfl⟩ w hw
  have hWeight : x^(β+1-η) ≤ x^(β+1-2*η) :=
    Real.rpow_le_rpow_of_exponent_ge hx ha₁ (by linarith only [hη])
  have hCoeff : Bzero + W*B ≤ Bzero+B :=
    add_le_add le_rfl (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hW.2 hB)
  refine ⟨hRadius.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCoeff hε.1) hWeight
    (Real.rpow_nonneg hx.le _) (by positivity [hε.1])), ?_⟩
  obtain ⟨_,_,_,hJets⟩ := incomingConeBondiJetIdentities
    (hl₀.trans_lt (hW.1.trans_le hWV)) hD hCone hr hφ hSlope
  obtain ⟨_,_,_,hJetsε⟩ := incomingConeBondiJetIdentities
    (hl.trans_lt hW.1) hDε hConeε hrε hφε hSlopeε
  obtain ⟨_,h₁,h₂⟩ := hJets w (hInc hw)
  obtain ⟨_,he₁,he₂⟩ := hJetsε w (hIncε hw)
  have hp := hCone (hInc hw)
  have hpε := hConeε (hIncε hw)
  obtain ⟨hA,hAe,hP,hQ,hR,hRe,hdA,hdR,hdP,hdQ⟩ := hRows w hw
  obtain ⟨hc₁,hc₂⟩ := exteriorDifference_radialScalar (p := (a,w)) hx hκ hC hB hε
    (hD _ hp) (hDε _ hpε)
    (differentiableWithinAt_partialV (hr.of_le (by norm_num)) hD hp)
    (differentiableWithinAt_partialV (hrε.of_le (by norm_num)) hDε hpε)
    (differentiableWithinAt_partialV hφ hD hp)
    (differentiableWithinAt_partialV hφε hDε hpε)
    hA hAe hP hQ hR hRe hdA hdR hdP hdQ
  intro j hj
  have hj₁ := hj.1
  have hj₂ := hj.2
  interval_cases j
  · rw [he₁,h₁]
    exact hc₁.trans ((by ring : (κ⁻¹+C*κ⁻¹^2)*B*ε*x^(-1-η) =
        ((κ⁻¹+C*κ⁻¹^2)*B*x^(-1-η))*ε).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1))
  · rw [he₂,h₂]
    exact hc₂.trans ((by ring : (κ⁻¹^2+4*C*κ⁻¹^3+3*C^2*κ⁻¹^4)*B*ε*x^(-2-η) =
        ((κ⁻¹^2+4*C*κ⁻¹^3+3*C^2*κ⁻¹^4)*B*x^(-2-η))*ε).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1))

end CriticalCollapse.NonColl
