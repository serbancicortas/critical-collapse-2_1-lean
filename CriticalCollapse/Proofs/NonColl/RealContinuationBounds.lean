module

public import CriticalCollapse.Proofs.NonColl.RealPreliminary
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapSublevels

@[expose] public section

namespace CriticalCollapse.NonColl

open Set DoubleNull Riixi300 RiiOwnerA

/-- The A4 sublevel deactivates the lapse denominator truncation for the
entire real-parameter range of L94-AUDIT. -/
theorem l94Audit_realTruncationInactive {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ p ∈ regionII c Λ uIn, ∀ rv : ℝ,
      |rv - dvRA c Λ p| ≤ |p.1| ^ ((2 - alphaC c) / 2) *
        (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) →
      1 / 4 ≤ rv ∧ max rv (1 / 8) = rv := by
  let q : ℝ := c ^ 2
  let β := 2 - q * (q + 1)
  let k : ℝ := 1 / 2 * (4 : ℝ) ^ (-2 * q - 1 / 2) * (|Λ| / (q + 2))
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := hc1
  have hβ : 0 < β / 2 := by
    dsimp [β]
    nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < q + 2 by positivity)]
  have hk : 0 < k := by dsimp [k]; have hL := abs_pos.mpr hΛ.ne; positivity
  obtain ⟨U1, hU1, H1⟩ := Riia291.power_absorb (a := 0) (b := β / 2) hβ one_pos
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨Uk, hUk, Hk⟩ := Riia291.power_absorb (a := 0) (b := β / 2) hβ one_pos hk
  refine ⟨min U1 Uk, lt_min hU1 hUk, ?_⟩
  intro uIn huIn p hp rv hA4
  have hx : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hxU : |p.1| ≤ min U1 Uk := by rw [abs_of_neg hp.2.1]; linarith [huIn.1, hp.1]
  have hβeq : 2 - alphaC c = β := rfl
  have he1 : |p.1| ^ ((2 - alphaC c) / 2) ≤ 1 / 4 := by
    simpa only [hβeq, Real.rpow_zero, one_mul, mul_one] using H1 |p.1| hx (hxU.trans (min_le_left _ _))
  have hek : |p.1| ^ ((2 - alphaC c) / 2) ≤ k := by
    simpa only [hβeq, Real.rpow_zero, one_mul, mul_one] using Hk |p.1| hx (hxU.trans (min_le_right _ _))
  let Q := |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hda : dvRA c Λ p = 1 / 2 + k * Q := by
    dsimp [dvRA, k, Q, q]; ring
  have hlo : 1 / 4 ≤ rv := by
    rw [hda] at hA4
    have H := (abs_le.mp hA4).1
    change -(|p.1| ^ ((2 - alphaC c) / 2) * (1 + Q)) ≤ rv - (1 / 2 + k * Q) at H
    nlinarith [mul_le_mul_of_nonneg_right hek hQ]
  exact ⟨hlo, max_eq_left (by linarith)⟩



/-- The geometric sublevels imply the quantitative radius and lapse bounds
used in BS3 on a compact negative-v cut, with the actual solution carrier. -/
theorem l94Audit_realContinuationBounds {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ s M : ℝ, s < 0 →
      ∀ D G : Set (ℝ × ℝ), ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCurveCData c Λ uIn D A Ω r φ →
      G ⊆ D → G ⊆ CentreExt.centreTriangle uIn s →
      (∀ p ∈ G ∩ regionII c Λ uIn, regionIIBootXi c Λ uIn p.1 p.2 ⊆ G) →
      (∀ p ∈ G ∩ regionII c Λ uIn,
        |p.1| ^ (-(2 - alphaC c) / 2) *
          (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ)) *
          |Ω p / max (partialV D r p) (1 / 8) - gammaA c Λ p| ≤ 1 ∧
        |p.1| ^ (-(2 - alphaC c) / 2) *
          (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))⁻¹ *
          |partialV D r p - dvRA c Λ p| ≤ 1) →
      (∀ p ∈ G ∩ regionI c Λ uIn, (p.2 - p.1) / 4 ≤ r p ∧ Ω p ≤ M) →
      ∀ p ∈ G, (p.2 - p.1) / 4 ≤ r p ∧
        Ω p ≤ max M (C * |uIn| ^ (c ^ 2) * |s| ^ (-c ^ 2)) := by
  obtain ⟨UT,hUT,HT⟩ := l94Audit_realTruncationInactive hc hc1 hΛ
  obtain ⟨UP,hUP,gl,hgl,gh,hgh,dl,hdl,dh,hdh,Cr,hCr,Cu,hCu,HP⟩ :=
    l94Audit_realPreliminary hc hc1 hΛ A hA
  refine ⟨min UT UP,lt_min hUT hUP,gh * dh,mul_pos hgh hdh,?_⟩
  intro uIn huIn s M hs D G Ω r φ hSol hData hGD hGP hpast hsub hknown p hp
  have hpP := hGP hp
  have hu0 : p.1 < 0 := (hpP.2.1.trans hpP.2.2).trans_lt hs
  by_cases hpI : p ∈ regionI c Λ uIn
  · exact ⟨(hknown p ⟨hp,hpI⟩).1,(hknown p ⟨hp,hpI⟩).2.trans (le_max_left _ _)⟩
  have hpR : p ∈ regionII c Λ uIn := by
    refine ⟨hpP.1,hu0,?_,hpP.2.2.trans_lt hs⟩
    by_contra h
    exact hpI ⟨hpP.1,hu0,hpP.2.1,(lt_of_not_ge h).le⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,min_le_left UT UP],huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_right UT UP],huIn.2⟩
  have hcne : c ≠ 0 := by
    intro he
    norm_num [he] at hc
  let B := Rii283.regionIIUVRect c Λ uIn p.1 p.2
  have hBG : B ⊆ G := by
    change Rii283.regionIIUVRect c Λ uIn p.1 p.2 ⊆ G
    rw [Rii283.regionIIUVRect_eq_sourceSet]
    exact hpast p ⟨hp,hpR⟩
  have hboot (q : ℝ × ℝ) (hq : q ∈ B) :
      |Ω q / partialV D r q - gammaA c Λ q| ≤ |q.1| ^ ((2 - alphaC c) / 2) *
        (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℝ))⁻¹ ∧
      |partialV D r q - dvRA c Λ q| ≤ |q.1| ^ ((2 - alphaC c) / 2) *
        (1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2)) := by
    have hqR := hq.1
    have hx := abs_pos.mpr (show q.1 < 0 from hqR.2.1).ne
    obtain ⟨h3,h4⟩ := hsub q ⟨hBG hq,hqR⟩
    let T := 1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2)
    have hT : 0 < T := by dsimp [T]; positivity
    have hA4 : |partialV D r q - dvRA c Λ q| ≤ |q.1| ^ ((2 - alphaC c) / 2) * T := by
      simpa only [one_mul] using
        (normalized_source_bound_iff (K := (1 : ℝ)) hx hT).1 (by simpa only [neg_div] using h4)
    have hmax := (HT uIn huT q hqR (partialV D r q) hA4).2
    let W := |q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℝ)
    have hW : 0 < W := by dsimp [W]; positivity
    refine ⟨?_,hA4⟩
    change |Ω q / partialV D r q - gammaA c Λ q| ≤
      |q.1| ^ ((2 - alphaC c) / 2) * W⁻¹
    simpa only [one_mul] using
      (normalized_source_bound_iff (K := (1 : ℝ)) hx (inv_pos.mpr hW)).1
        (by simpa only [W,neg_div,inv_inv,Real.rpow_two,hmax] using h3)
  have hself : p ∈ B := by
    change p ∈ Rii283.regionIIUVRect c Λ uIn p.1 p.2
    rw [Rii283.regionIIUVRect_eq_sourceSet]
    exact ⟨hpR,le_rfl,
      (xi_vCurve_le_iff_le_uCurve hcne hΛ hpR.2.1 hpR.2.2.2).1 hpR.2.2.1,le_rfl⟩
  have H := HP uIn huP p.1 p.2 hpR D Ω r φ (hBG.trans hGD) hSol hData
    (fun q hq => (hboot q hq).1) (fun q hq => (hboot q hq).2) p hself
  have hpu : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hpR.2.1,abs_of_neg huIn.2]
    exact neg_le_neg hpP.1
  have hpv : |s| ≤ |p.2| := by
    rw [abs_of_neg hs,abs_of_neg hpR.2.2.2]
    exact neg_le_neg hpP.2.2
  have hpowu := Real.rpow_le_rpow (abs_nonneg _) hpu (sq_nonneg c)
  have hpowv := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hs.ne) hpv (neg_nonpos.mpr (sq_nonneg c))
  have hΩ := H.2.2.1.2.2
  rw [← mul_assoc] at hΩ
  exact ⟨H.2.2.2.2.2.2,
    hΩ.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hpowu (mul_pos hgh hdh).le) hpowv
      (by positivity) (by positivity)).trans (le_max_right _ _))⟩

end CriticalCollapse.NonColl
