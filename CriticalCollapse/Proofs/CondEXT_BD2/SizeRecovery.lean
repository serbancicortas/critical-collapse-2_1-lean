module

public import CriticalCollapse.Proofs.Remainder.ActualBondiChart
public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section

namespace CriticalCollapse.Cond

open Set P66ExtA Remainder

/-- Recover physical first scalar and radius sizes from the Bondi rows on
the actual image intervals. -/
theorem exterior_firstSize_from_bondi {a b W Λ β S B : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ ≤ 0) (hab : a < b) (hb : b < 0)
    (hW : 0 < W) (hS : 0 < S) (hB : 0 ≤ B) :
    let Q := exteriorRectangle a b W
    let L := Icc (0 : ℝ) W
    IsDoubleNullSolution 3 Λ Q Ω r φ →
    (∀ p ∈ Q, 0 < r p ∧ 0 < partialV Q r p ∧
      partialV Q r p ≤ S * |p.1|^(β+1)) →
    (∀ u ∈ Icc a b,
      let R := fun v => r (u,v)
      let J := Icc (R 0) (R W)
      let Z := Function.invFunOn R L
      let Φ := fun ρ => φ (u,Z ρ)
      let N := fun ρ => partialU Q φ (u,Z ρ)
      let g := fun ρ => Gt36.bondiGammabar Q r (u,Z ρ)
      ∀ v ∈ L,
        |derivWithin Φ J (R v)| ≤ B/|u| ∧ |N (R v)| ≤ B/|u| ∧ |g (R v)| ≤ B) →
    ∀ p ∈ Q, |partialV Q φ p| ≤ (B*S)*|p.1|^β ∧
      |partialU Q φ p| ≤ B/|p.1| ∧ |partialU Q r p| ≤ B/2 := by
  intro Q L hsol hSize hBondi p hp
  obtain ⟨u,v⟩ := p
  have hx : 0 < |u| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  obtain ⟨_,hmap,hR,hΦ,_,_,hpull,hval,_⟩ := exterior_bondi_chart hΛ a b W hab hW Ω r φ hsol
    (fun p hp => (hSize p hp).1) (fun p hp => (hSize p hp).2.1) u hp.1
  obtain ⟨hΦb,hNb,hgb⟩ := hBondi u hp.1 v hp.2
  obtain ⟨_,hg,hN,hRv,_,hφv,_⟩ := hval v hp.2
  have hRvpos := (hSize (u,v) hp).2.1
  have he := remainder_radialPullback_first (uniqueDiffOn_Icc hW) hp.2 hmap
    (hΦ.differentiableOn (by norm_num) _ (hmap hp.2))
    (hR.differentiableOn (by norm_num) _ hp.2) (hRv.trans_ne hRvpos.ne') hpull
  rw [hφv,hRv] at he
  dsimp only at hΦb
  rw [he,abs_div,abs_of_pos hRvpos] at hΦb
  refine ⟨?_,hN ▸ hNb,?_⟩
  · have h := (div_le_iff₀ hRvpos).mp hΦb
    calc
      _ ≤ B / |u| * partialV Q r (u,v) := h
      _ ≤ B / |u| * (S * |u|^(β+1)) :=
        mul_le_mul_of_nonneg_left (hSize _ hp).2.2 (div_nonneg hB hx.le)
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]; field_simp
  · rw [hg, abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at hgb
    linarith only [hgb]

/-- The outgoing Ray equation bounds the absolute second radius jet once
the lapse slope is bounded. -/
theorem exterior_radiusVV_size {Q : Set (ℝ × ℝ)} {Λ β S M : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hsol : IsDoubleNullSolution 3 Λ Q Ω r φ) (hp : p ∈ Q)
    (hx : 0 < |p.1|) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hω : |partialV Q (fun z => Real.log (Ω z)) p| ≤ M*|p.1|^β)
    (hV : |partialV Q r p| ≤ S*|p.1|^(β+1))
    (hr : |r p| ≤ S*|p.1|) (hφ : |partialV Q φ p| ≤ S*|p.1|^β) :
    |partialV Q (partialV Q r) p| ≤ (M*S+S^3)*|p.1|^(2*β+1) := by
  have he := (BPIds2.gt04_constraints_of_ray hsol.2.1
    (hsol.2.2.2.1.of_le (by norm_num)) (hsol.2.2.1.of_le (by norm_num))
    hp (hsol.2.2.2.2.2.1 p hp) (hsol.2.2.2.2.2.2 p hp).2.2.2.1
    (hsol.2.2.2.2.2.2 p hp).2.2.2.2).2
  dsimp only [GT03.constraintV] at he
  have hRay : partialV Q (partialV Q r) p =
      partialV Q (fun x => Real.log (Ω x)) p * partialV Q r p -
        r p * partialV Q φ p ^ 2 := by linarith only [he]
  rw [hRay]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_pow, add_mul]
  apply add_le_add
  · calc
      _ ≤ (M*|p.1|^β)*(S*|p.1|^(β+1)) := mul_le_mul hω hV (abs_nonneg _) (by positivity)
      _ = _ := by
        have hw : |p.1|^β * |p.1|^(β+1) = |p.1|^(2*β+1) := by
          rw [← Real.rpow_add hx]
          congr 1
          ring
        rw [← hw]
        ring
  · calc
      _ ≤ (S*|p.1|)*(S*|p.1|^β)^2 := mul_le_mul hr (pow_le_pow_left₀ (abs_nonneg _) hφ 2) (by positivity) (by positivity)
      _ = _ := by
        rw [show 2*β+1 = β*2+1 by ring, Real.rpow_add hx, Real.rpow_one,
          Real.rpow_mul hx.le, Real.rpow_two]
        ring

/-- Convert absolute Bondi scalar sizes and an absolute radius second jet
to the physical outgoing second scalar jet. -/
theorem exterior_scalarVV_size {a b W Λ β S B M : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ ≤ 0) (hab : a < b) (hb : b < 0)
    (hW : 0 < W) (hS : 0 ≤ S) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    let Q := exteriorRectangle a b W
    let L := Icc (0 : ℝ) W
    IsDoubleNullSolution 3 Λ Q Ω r φ →
    (∀ p ∈ Q, 0 < r p ∧ 0 < partialV Q r p) →
    ∀ u ∈ Icc a b,
      let R := fun v => r (u,v)
      let J := Icc (R 0) (R W)
      let Φ := fun ρ => φ (u,Function.invFunOn R L ρ)
      ∀ v ∈ L,
        |partialV Q r (u,v)| ≤ S * |u|^(β+1) →
        |partialV Q (partialV Q r) (u,v)| ≤ M * |u|^(2*β+1) →
        |derivWithin Φ J (R v)| ≤ B/|u| →
        |iteratedDerivWithin 2 Φ J (R v)| ≤ B/|u|^2 →
        |partialV Q (partialV Q φ) (u,v)| ≤ (B*S^2+B*M)*|u|^(2*β) := by
  intro Q L hsol hPos u hu R J Φ v hv hrv hrvv hΦ₁ hΦ₂
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
  obtain ⟨hRW,hmap,hR,hΦ,_,_,hpull,hval,_⟩ := exterior_bondi_chart hΛ a b W hab hW Ω r φ hsol
    (fun p hp => (hPos p hp).1) (fun p hp => (hPos p hp).2) u hu
  obtain ⟨_,_,_,hRv,hRvv,hφv,hφvv⟩ := hval v hv
  have hvpos : 0 < partialV Q r (u,v) := (hPos _ ⟨hu,hv⟩).2
  have hvne : derivWithin R L v ≠ 0 := hRv.trans_ne hvpos.ne'
  have hfirst := remainder_radialPullback_first (uniqueDiffOn_Icc hW) hv hmap
    (hΦ.differentiableOn (by norm_num) _ (hmap hv))
    (hR.differentiableOn (by norm_num) _ hv) hvne hpull
  have hsecond := BondiConv2.radialSecond ((hΦ _ (hmap hv)).of_le (by norm_num))
    (hR _ hv) (uniqueDiffOn_Icc hRW) (uniqueDiffOn_Icc hW) hv hmap hvne
  rw [iteratedDerivWithin_congr hpull hv,derivWithin_congr hpull (hpull hv)] at hsecond
  rw [hφv,hRv] at hfirst
  rw [hRvv,hφvv,hφv,hRv] at hsecond
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hsecond
  have heq : partialV Q (partialV Q φ) (u,v) =
      iteratedDerivWithin 2 Φ J (R v)*(partialV Q r (u,v))^2 +
        derivWithin Φ J (R v)*partialV Q (partialV Q r) (u,v) := by
    change derivWithin Φ J (R v) = partialV Q φ (u,v) / partialV Q r (u,v) at hfirst
    change iteratedDerivWithin 2 Φ J (R v) =
      partialV Q (partialV Q φ) (u,v) / (partialV Q r (u,v))^2 -
        partialV Q (partialV Q r) (u,v) * partialV Q φ (u,v) / (partialV Q r (u,v))^3 at hsecond
    rw [hfirst,hsecond]
    field_simp [hvpos.ne']
    <;> ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_mul,add_mul]
  apply add_le_add
  · calc
      _ ≤ (B/|u|^2)*(S*|u|^(β+1))^2 :=
        mul_le_mul hΦ₂ (pow_le_pow_left₀ (abs_nonneg _) hrv 2) (by positivity) (by positivity)
      _ = _ := by
        rw [Real.rpow_add hx, Real.rpow_one, show (2*β) = β*2 by ring,
          Real.rpow_mul hx.le, Real.rpow_two]
        field_simp
        <;> ring
  · calc
      _ ≤ (B/|u|)*(M*|u|^(2*β+1)) := mul_le_mul hΦ₁ hrvv (abs_nonneg _) (by positivity)
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]; field_simp

end CriticalCollapse.Cond
