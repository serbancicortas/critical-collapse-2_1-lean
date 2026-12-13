module

public import CriticalCollapse.Proofs.Core239.Taylor

@[expose] public section
namespace CriticalCollapse.Core239
open Set Filter Topology YClass

/-- Graph node CTX-VC, nonempty-ball step:
constant continuation of F″ preserves its exact Holder bound. -/
theorem taylorSecond_holder {β η : ℝ} (hη : 0 < η) (hβ : 0 ≤ β)
    {F : ℝ → ℝ} (hF : MemC2Holder β η F) :
    ∀ x y : ℝ, |taylorSecond η F x - taylorSecond η F y| ≤
      holderSemi β η (iteratedDerivWithin 2 F (Icc 0 η)) * |x - y| ^ β := by
  intro x y
  let px := projIcc 0 η hη.le x
  let py := projIcc 0 η hη.le y
  have hH : 0 ≤ holderSemi β η (iteratedDerivWithin 2 F (Icc 0 η)) :=
    Inv216.norm_two_nonneg_holder
  change |iteratedDerivWithin 2 F (Icc 0 η) px - iteratedDerivWithin 2 F (Icc 0 η) py| ≤ _
  by_cases he : (px : ℝ) = py
  · rw [he, sub_self, abs_zero]
    positivity
  have hp : 0 < |(px : ℝ) - py| := abs_pos.mpr (sub_ne_zero.mpr he)
  have hq := le_csSup hF.2 ⟨(px : ℝ), px.2, (py : ℝ), py.2, he, rfl⟩
  have hq' := (div_le_iff₀ (Real.rpow_pos_of_pos hp β)).mp hq
  have hl : |(px : ℝ) - py| ≤ |x - y| := by
    have hh := (LipschitzWith.projIcc hη.le).dist_le_mul x y
    simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using hh
  exact hq'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hl hβ) hH)

/-- Graph node CTX-VC, nonempty-ball step:
the Taylor extension belongs to the actual pinned ball whenever the
source small extension-length cap holds. The C² bound and Holder
bound are separate, as required by the node. -/
theorem ctxVc_taylor_mem {β η δ ε K R : ℝ} {F : ℝ → ℝ}
    (hη : 0 < η) (hηδ : η ≤ δ) (hδε : δ ≤ η + ε) (hβ : 0 ≤ β)
    (hK : 1 ≤ K) (_hε : 0 ≤ ε) (hmove : ε * (K + 1) ≤ 1 / 8)
    (hF : MemC2Holder β η F) (hFK : ckNorm 2 η F ≤ K)
    (hR : holderSemi β η (iteratedDerivWithin 2 F (Icc 0 η)) ≤ R) :
    taylorExtension η F ∈ pinnedBall β η δ (K + 1) R F := by
  obtain ⟨hE, hd0, hd1, hpin0, hpin1⟩ := taylorExtension_jets hη hF.1
  have hδ := hη.trans_le hηδ
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hqbound (x : ℝ) : |taylorSecond η F x| ≤ K := by
    have hm : max (0 : ℝ) (min η x) ∈ Icc 0 η :=
      ⟨le_max_left _ _, max_le hη.le (min_le_left _ _)⟩
    exact (abs_le_ckNorm hF.1 le_rfl hm).trans hFK
  have hfbound (j : ℕ) (hj : j ≤ 2) (x : ℝ) (hx : x ∈ Icc 0 η) :
      |iteratedDerivWithin j F (Icc 0 η) x| ≤ K :=
    (abs_le_ckNorm hF.1 hj hx).trans hFK
  have hE1bound : ∀ x ∈ Icc 0 δ, |taylorFirst η F x| ≤ K + 1 := by
    intro x hx
    by_cases hxη : x ≤ η
    · rw [hpin1 ⟨hx.1, hxη⟩]
      have hh : |derivWithin F (Icc 0 η) x| ≤ K := by
        simpa only [iteratedDerivWithin_one] using hfbound 1 (by omega) x ⟨hx.1, hxη⟩
      linarith
    · have hηx : η ≤ x := le_of_not_ge hxη
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z (_hz : z ∈ Icc η x) => (hd1 z).hasDerivWithinAt)
        (fun z (_hz : z ∈ Icc η x) => by simpa only [Real.norm_eq_abs] using hqbound z)
        (convex_Icc η x) (left_mem_Icc.mpr hηx) (right_mem_Icc.mpr hηx)
      have hm' : |taylorFirst η F x - taylorFirst η F η| ≤ K * ε := by
        have ha : |x - η| ≤ ε := by rw [abs_of_nonneg (sub_nonneg.mpr hηx)]; linarith [hx.2]
        have hmreal : |taylorFirst η F x - taylorFirst η F η| ≤ K * |x - η| :=
          by simpa only [Real.norm_eq_abs] using hm
        exact hmreal.trans (mul_le_mul_of_nonneg_left ha hK0)
      have hbase : |taylorFirst η F η| ≤ K := by
        rw [hpin1 ⟨hη.le, le_rfl⟩]
        simpa only [iteratedDerivWithin_one] using hfbound 1 (by omega) η ⟨hη.le, le_rfl⟩
      have heK : K * ε ≤ 1 / 8 := by nlinarith
      have ha := abs_sub_le (taylorFirst η F x) (taylorFirst η F η) 0
      simp only [sub_zero] at ha
      linarith
  have hE0bound : ∀ x ∈ Icc 0 δ, |taylorExtension η F x| ≤ K + 1 := by
    intro x hx
    by_cases hxη : x ≤ η
    · rw [hpin0 ⟨hx.1, hxη⟩]
      have hb := hfbound 0 (by omega) x ⟨hx.1, hxη⟩
      simp only [iteratedDerivWithin_zero] at hb
      linarith
    · have hηx : η ≤ x := le_of_not_ge hxη
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z (_hz : z ∈ Icc η x) => (hd0 z).hasDerivWithinAt)
        (fun z hz => by simpa only [Real.norm_eq_abs] using
          (hE1bound z ⟨hη.le.trans hz.1, hz.2.trans hx.2⟩))
        (convex_Icc η x) (left_mem_Icc.mpr hηx) (right_mem_Icc.mpr hηx)
      have hm' : |taylorExtension η F x - taylorExtension η F η| ≤ (K + 1) * ε := by
        have ha : |x - η| ≤ ε := by rw [abs_of_nonneg (sub_nonneg.mpr hηx)]; linarith [hx.2]
        have hmreal : |taylorExtension η F x - taylorExtension η F η| ≤ (K + 1) * |x - η| :=
          by simpa only [Real.norm_eq_abs] using hm
        exact hmreal.trans (mul_le_mul_of_nonneg_left ha (by linarith))
      have hbase : |taylorExtension η F η| ≤ K := by
        rw [hpin0 ⟨hη.le, le_rfl⟩]
        simpa only [iteratedDerivWithin_zero] using hfbound 0 (by omega) η ⟨hη.le, le_rfl⟩
      have ha := abs_sub_le (taylorExtension η F x) (taylorExtension η F η) 0
      simp only [sub_zero] at ha
      nlinarith
  have he1 : EqOn (derivWithin (taylorExtension η F) (Icc 0 δ)) (taylorFirst η F) (Icc 0 δ) :=
    fun x hx => (hd0 x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hδ) x hx)
  have he2 : EqOn (iteratedDerivWithin 2 (taylorExtension η F) (Icc 0 δ))
      (taylorSecond η F) (Icc 0 δ) := by
    intro x hx
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr he1 (he1 hx)]
    exact (hd1 x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hδ) x hx)
  have hHB : BddAbove (holderSet β δ (iteratedDerivWithin 2 (taylorExtension η F) (Icc 0 δ))) ∧
      holderSemi β δ (iteratedDerivWithin 2 (taylorExtension η F) (Icc 0 δ)) ≤ R := by
    have hR0 : 0 ≤ R := Inv216.norm_two_nonneg_holder.trans hR
    have hb : ∀ q ∈ holderSet β δ (iteratedDerivWithin 2 (taylorExtension η F) (Icc 0 δ)), q ≤ R := by
      rintro q ⟨x, hx, y, hy, hxy, rfl⟩
      rw [he2 hx, he2 hy, div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) β)]
      exact (taylorSecond_holder hη hβ hF x y).trans
        (mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg (abs_nonneg _) β))
    exact ⟨⟨R, hb⟩, Real.sSup_le hb hR0⟩
  refine ⟨⟨hE.contDiffOn, hHB.1⟩, hpin0, ?_, hHB.2⟩
  apply ckNorm_le (by linarith : 0 ≤ K + 1)
  intro j hj x hx
  interval_cases j
  · simpa only [iteratedDerivWithin_zero] using hE0bound x hx
  · simpa only [iteratedDerivWithin_one, he1 hx] using hE1bound x hx
  · rw [he2 hx]
    exact (hqbound x).trans (by linarith)

end CriticalCollapse.Core239
