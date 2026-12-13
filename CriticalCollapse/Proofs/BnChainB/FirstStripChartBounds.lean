module

public import CriticalCollapse.Proofs.BnChainB.Chart
public import CriticalCollapse.Proofs.BnChainA.InverseFourth
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function DoubleNull MeasureTheory
open scoped ContDiff

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5), first-strip chart bounds.
On either closed side of the seam, uniform bounds for the source logarithmic
Jacobian and its first three within-interval derivatives give uniform C4
jet bounds for the actual normalized chart and its inverse. The same
constant works as the interval varies. -/
theorem bncdCH_first_strip_chart_of_log_bounds (B : ℝ) (hB : 0 ≤ B) :
    ∃ K ≥ 1, ∀ (a b : ℝ), a < b → ∀ (H F : ℝ → ℝ),
    ContDiffOn ℝ 3 H (Icc a b) →
    (∀ j : ℕ, j ≤ 3 → ∀ x ∈ Icc a b,
      |iteratedDerivWithin j H (Icc a b) x| ≤ B) →
    (∀ x ∈ Icc a b, HasDerivWithinAt F (Real.exp (H x)) (Icc a b) x) →
    let I := Icc a b
    let J := Icc (F a) (F b)
    let G := invFunOn F I
    IsIncrDiffeoOn 4 F G I J ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      (∀ x ∈ I, |iteratedDerivWithin j F I x| ≤ K) ∧
      (∀ y ∈ J, |iteratedDerivWithin j G J y| ≤ K)) ∧
    (∀ x ∈ I, K⁻¹ ≤ derivWithin F I x) ∧
    (∀ y ∈ J, K⁻¹ ≤ derivWithin G J y) := by
  let E := Real.exp B
  have hE : 1 ≤ E := by simpa [E] using Real.exp_le_exp.mpr hB
  have hEp : 0 < E := by linarith
  have hdom : -B-1 < B+1 := by linarith
  obtain ⟨L,hL,hLB⟩ := bncdCH_compact_jet_bound hdom
    (Real.contDiff_exp.contDiffOn (s := Icc (-B-1) (B+1)))
  let K := 1 + E + 5*L*(B+1)^3 + E^2*B + E^3*(2*B^2+B) +
    E^4*(6*B^3+7*B^2+B)
  have hExpBound : 0 ≤ 5*L*(B+1)^3 := by positivity
  have hSecondBound : 0 ≤ E^2*B := by positivity
  have hThirdBound : 0 ≤ E^3*(2*B^2+B) := by positivity
  have hFourthBound : 0 ≤ E^4*(6*B^3+7*B^2+B) := by positivity
  have hEK : E ≤ K := by dsimp [K]; linarith
  refine ⟨K,hE.trans hEK,?_⟩
  intro a b hab H F hH hHB hF I J G
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hf x (hx : x ∈ I) : derivWithin F I x = Real.exp (H x) :=
    (hF x hx).derivWithin (hI x hx)
  have hSmooth : ContDiffOn ℝ 4 F I := by
    rw [show (4 : ℕ∞ω) = 3+1 by norm_num, contDiffOn_succ_iff_derivWithin hI]
    refine ⟨fun x hx => (hF x hx).differentiableWithinAt,by simp,?_⟩
    exact hH.exp.congr hf
  have hD : IsIncrDiffeoOn 4 F G I J := by
    have hDiffeo := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
      (show I.Nontrivial from ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩)
      hSmooth (by norm_num) (fun x hx => by rw [hf x hx]; exact Real.exp_pos _)
    have himage := hSmooth.continuousOn.image_Icc_of_monotoneOn hab.le
      hDiffeo.strictMonoOn.monotoneOn
    rwa [himage] at hDiffeo
  have hg y (hy : y ∈ J) : derivWithin G J y = Real.exp (0 + (-1)*H (G y)) := by
    rw [hD.derivWithin_inv_eq (by norm_num) hy, hf _ (hD.mapsTo_inv hy), ← Real.exp_neg]
    congr 1
    ring
  have hval x (hx : x ∈ I) : |H x| ≤ B := by
    simpa using hHB 0 (by omega) x hx
  have hbox : MapsTo H I (Icc (-B-1) (B+1)) := by
    intro x hx
    have hb := abs_le.mp (hval x hx)
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  obtain ⟨_,hComp⟩ := bncdCH_composition_bound B L hB hL.le hI
    (uniqueDiffOn_Icc hdom) hH Real.contDiff_exp.contDiffOn hbox
    (fun j _ hj => hHB j hj) hLB
  have hAbsG y (hy : y ∈ J) : |derivWithin G J y| ≤ E := by
    rw [hg y hy, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hh := (abs_le.mp (hval (G y) (hD.mapsTo_inv hy))).1
    linarith
  have hOther := P66ExtB.inverseJacobian_secondThird hD.uniqueDiffOn' hI
    (hD.contDiffOn_inv.of_le (by norm_num)) (hH.of_le (by norm_num)) hD.mapsTo_inv hg
  have hFourth := BnChainA.bnc02_inverse_fourth_bound hD.uniqueDiffOn' hI
    hD.contDiffOn_inv hH hD.mapsTo_inv hg (by norm_num) hB hAbsG
    (fun j _ hj => hHB j hj)
  refine ⟨hD,?_,?_,?_⟩
  · intro j hj hj4
    constructor
    · intro x hx
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [iteratedDerivWithin_succ']
      have hEq : EqOn (derivWithin F I) (Real.exp ∘ H) I := hf
      rw [iteratedDerivWithin_congr hEq hx]
      exact (hComp i (by omega) x hx).trans (by dsimp [K]; linarith)
    · intro y hy
      have hH1 : |derivWithin H I (G y)| ≤ B := by
        simpa only [iteratedDerivWithin_one] using hHB 1 (by omega) _ (hD.mapsTo_inv hy)
      have hH2 := hHB 2 (by omega) _ (hD.mapsTo_inv hy)
      have hJ := hAbsG y hy
      interval_cases j
      · simpa only [iteratedDerivWithin_one] using hJ.trans hEK
      · rw [(hOther y hy).1,abs_mul,abs_mul,abs_pow]
        calc
          _ ≤ E^2*B := by simp only [show |(-1:ℝ)| = 1 by norm_num,one_mul]; gcongr
          _ ≤ K := by dsimp [K]; linarith
      · rw [(hOther y hy).2,abs_mul,abs_mul,abs_pow]
        calc
          _ ≤ 1*E^3*(2*B^2+B) := by
            gcongr
            · norm_num
            · calc
                _ ≤ |2*(-1)*(derivWithin H I (G y))^2| +
                    |iteratedDerivWithin 2 H I (G y)| := abs_add_le _ _
                _ = 2*|derivWithin H I (G y)|^2 +
                    |iteratedDerivWithin 2 H I (G y)| := by
                  rw [abs_mul,abs_pow,show |(2:ℝ)*(-1)| = 2 by norm_num]
                _ ≤ 2*B^2+B := by gcongr
          _ ≤ K := by dsimp [K]; simp only [one_mul]; linarith
      · exact (hFourth y hy).trans (by dsimp [K]; linarith)
  · intro x hx
    rw [hf x hx]
    calc
      K⁻¹ ≤ E⁻¹ := inv_anti₀ hEp hEK
      _ = Real.exp (-B) := (Real.exp_neg B).symm
      _ ≤ Real.exp (H x) := Real.exp_le_exp.mpr (abs_le.mp (hval x hx)).1
  · intro y hy
    rw [hg y hy]
    calc
      K⁻¹ ≤ E⁻¹ := inv_anti₀ hEp hEK
      _ = Real.exp (-B) := (Real.exp_neg B).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hh := (abs_le.mp (hval (G y) (hD.mapsTo_inv hy))).2
        linarith)

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5), actual first-strip integral.
The original normalization is used on both sides of the seam. Each side
has a C4 inverse onto its own image and a C3 logarithmic lapse correction,
with a common constant fixed before the endpoints and the chart. -/
theorem bncdCH_first_strip_integral_sides (B : ℝ) (hB : 0 ≤ B) :
    ∃ K ≥ 1, ∀ (a seam b : ℝ), a < seam → seam < b → ∀ H : ℝ → ℝ,
    ContinuousOn H (Icc a b) →
    (∀ l u : ℝ, (l = a ∧ u = seam) ∨ (l = seam ∧ u = b) →
      ContDiffOn ℝ 3 H (Icc l u) ∧
      (∀ j : ℕ, j ≤ 3 → ∀ x ∈ Icc l u,
        |iteratedDerivWithin j H (Icc l u) x| ≤ B)) →
    ∀ l u : ℝ, (l = a ∧ u = seam) ∨ (l = seam ∧ u = b) →
    let F := fun V => b + ∫ t in b..V, Real.exp (H t)
    let I := Icc l u
    let J := Icc (F l) (F u)
    let G := invFunOn F I
    IsIncrDiffeoOn 4 F G I J ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      (∀ x ∈ I, |iteratedDerivWithin j F I x| ≤ K) ∧
      (∀ y ∈ J, |iteratedDerivWithin j G J y| ≤ K)) ∧
    (∀ x ∈ I, K⁻¹ ≤ derivWithin F I x) ∧
    (∀ y ∈ J, K⁻¹ ≤ derivWithin G J y) ∧
    ContDiffOn ℝ 3 (fun x => Real.log (derivWithin F I x)) I ∧
    (∀ j : ℕ, j ≤ 3 → ∀ x ∈ I,
      |iteratedDerivWithin j (fun x => Real.log (derivWithin F I x)) I x| ≤ B) := by
  obtain ⟨K,hK,hChart⟩ := bncdCH_first_strip_chart_of_log_bounds B hB
  refine ⟨K,hK,?_⟩
  intro a seam b ha hb H hH hSides l u hSide F I J G
  obtain ⟨smooth,hJets⟩ := hSides l u hSide
  have hl : l < u := by
    rcases hSide with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ha
    · exact hb
  have hsub : I ⊆ Icc a b := by
    rcases hSide with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Icc_subset_Icc le_rfl hb.le
    · exact Icc_subset_Icc ha.le le_rfl
  have hF x (hx : x ∈ I) : HasDerivWithinAt F (Real.exp (H x)) I x := by
    have hx' := hsub hx
    have hc : ContinuousOn (fun t => Real.exp (H t)) (Icc a b) := Real.continuous_exp.comp_continuousOn hH
    have hi : IntervalIntegrable (fun t => Real.exp (H t)) volume b x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_ge hx'.2]
      exact hc.mono (Icc_subset_Icc hx'.1 le_rfl)
    let : Fact (x ∈ Icc a b) := ⟨hx'⟩
    exact ((intervalIntegral.integral_hasDerivWithinAt_right hi
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hc x hx')).const_add b).mono hsub
  obtain ⟨hd,hjet,hf,hg⟩ := hChart l u hl H F smooth hJets hF
  have hLog : EqOn (fun x => Real.log (derivWithin F I x)) H I := by
    intro x hx
    change Real.log (derivWithin F I x) = H x
    rw [(hF x hx).derivWithin (uniqueDiffOn_Icc hl x hx),Real.log_exp]
  refine ⟨hd,hjet,hf,hg,smooth.congr hLog,?_⟩
  intro j hj x hx
  rw [iteratedDerivWithin_congr hLog hx]
  exact hJets j hj x hx

end CriticalCollapse.BnChainB
