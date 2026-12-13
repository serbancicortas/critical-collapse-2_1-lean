module

public import CriticalCollapse.Proofs.BnChainB.FullOutgoingIntegral
public import CriticalCollapse.Proofs.BnChainB.ComposedSideCharts
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function B0 B0x287 Elem BnChainA DoubleNull

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, P₅ and P₆).
Compose the native outgoing integral on both sides of zero with the
actual inverse BNC coordinate. A single compact-parameter bound
controls the two C4 maps and the three log-Jacobian derivatives. -/
theorem bncdCH_compact_common_to_late_chart {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hB0Sol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    (huIn1 : -1 < uIn) {εa εb vStar : ℝ} (ha : 0 < εa) (hvStar : vStar < 0)
    (hTime : ∀ ε ∈ Icc εa εb, uEps ε ∈ Ico uIn 0) :
    ∃ B ≥ (1:ℝ), ∃ L > 0, ∀ ε ∈ Icc εa εb,
      let a := b0VGamma n (uEps ε)
      let I := Icc a V0
      let H := bnc01CommonCoordinate n vStar
      let Hi := invFunOn H I
      let S := Icc (H a) (H V0)
      let F := fun V => ∫ t in (0:ℝ)..V,
        (2*|uEps ε|^(b0c n^2)/
          (Ω (uEps ε,t)/partialV (b0P n uIn V0) r (uEps ε,t)))^(ε*(2-ε))
      let G := invFunOn F I
      let T := Icc (F a) (F V0)
      let x := F ∘ Hi
      let xi := H ∘ G
      IsIncrDiffeoOn 4 x xi S T ∧
      (∀ V ∈ I, x (H V) = F V) ∧
      (∀ V ∈ Icc 0 V0, x (H V) = bnTildeV n uIn V0 Ω r ε V) ∧
      (∀ ξ ∈ S, B⁻¹ ≤ derivWithin x S ξ) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        (∀ ξ ∈ S, |iteratedDerivWithin j x S ξ| ≤ B) ∧
        ∀ w ∈ T, |iteratedDerivWithin j xi T w| ≤ B) ∧
      ContDiffOn ℝ 3 (fun ξ => Real.log (derivWithin x S ξ)) S ∧
      ∀ j : ℕ, j ≤ 3 → ∀ ξ ∈ S,
        |iteratedDerivWithin j (fun t => Real.log (derivWithin x S t)) S ξ| ≤ L := by
  let A := b0VGamma n uIn
  let H := bnc01CommonCoordinate n vStar
  let U := Icc A V0
  let W := Icc (H A) (H V0)
  let H₀ := invFunOn H U
  have hn1 : 1 ≤ n := by omega
  have hAV0 : A < V0 := (b0Vchart_neg (n := n) huIn).trans hV0
  obtain ⟨hWide,C,_,hWideJets⟩ := bnc01_common_compact_charts hn1 hvStar hAV0
  obtain ⟨K,hK,hChart⟩ := bncdCH_compact_full_outgoing_chart hn hΛ huIn hV0
    hB0Sol hB0Extpos huIn1 ha hTime
  let M := max K C
  have hM : 1 ≤ M := hK.trans (le_max_left _ _)
  obtain ⟨B,hB,L,hL,hCompose⟩ := bncdCH_composed_closed_side M hM
  refine ⟨B,hB,L,hL,?_⟩
  intro ε hε a I H' Hi S F G T x xi
  have hu := hTime ε hε
  have hAV : A ≤ a := (b0Vchart_le_iff hn1 huIn hu.2).mpr hu.1
  have haV : a < V0 := (b0Vchart_neg hu.2).trans hV0
  have hSubI : I ⊆ U := Icc_subset_Icc hAV le_rfl
  have hWide' : IsIncrDiffeoOn 4 H H₀ U W := hWide
  have hSmall : IsIncrDiffeoOn 4 H Hi I S :=
    (bnc01_common_compact_charts hn1 hvStar haV).1
  have hSubS : S ⊆ W :=
    Icc_subset_Icc (hWide'.strictMonoOn.monotoneOn
      ⟨le_rfl,(b0Vchart_neg huIn).le.trans hV0.le⟩ ⟨hAV,haV.le⟩ hAV) le_rfl
  have hInvEq : EqOn Hi H₀ S := by
    intro ξ hξ
    apply hWide'.strictMonoOn.injOn (hSubI (hSmall.mapsTo_inv hξ))
      (hWide'.mapsTo_inv (hSubS hξ))
    rw [hSmall.rightInvOn hξ,hWide'.rightInvOn (hSubS hξ)]
  have hHJet (j : ℕ) (hj : j ≤ 4) (V : ℝ) (hV : V ∈ I) :
      |iteratedDerivWithin j H I V| ≤ C := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hSubI hSmall.uniqueDiffOn hWide'.uniqueDiffOn
      (hWide'.contDiffOn.of_le (by exact_mod_cast hj)) hV]
    simpa only [iteratedDerivWithin_eq_iteratedFDerivWithin] using
      (hWideJets j hj).1 V (hSubI hV)
  have hHiJet (j : ℕ) (hj : j ≤ 4) (ξ : ℝ) (hξ : ξ ∈ S) :
      |iteratedDerivWithin j Hi S ξ| ≤ C := by
    rw [iteratedDerivWithin_congr hInvEq hξ]
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hSubS hSmall.uniqueDiffOn' hWide'.uniqueDiffOn'
      (hWide'.contDiffOn_inv.of_le (by exact_mod_cast hj)) hξ]
    simpa only [iteratedDerivWithin_eq_iteratedFDerivWithin] using
      (hWideJets j hj).2 ξ (hSubS hξ)
  have hHiLow (ξ : ℝ) (hξ : ξ ∈ S) : M⁻¹ ≤ derivWithin Hi S ξ := by
    have hp := hSmall.derivWithin_pos (by norm_num : 1 ≤ 4) (hSmall.mapsTo_inv hξ)
    have hle : derivWithin H I (Hi ξ) ≤ M := by
      have hj := hHJet 1 (by omega) (Hi ξ) (hSmall.mapsTo_inv hξ)
      rw [iteratedDerivWithin_one,abs_of_pos hp] at hj
      exact hj.trans (le_max_right _ _)
    rw [hSmall.derivWithin_inv_eq (by norm_num) hξ]
    exact (inv_le_inv₀ (zero_lt_one.trans_le hM) hp).mpr hle
  obtain ⟨hF,hEq,hFlo,_,_,hFJets⟩ := hChart ε hε
  have hFLo' (V : ℝ) (hV : V ∈ I) : M⁻¹ ≤ derivWithin F I V :=
    ((inv_le_inv₀ (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hK)).mpr
      (le_max_left _ _)).trans (hFlo V hV)
  obtain ⟨hDiff,hJet,hLo,hLog,hLogJet⟩ := hCompose S I T Hi H F G
    hSmall.symm hF
    (fun j hj hj4 =>
      ⟨fun ξ hξ => (hHiJet j hj4 ξ hξ).trans (le_max_right _ _),
       fun V hV => (hHJet j hj4 V hV).trans (le_max_right _ _),
       fun V hV => ((hFJets j hj hj4).1 V hV).trans (le_max_left _ _),
       fun w hw => ((hFJets j hj hj4).2 w hw).trans (le_max_left _ _)⟩)
    hHiLow hFLo'
  have hAt (V : ℝ) (hV : V ∈ I) : x (H' V) = F V := congrArg F (hSmall.leftInvOn hV)
  refine ⟨hDiff,hAt,?_,hLo,hJet,hLog,hLogJet⟩
  intro V hV
  exact (hAt V ⟨(b0Vchart_neg hu.2).le.trans hV.1,hV.2⟩).trans (hEq hV)

/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2, L.151–164).
Restrict the actual compact outgoing chart to a closed negative
physical interval ending at zero. The estimates are uniform in the
left endpoint, so the second-strip seam selects the interval without
changing the constants in its weighted transfer. -/
theorem bncdH5_negative_outgoing_chart {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hB0Sol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    (huIn1 : -1 < uIn) {εa εb vStar : ℝ} (ha : 0 < εa) (hvStar : vStar < 0)
    (hTime : ∀ ε ∈ Icc εa εb, uEps ε ∈ Ico uIn 0) :
    ∃ K ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∀ ε ∈ Icc εa εb, ∀ Vε : ℝ,
      let a := b0VGamma n (uEps ε)
      Vε ∈ Ico a 0 →
      let I := Icc a V0
      let H := bnc01CommonCoordinate n vStar
      let g := fun V =>
        (2*|uEps ε|^(b0c n^2)/
          (Ω (uEps ε,V)/partialV (b0P n uIn V0) r (uEps ε,V)))^(ε*(2-ε))
      let F := fun V => ∫ t in (0:ℝ)..V, g t
      let w₀ := F Vε
      let J := Icc (H Vε) (H 0)
      let W := Icc w₀ 0
      let x := F ∘ invFunOn H I
      let xi := H ∘ invFunOn F I
      w₀ < 0 ∧ |w₀| ≤ B ∧ H Vε < H 0 ∧
      IsIncrDiffeoOn 4 x xi J W ∧
      ∀ ξ ∈ J, K⁻¹ ≤ derivWithin x J ξ ∧ derivWithin x J ξ ≤ K ∧
        |iteratedDerivWithin 2 x J ξ| ≤ K := by
  obtain ⟨K,hK,_,_,chart⟩ := bncdCH_compact_common_to_late_chart hn hΛ huIn hV0
    hB0Sol hB0Extpos huIn1 ha hvStar hTime
  obtain ⟨M,hM,rows⟩ := bncdCH_compact_outgoing_jacobian hn hΛ huIn hV0
    hB0Sol hB0Extpos huIn1 ha hTime
  let A := b0VGamma n uIn
  let B := max 1 (M*|A|)
  refine ⟨K,hK,B,le_max_left _ _,?_⟩
  intro ε hε Vε a hVε I H g F w₀ J W x xi
  obtain ⟨hd,hAt,hExt,hLower,hJets,_,_⟩ := chart ε hε
  let S := Icc (H a) (H V0)
  let T := Icc (F a) (F V0)
  have hd' : IsIncrDiffeoOn 4 x xi S T := hd
  have ha0 : a < 0 := b0Vchart_neg (hTime ε hε).2
  have hMono := (bnc01_common_smooth (by omega : 1 ≤ n) hvStar).2.1
  have hLeft : H Vε ∈ S :=
    ⟨hMono.monotone hVε.1,hMono.monotone (hVε.2.le.trans hV0.le)⟩
  have hRight : H 0 ∈ S := ⟨hMono.monotone ha0.le,hMono.monotone hV0.le⟩
  have hL : x (H Vε) = w₀ := hAt _ ⟨hVε.1,hVε.2.le.trans hV0.le⟩
  have hR : x (H 0) = 0 := by
    calc
      _ = F 0 := hAt _ ⟨ha0.le,hV0.le⟩
      _ = 0 := by simp [F]
  have hJ : H Vε < H 0 := hMono hVε.2
  have hlt := hd'.strictMonoOn hLeft hRight hJ
  rw [hL,hR] at hlt
  have hJS : J ⊆ S := Icc_subset_Icc hLeft.1 hRight.2
  have hWT : W ⊆ T := by
    have hWL := hd'.mapsTo hLeft
    have hWR := hd'.mapsTo hRight
    rw [hL] at hWL
    rw [hR] at hWR
    exact Icc_subset_Icc hWL.1 hWR.2
  have hmap : MapsTo x J W := by
    intro ξ hξ
    exact ⟨hL ▸ hd'.strictMonoOn.monotoneOn hLeft (hJS hξ) hξ.1,
      hR ▸ hd'.strictMonoOn.monotoneOn (hJS hξ) hRight hξ.2⟩
  have hInv : MapsTo xi W J := by
    intro w hw
    have hlo := hd'.symm.strictMonoOn.monotoneOn (hd'.mapsTo hLeft) (hWT hw)
      (show x (H Vε) ≤ w by rw [hL]; exact hw.1)
    have hhi := hd'.symm.strictMonoOn.monotoneOn (hWT hw) (hd'.mapsTo hRight)
      (show w ≤ x (H 0) by rw [hR]; exact hw.2)
    rw [hd'.leftInvOn hLeft] at hlo
    rw [hd'.leftInvOn hRight] at hhi
    exact ⟨hlo,hhi⟩
  have hStrip : IsIncrDiffeoOn 4 x xi J W :=
    ⟨ordConnected_Icc,ordConnected_Icc,
      ⟨H Vε,⟨le_rfl,hJ.le⟩,H 0,⟨hJ.le,le_rfl⟩,hJ.ne⟩,hmap,hInv,
      fun _ hξ => hd'.leftInvOn (hJS hξ),fun _ hw => hd'.rightInvOn (hWT hw),
      hd'.contDiffOn.mono hJS,hd'.contDiffOn_inv.mono hWT,hd'.strictMonoOn.mono hJS⟩
  have hA : A ≤ Vε :=
    ((b0Vchart_le_iff (by omega : 1 ≤ n) huIn (hTime ε hε).2).mpr
      (hTime ε hε).1).trans hVε.1
  have hWidth : |w₀| ≤ B := by
    have hRow := (rows ε hε).2 0 (by omega)
    have hBound (v : ℝ) (hv : v ∈ Set.uIoc 0 Vε) : ‖g v‖ ≤ M := by
      have hv' := uIoc_subset_uIcc hv
      rw [uIcc_comm,uIcc_of_le hVε.2.le] at hv'
      simpa only [iteratedDerivWithin_zero,Real.norm_eq_abs] using
        (hRow v ⟨hVε.1.trans hv'.1,hv'.2.trans hV0.le⟩).1
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hBound
    rw [Real.norm_eq_abs,sub_zero] at hInt
    have hVabs : |Vε| ≤ |A| := by
      have hAneg : A < 0 := b0Vchart_neg huIn
      rw [abs_of_neg hVε.2,abs_of_neg hAneg]
      linarith
    exact (hInt.trans (mul_le_mul_of_nonneg_left hVabs (zero_le_one.trans hM))).trans
      (le_max_right _ _)
  refine ⟨hlt,hWidth,hJ,hStrip,?_⟩
  intro ξ hξ
  have heq1 : derivWithin x J ξ = derivWithin x S ξ := by
    exact ((hd'.contDiffOn.differentiableOn (by norm_num) ξ (hJS hξ)).hasDerivWithinAt.mono
      hJS).derivWithin (hStrip.uniqueDiffOn ξ hξ)
  have hUpper := (hJets 1 (by omega) (by omega)).1 ξ (hJS hξ)
  rw [iteratedDerivWithin_one] at hUpper
  have heq2 : iteratedDerivWithin 2 x J ξ = iteratedDerivWithin 2 x S ξ := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hJS hStrip.uniqueDiffOn hd'.uniqueDiffOn
      (hd'.contDiffOn.of_le (by norm_num)) hξ]
  rw [heq1,heq2]
  exact ⟨hLower ξ (hJS hξ),(le_abs_self _).trans hUpper,
    (hJets 2 (by omega) (by omega)).1 ξ (hJS hξ)⟩

end CriticalCollapse.BnChainB
