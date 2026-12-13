module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition
public import CriticalCollapse.Proofs.RIBridge.UniformFrozen
public import CriticalCollapse.Proofs.RIBridge.Pointwise
public import CriticalCollapse.Proofs.RIBridge.ConeIdentity
public import CriticalCollapse.Proofs.RIBridge.DifferenceRepresentations
public import CriticalCollapse.Proofs.RIBridge.WeightedAssembly
public import CriticalCollapse.Proofs.RIBridge.BondiAssembly

@[expose] public section

namespace CriticalCollapse.RIBridge

open Set Elem B0 B0x287 NCData DoubleNull GammaCe Ri211 RiEps Cond
open scoped Function

/-- Graph node P:region-i-epsilon-proposition (Proposition 6.3, L2501–2556).
The Region I estimates hold on a single identified solution, with the
uniform cutoffs, pointwise difference estimates and Bondi comparisons
of the Region II interface. -/
theorem regionI_skel : Skel.P_region_i_epsilon_proposition := by
  intro n hn Λ hΛ
  obtain ⟨ηF, hηF, frozen⟩ := regionI_uniformFrozen n hn Λ hΛ
  obtain ⟨ηP, hηP, pointwise⟩ := regionI_pointwiseOnIdentified n hn Λ hΛ
  obtain ⟨UW, hUW, eW, heW, _, CW, _, weighted⟩ := regionI_identifiedWeighted n hn Λ hΛ
  obtain ⟨UD, hUD, backgroundDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  refine ⟨min ηF ηP, lt_min hηF hηP, ?_⟩
  intro η hη
  obtain ⟨UF, hUF, CF, hCF, frozenη⟩ :=
    frozen η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  obtain ⟨UP, hUP, eP, heP, CP, hCP, pointwiseη⟩ :=
    pointwise η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  let U := min UF (min UP (min UW UD))
  let C := max (max CF (CF^2)) (max CW CP)
  have hFC : CF ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hFC₂ : CF^2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hWC : CW ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hPC : CP ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨U, lt_min hUF (lt_min hUP (lt_min hUW hUD)), C, hCF.trans_le hFC, ?_⟩
  intro uIn hu
  have within {A : ℝ} (hA : U ≤ A) : uIn ∈ Ico (-A) 0 :=
    ⟨(neg_le_neg hA).trans hu.1, hu.2⟩
  obtain ⟨CI, hCI, frozenIn⟩ := frozenη uIn (within (by simp [U, min_le_iff]))
  refine ⟨CI, hCI, ?_⟩
  intro V0 hV0
  obtain ⟨eF, heF, heCap, frozenV⟩ := frozenIn V0 hV0
  let e := min eF (min eW (min eP (1/16)))
  refine ⟨e, lt_min heF (lt_min heW (lt_min heP (by norm_num))),
    (min_le_left _ _).trans heCap, ?_⟩
  intro Cbg hCbg Ωb rb φb hBg ε hε c t ce ceSq α αe e₁ D DB Ω r φ
  have hεpos : 0 < ε := hε.1
  have withinE {a : ℝ} (ha : e ≤ a) : ε ∈ Ioo 0 (min a (eps1 uIn)) :=
    ⟨hεpos, hε.2.trans_le (min_le_min_right _ ha)⟩
  have he16 : ε < 1/16 := (withinE (by simp [e, min_le_iff])).2.trans_le (min_le_left _ _)
  have hcε : cEps c ε ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hDB : regionI c Λ uIn ∪ regionII c Λ uIn = DB :=
    backgroundDomain c (b0c_sq_eq n hn) uIn (within (by simp [U, min_le_iff]))
  have hED : regionIEpsSet c Λ uIn ε = D := frozenRegionIEps_eq c Λ uIn ε
  have hSub : D ⊆ DB := by
    rw [← hED, ← hDB]
    exact frozenRegionIEps_subset_background hΛ hεpos
  have hBgSol : IsDoubleNullSolution 3 Λ DB Ω r φ := hDB ▸ hBg.1 3 (by norm_num)
  have hBgCenter : HasCenterData DB (phiCenterLog c) Ω r φ := hDB ▸ hBg.2.1
  have hBgR (p : ℝ × ℝ) (hp : p ∈ DB) : 0 ≤ r p := (hBgCenter.1 p hp).1
  have hBgSlope : ∀ p ∈ DB, 0 < partialV DB r p := hDB ▸ hBg.2.2.2.2.2.1
  obtain ⟨S, hSB, hSD, so, sr, sf, hSC, hSE, ht, hslope, hW, hB, hI, hQ, hJ, hRange, hConv⟩ :=
    frozenV Cbg hCbg Ωb rb φb hBg ε (withinE (by simp [e, min_le_iff]))
  rw [hED] at hSE hslope hB hI hQ hJ hRange hConv
  have hSol : IsDoubleNullSolution 3 Λ D S.OmegaEpsSq S.radiusEps S.phiEps := by
    simpa only [hSD] using S.solutionEps
  have hCone := regionI_signedCone hΛ (uEps_neg hεpos) hcε S hSD
  obtain ⟨T, hTB, hTD, _, tr, tf, _, hTE, _, hTSlope, _, hTWeighted⟩ :=
    weighted uIn (within (by simp [U, min_le_iff])) V0 hV0 Cbg hCbg Ωb rb φb hBg
      ε (withinE (by simp [e, min_le_iff]))
  have hRT : EqOn T.radius S.radius T.domain := by
    rw [sr]
    exact tr
  have hTrace (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε t)) :
      S.radiusEps (t,v) = T.radius (t,v) ∧ S.phiEps (t,v) = (1-ε)*T.phi (t,v) := by
    rw [S.radius_data v hv, S.scalar_data v hv, sr, sf, tr (T.cone v hv), tf (T.cone v hv)]
    exact ⟨rfl,rfl⟩
  obtain ⟨hSlopes, hNull⟩ := regionI_weightedOnFrozen hΛ hεpos hcε hWC hCF hFC
    S T (hSB.trans hTB.symm) hSD hTD ht hRT hSE hTE hTrace hW hTSlope (fun p hp => by
      obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈,s₉,
        _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
        _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s₁₀,_⟩ := hTWeighted p hp
      exact ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈,s₉,s₁₀⟩)
  have hPoint := pointwiseη uIn (within (by simp [U, min_le_iff])) V0 hV0 Cbg hCbg
    Ωb rb φb hBg ε (withinE (by simp [e, min_le_iff])) S hSB hSD hSC hSE hCone
  have hChart := regionI_bondiOnFrozen (n := n) (η := η) hΛ hεpos hcε hCF hFC hFC₂
    hSub hSol hBgSol hBgSlope hBgR (fun p hp => (hSlopes p hp).1.1)
    hW hB hI hJ hRange hConv
  let γ := Model2.renormLapse DB Ω r
  let γε := Model2.renormLapse D S.OmegaEpsSq S.radiusEps
  have hγPos (p : ℝ × ℝ) (hp : p ∈ DB) : 0 < γ p :=
    div_pos (hBgSol.2.2.2.2.2.1 p hp) (hBgSlope p hp)
  have hγePos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < partialV D S.radiusEps p := hslope p hp
  have hγReg : ContDiffOn ℝ 2 γ DB :=
    (Gt36.gt36_forward_regularity hBgSol hBgSlope).2.1.of_le (by norm_num)
  have hγeReg : ContDiffOn ℝ 2 γε D :=
    (Gt36.gt36_forward_regularity hSol hγePos).2.1.of_le (by norm_num)
  have representations := regionI_differenceRepresentations (c := c) (Λ := Λ)
    (uIn := uIn) (r := r) (f := φ) (g := γ) hεpos hBgSol.2.1
    (hBgSol.2.2.2.1.of_le (by norm_num)) (hBgSol.2.2.2.2.1.of_le (by norm_num)) hγReg hγPos
    hSub hSol.2.1 (hSol.2.2.2.1.of_le (by norm_num))
    (hSol.2.2.2.2.1.of_le (by norm_num)) hγeReg
  refine ⟨S, hSB, hSD, fun p _ => congrFun so p, fun p _ => congrFun sr p, fun p _ => congrFun sf p,
    hSC, hSE, ?_, hSlopes, hCone, hNull, ?_, ?_, ?_, hChart⟩
  · intro v _
    exact ⟨congrFun so _, congrFun sr _, congrFun sf _⟩
  · intro p hp
    have hR := hBgR p (hSub hp)
    obtain ⟨hEnergy, hLog, hRadius, _⟩ := representations p hp
    rw [hEnergy, hLog, hRadius]
    obtain ⟨h₁,h₂,h₃,_⟩ := hQ p hp
    dsimp only at h₁ h₂ h₃
    refine ⟨?_, ?_, ?_⟩
    · convert h₁.trans (mul_le_mul_of_nonneg_right hFC (by positivity)) using 1 <;> first | rfl | ring
    · convert h₂.trans (mul_le_mul_of_nonneg_right hFC (by positivity)) using 1 <;> first | rfl | ring
    · convert h₃.trans (mul_le_mul_of_nonneg_right hFC (by positivity)) using 1 <;> first | rfl | ring
  · intro p hp
    have hR := hBgR p (hSub hp)
    have h := hPoint p hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩ := h
    refine ⟨h₁.trans ?_,h₂.trans ?_,h₃.trans ?_,h₄.trans ?_,h₅.trans ?_,h₆.trans ?_,
      h₇.trans ?_,h₈.trans ?_,h₉.trans ?_,h₁₀.trans ?_,h₁₁.trans ?_,h₁₂.trans ?_,
      h₁₃.trans ?_,h₁₄.trans ?_,h₁₅.trans ?_⟩
    all_goals gcongr <;> positivity
  · intro p hp i hi
    have heRep := (representations p hp).2.2.2 i hi
    rw [heRep]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h₀,h₁,h₂⟩ := hQ p hp
    dsimp only at h₀ h₁ h₂
    interval_cases i
    · simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
      convert h₀.trans (mul_le_mul_of_nonneg_right hFC (by positivity)) using 1 <;> first | rfl | ring
    · convert h₁.trans (mul_le_mul_of_nonneg_right hFC (by positivity)) using 1
      all_goals first | rfl | (norm_num <;> ring)
    · convert h₂.trans (mul_le_mul_of_nonneg_right hFC (by positivity)) using 1
      all_goals first | rfl | (norm_num <;> ring)

end CriticalCollapse.RIBridge
