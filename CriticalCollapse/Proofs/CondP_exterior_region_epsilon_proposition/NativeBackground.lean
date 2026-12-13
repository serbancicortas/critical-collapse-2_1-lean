module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FiniteBackground
public import CriticalCollapse.Proofs.CovRootA.JetRestriction
public import CriticalCollapse.Proofs.RiiOwnerC.RegionIIExistenceProof

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem

/-- The native full-cone source supplies the frozen background premises for
the same fields, keeping the coefficient of the exterior rows unchanged. -/
theorem exteriorNative_background
    {n : ℕ} (hn : 4 ≤ n) {Λ uIn V₀ CE : ℝ} (hΛ : Λ < 0)
    (hu : uIn < 0) (hV : 0 < V₀)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hD : regionI (b0c n) Λ uIn ∪ CriticalCollapse.regionII (b0c n) Λ uIn = b0D uIn)
    (hCurveAbove : ∀ u ∈ Ico uIn 0, u < b0vC n Λ u)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hPaper : ∀ k : ℕ, 2 ≤ k →
      IsDoubleNullSolution k Λ (b0D uIn) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n))
    (hCenter : HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n))
    (hCurve : HasCurveCData (b0c n) Λ uIn (b0D uIn) CE
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n))
    (hSmall : ∀ p ∈ regionExt uIn V₀, CE * |p.1|^(2 - b0alpha n) ≤ 1/2)
    (hRows :
    (∀ p ∈ regionExt uIn V₀,
        CE⁻¹ * |Real.log (-p.1)| ≤ |φb p| ∧ |φb p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V₀) φb p| ∧
        |partialU (regionExt uIn V₀) φb p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j] φb) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j - 1]
            (partialU (regionExt uIn V₀) (partialV (regionExt uIn V₀) φb))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |rb p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V₀) rb p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V₀) rb p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          CE * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V₀))^[i] rb) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V₀) rb p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V₀))^[i - 1]
            (partialU (regionExt uIn V₀) (partialV (regionExt uIn V₀) rb))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ωb p ∧ Ωb p ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V₀) Ωb p| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j] (fun p => Real.log (Ωb p))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j - 1]
            (partialU (regionExt uIn V₀)
              (partialV (regionExt uIn V₀) (fun p => Real.log (Ωb p))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))) :
    IsSection3to5Background n (b0c n) Λ uIn V₀ CE
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) Ωb rb φb := by
  let Ω := Ωb
  let r := rb
  let φ := φb
  let R := regionIIV n (b0c n) Λ uIn
  let E := regionExt uIn V₀
  let P := R ∪ E
  let κ := kappaLN n (b0c n) Λ
  have hAxis := exteriorFinite_center hn hΛ hu hV hSol hCenter
  have hPhys := And.intro hSol hAxis
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ hu hV hPhys
  have hκ : 0 < κ := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛ' := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  have hExtPos (p : ℝ × ℝ) (hp : p ∈ E) :
      κ / 4 * |p.1| ^ (b0c n^2+2) ≤ partialV E r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n^2+2) := by
    let y := κ / 2 * |p.1| ^ (b0c n^2+2)
    have hy : 0 < y := mul_pos (half_pos hκ) (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
    have err := (hRows p hp).2.2.2.2.2.2.2.2.1
    change |partialV E r p - y| ≤ CE * (|y| * |p.1|^(2-b0alpha n)) at err
    rw [abs_of_pos hy,mul_left_comm] at err
    have hh := mul_le_mul_of_nonneg_left (hSmall p hp) hy.le
    dsimp only [y] at hh err
    exact ⟨by linarith only [(abs_le.mp err).1,hh],
      mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)⟩
  have hRPos := B0ChainB.b0Rpos_fromSolution_of_inputs hn hΛ hu hPhys hExtPos hV
  have hR : toUV n '' CriticalCollapse.regionII (b0c n) Λ uIn = R := by
    rw [← B0ChainA.hyp51_frozen_region hn Λ uIn]
    exact (B0ChainA.hyp51_frozen_chart hn Λ uIn).1
  have hRsub : R ⊆ b0P n uIn V₀ := by
    rw [← hR]
    rintro _ ⟨p,hp,rfl⟩
    have hpD : p ∈ b0D uIn := hD ▸ Or.inr hp
    exact ⟨hpD.1,hp.2.1,(b0Vchart_le_iff (by omega) hp.2.1 hpD.2.2).2 hpD.2.1,
      (b0Vchart_neg hpD.2.2).le.trans hV.le⟩
  have hEsub : E ⊆ b0P n uIn V₀ := fun _ hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hPsub : P ⊆ b0P n uIn V₀ := union_subset hRsub hEsub
  have hRD : UniqueDiffOn ℝ R := by
    change UniqueDiffOn ℝ (regionIIV n (b0c n) Λ uIn)
    rw [← (B0ChainA.hyp51_frozen_chart hn Λ uIn).1]
    exact (s1Region_domain hn hΛ).unique
  have hED : UniqueDiffOn ℝ E := CovRootA.uniqueDiffOn_regionExt hV
  have hPD : UniqueDiffOn ℝ P := by
    intro p hp
    rcases hp with hp | hp
    · exact (hRD p hp).mono subset_union_left
    · exact (hED p hp).mono subset_union_right
  have hs := Model2.isDoubleNullSolution_mono hSol hPsub hPD
  have hRadius (p : ℝ × ℝ) (hp : p ∈ P) : 0 < r p ∧ 0 < partialV P r p := by
    rw [Model2.partialV_subset hPsub hPD hp
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hPsub hp))]
    rcases hp with hp | hp
    · obtain ⟨q,hq,rfl⟩ := (hR.symm ▸ hp : p ∈ toUV n '' CriticalCollapse.regionII (b0c n) Λ uIn)
      have hqD : q ∈ b0D uIn := hD ▸ Or.inr hq
      have hgap : q.1 < q.2 := (hCurveAbove q.1 ⟨hq.1,hq.2.1⟩).trans_le
        (B0ChainA.hyp51_frozen_curve hn Λ q.1 ▸ hq.2.2.1)
      have hPart := (CovRootA.covPaperChart_solutionAndPartialV hn hu hV hSol).2 q hqD
      have hj := (CovRootA.centreChartJacobian hn hqD.2.2).1
      have hPos := (show (0 : ℝ) < 1/2 by norm_num).trans_le (hMono q hqD).2.1
      rw [hPart] at hPos
      exact ⟨(half_pos (sub_pos.mpr hgap)).trans_le (hMono q hqD).2.2,
        (div_pos_iff.mp hPos).resolve_right (fun h => hj.not_gt h.2) |>.1⟩
    · have hv := (hExtPos p hp).2.trans_le (hExtPos p hp).1
      rw [Model2.partialV_subset hEsub hED hp
        (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hEsub hp))] at hv
      have h := hRPos.2 p hp
      exact ⟨h.2.2.trans_le (h.2.1.trans h.1),hv⟩
  unfold IsSection3to5Background
  dsimp only
  rw [hD]
  refine ⟨hPaper,hCenter,hCurve,hs,?_,fun p hp =>
    (by norm_num : (0 : ℝ) < 1/2).trans_le (hMono p hp).2.1,hRadius,?_⟩
  · intro p hp
    have hJ := (CovRootA.centreChartJacobian hn hp.2.2.2).1
    refine ⟨rfl,rfl,?_⟩
    change Ω (toUV n p) = _ * (Ω (toUV n p) / _)
    exact (mul_div_cancel₀ (Ω (toUV n p)) hJ.ne').symm
  · intro p hp
    obtain ⟨hφl, hφu, hφul, hφuu, hφv, hφm, hr0, hru0, hrv0, hrv, hru, hrm,
      hΩl, hΩu, hΩu', hLv, hLm⟩ := hRows p hp
    let L : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
    have hLog : ContDiffOn ℝ 3 L P :=
      hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
    have ⟨hMixφ, hMixR, hMixL⟩ := CovRootA.mixedJetRegularity hs
      (fun p hp => (hRadius p hp).1.ne')
    have he : E ⊆ P := subset_union_right
    have pure_eq {f : ℝ × ℝ → ℝ} (j : ℕ) (hf : ContDiffOn ℝ j f P) :
        ((partialV E)^[j] f) p = ((partialV P)^[j] f) p :=
      CovRootA.iteratePartialV_subset he hPD hED j hf hp
    have mixed_eq {f : ℝ × ℝ → ℝ} (j : ℕ) (hf : ContDiffOn ℝ 2 f P)
        (hm : ContDiffOn ℝ j (partialU P (partialV P f)) P) :
        ((partialV E)^[j] (partialU E (partialV E f))) p =
          ((partialV P)^[j] (partialU P (partialV P f))) p :=
      CovRootA.mixedIteratePartialV_subset he hPD hED j hf hm hp
    have u_eq {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f P) :
        partialU E f p = partialU P f p :=
      Model2.partialU_subset he hED hp (hf.differentiableOn (by norm_num) _ (he hp))
    have hF := hs.2.2.2.2.1
    have hrad := hs.2.2.2.1
    have hO := hs.2.2.1
    have hα : b0alpha n = alphaC (b0c n) := rfl
    have hExp : (b0c n) ^ 2 + 1 + 1 = (b0c n) ^ 2 + 2 := by ring
    have hru' : partialU E r p = partialU P r p := u_eq (hrad.of_le (by norm_num))
    have hrv' : partialV E r p = partialV P r p := pure_eq 1 (hrad.of_le (by norm_num))
    have hφ1 := hφv 1 (by decide) (by decide)
    have hφ2 := hφv 2 (by decide) (by decide)
    have hφ3 := hφv 3 (by decide) (by decide)
    have hφm1 := hφm 1 (by decide) (by decide)
    have hφm2 := hφm 2 (by decide) (by decide)
    have hφm3 := hφm 3 (by decide) (by decide)
    have hr1 := hrv 1 (by decide)
    have hr2 := hrv 2 (by decide)
    have hr3 := hrv 3 (by decide)
    have hr4 := hrv 4 (by decide)
    have hrVal := hrv 0 (by decide)
    have hrm1 := hrm 1 (by decide) (by decide)
    have hrm2 := hrm 2 (by decide) (by decide)
    have hrm3 := hrm 3 (by decide) (by decide)
    have hrm4 := hrm 4 (by decide) (by decide)
    have hL1 := hLv 1 (by decide) (by decide)
    have hL2 := hLv 2 (by decide) (by decide)
    have hL3 := hLv 3 (by decide) (by decide)
    have hLm1 := hLm 1 (by decide) (by decide)
    have hLm2 := hLm 2 (by decide) (by decide)
    have hLm3 := hLm 3 (by decide) (by decide)
    rw [pure_eq 1 (hF.of_le (by norm_num))] at hφ1
    rw [pure_eq 2 (hF.of_le (by norm_num))] at hφ2
    rw [pure_eq 3 hF] at hφ3
    rw [show 1 - 1 = (0 : ℕ) from rfl, mixed_eq 0 (hF.of_le (by norm_num))
      (hMixφ.of_le (by norm_num))] at hφm1
    rw [show 2 - 1 = (1 : ℕ) from rfl, mixed_eq 1 (hF.of_le (by norm_num))
      (hMixφ.of_le (by norm_num))] at hφm2
    rw [show 3 - 1 = (2 : ℕ) from rfl, mixed_eq 2 (hF.of_le (by norm_num)) hMixφ] at hφm3
    rw [pure_eq 1 (hrad.of_le (by norm_num))] at hr1
    rw [pure_eq 2 (hrad.of_le (by norm_num))] at hr2
    rw [pure_eq 3 (hrad.of_le (by norm_num))] at hr3
    rw [pure_eq 4 hrad] at hr4
    rw [show 1 - 1 = (0 : ℕ) from rfl, mixed_eq 0 (hrad.of_le (by norm_num))
      (hMixR.of_le (by norm_num))] at hrm1
    rw [show 2 - 1 = (1 : ℕ) from rfl, mixed_eq 1 (hrad.of_le (by norm_num))
      (hMixR.of_le (by norm_num))] at hrm2
    rw [show 3 - 1 = (2 : ℕ) from rfl, mixed_eq 2 (hrad.of_le (by norm_num))
      (hMixR.of_le (by norm_num))] at hrm3
    rw [show 4 - 1 = (3 : ℕ) from rfl, mixed_eq 3 (hrad.of_le (by norm_num)) hMixR] at hrm4
    change _ ≤ _ at hL1 hL2 hL3 hLm1 hLm2 hLm3
    rw [pure_eq 1 (hLog.of_le (by norm_num))] at hL1
    rw [pure_eq 2 (hLog.of_le (by norm_num))] at hL2
    rw [pure_eq 3 hLog] at hL3
    rw [show 1 - 1 = (0 : ℕ) from rfl, mixed_eq 0 (hLog.of_le (by norm_num))
      (hMixL.of_le (by norm_num))] at hLm1
    rw [show 2 - 1 = (1 : ℕ) from rfl, mixed_eq 1 (hLog.of_le (by norm_num))
      (hMixL.of_le (by norm_num))] at hLm2
    rw [show 3 - 1 = (2 : ℕ) from rfl, mixed_eq 2 (hLog.of_le (by norm_num)) hMixL] at hLm3
    rw [hru'] at hru0 hru
    rw [hrv', hα] at hrv0
    rw [u_eq (hF.of_le (by norm_num))] at hφul hφuu
    rw [u_eq (hO.of_le (by norm_num))] at hΩu'
    norm_num [Function.iterate_succ_apply', Real.rpow_one, hExp] at hφ1 hφ2 hφ3 hφm1 hφm2 hφm3
    norm_num [Function.iterate_succ_apply', Real.rpow_one, hExp] at hrVal hr1 hr2 hr3 hr4 hrm1 hrm2 hrm3 hrm4
    norm_num [Function.iterate_succ_apply', Real.rpow_one, hExp] at hL1 hL2 hL3 hLm1 hLm2 hLm3
    have hExpMixed : (b0c n) ^ 2 + 1 - 1 = (b0c n) ^ 2 := add_sub_cancel_right _ _
    rw [← hExpMixed] at hφm1 hLm1
    exact ⟨hφl,hφu,hφul,hφuu,hφ1,hφ2,hφ3,hφm1,hφm2,hφm3,
      by simpa only [sub_neg_eq_add, neg_div] using hr0,
      hru0,hrv0,hrVal,hr1,hr2,hr3,hr4,hru,hrm1,hrm2,hrm3,hrm4,
      hΩl,hΩu,hΩu',hL1,hL2,hL3,hLm1,hLm2,hLm3⟩

/-- Lifting the native source's paper fields recovers the original full-cone
fields pointwise, so the frozen construction can be applied to their exact terms. -/
theorem exteriorNative_lift_eq {n : ℕ} (hn : 4 ≤ n)
    (Ω r φ : ℝ × ℝ → ℝ) :
    (fun p : ℝ × ℝ => if p.2 < 0 then
      2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1)*paperLapse n Ω (p.1,-|p.2|^(2*(n:ℝ))) else Ω p) = Ω ∧
    (fun p : ℝ × ℝ => if p.2 < 0 then
      (r ∘ toUV n) (p.1,-|p.2|^(2*(n:ℝ))) else r p) = r ∧
    (fun p : ℝ × ℝ => if p.2 < 0 then
      (φ ∘ toUV n) (p.1,-|p.2|^(2*(n:ℝ))) else φ p) = φ := by
  have recovery (x : ℝ) (hx : x < 0) : b0Vchart n (-|x|^(2*(n:ℝ))) = x :=
    b0Vchart_b0vOfV (by omega) hx
  refine ⟨?_,?_⟩
  · funext ⟨u,V⟩
    by_cases hV : V < 0
    · have hj := (CovRootA.centreChartJacobian hn (b0vOfV_neg (n := n) hV)).1
      change 0 < 2*(n:ℝ)*|b0Vchart n (-|V|^(2*(n:ℝ)))|^(2*(n:ℝ)-1) at hj
      rw [recovery V hV] at hj
      simp only [ite_eq_left hV,paperLapse,toUV,recovery V hV]
      exact mul_div_cancel₀ _ hj.ne'
    · exact ite_eq_right hV
  · constructor <;> funext ⟨u,V⟩ <;> by_cases hV : V < 0 <;>
      simp only [hV,ite_true,ite_false,Function.comp_apply,toUV,recovery V]

end CriticalCollapse.Cond
