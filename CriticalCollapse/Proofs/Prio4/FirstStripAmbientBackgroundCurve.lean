module

public import CriticalCollapse.Proofs.Prio12.BackgroundEpsilonCurve

@[expose] public section

namespace CriticalCollapse.Prio4

open Set B0 B0x287 Elem Ri211 Model2 NCData

/-- Graph node BG-CEPS (B1–B5). All five uniform
matching-curve bounds transfer from the enlarged Region I witness to
the paper-coordinate background on its whole negative carrier. The
logarithmic derivative is compared after the radius partial itself
has been identified on the smaller carrier. -/
theorem bgCeps_onAmbientBackground {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ epsBG > 0, epsBG ≤ 1/20 ∧
      epsBG ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) ∧ ∃ U > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ω) (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
    let c := b0c n
    let D := b0D uIn
    let Ωb := paperLapse n Ω
    let rb := fun p => r (toUV n p)
    let φb := fun p => φ (toUV n p)
    ∀ eps ∈ Ioc (0:ℝ) epsBG, ∀ u ∈ Icc uIn (uEps eps),
      let p := (u,vCurveEps c Λ eps u)
      let γ := renormLapse D Ωb rb p
      let α := c^2*(c^2+1)
      p ∈ D ∧
      |partialV D (fun q => Real.log (renormLapse D Ωb rb q)) p-(c^2/|p.2|)| ≤
        C*|u|^(2-α)/|p.2| ∧
      C⁻¹*|u|^(-c^2*((cEps c eps)^2+1)) ≤ γ ∧
      γ ≤ C*|u|^(-c^2*((cEps c eps)^2+1)) ∧
      |Real.log γ-(Real.log 2-2*c^2*Real.log (4*Real.sqrt (|p.2|/|u|)))| ≤ C*|u|^(2-α) ∧
      |partialV D rb p-1/2| ≤ C*|u|^(2-α) ∧ partialV D rb p ∈ Icc (1/4) (3/4) ∧
      |rb p-|u|/2| ≤ C*(|u|^3+|u|^(c^2+2)) ∧
      |partialU D rb p+1/2| ≤ C*|u|^2 ∧
      |partialV D φb p-c/(Real.sqrt (|u| * |p.2|)+|p.2|)| ≤ C*|u|^(1-α) ∧
      ∃ e : ℝ, partialV D φb p=(c/(Real.sqrt (|u| * |p.2|)+|p.2|))*(1+e) ∧
        |e| ≤ C*|u|^(2-α) := by
  let c := b0c n
  have hc : c^2 = 1-1/(2*(n:ℝ)) := by
    rw [show c^2 = _ from b0c_sq_eq n hn]
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  obtain ⟨e,he,he20,heP,U₀,hU₀,C,hC,H⟩ := Prio12.bgCeps_standing hn hΛ
  obtain ⟨_,_,_,U₁,hU₁,_,_,HW⟩ := MiscBGA.bgCeps_background_of_inputs n hn c Λ hΛ hc
  let U := min U₀ U₁
  refine ⟨e,he,he20,heP,U,lt_min hU₀ hU₁,C,hC,?_⟩
  intro uIn hu V0 hV0 Ω r φ hSol hCenter c' D Ωb rb φb eps heps u huCurve p γ α
  have hu₀ : uIn ∈ Ico (-U₀) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have hu₁ : uIn ∈ Ico (-U₁) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
  let Q := regionK (c^2) (K/4) uIn
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  obtain ⟨ΩI,rI,φI,hI,_,_⟩ := HW uIn hu₁
  have hQ : UniqueDiffOn ℝ Q := (hI 2 le_rfl).2.1
  have hQD : Q ⊆ D := fun q hq =>
    ⟨hq.1,hq.2.2.1,hq.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos (by positivity : 0 < K/4) (Real.rpow_pos_of_pos (abs_pos.mpr hq.2.1.ne) _)))⟩
  have hPaper : IsDoubleNullSolution 3 Λ D Ωb rb φb :=
    (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV0 hSol).1
  obtain ⟨hp,hLog,hLo,hHi,hVal,hRv,hRvPos,hRad,hRu,hPhi,hRelative⟩ :=
    H uIn hu₀ V0 hV0 Ω r φ hSol hCenter eps heps u huCurve
  change p ∈ Q at hp
  have hpD := hQD hp
  have hr := hPaper.2.2.2.1.differentiableOn (by norm_num)
  have hVr : EqOn (partialV Q rb) (partialV D rb) Q := fun q hq =>
    Model2.partialV_subset hQD hQ hq (hr q (hQD hq))
  have hUSame : partialU Q rb p = partialU D rb p :=
    Model2.partialU_subset hQD hQ hp (hr p hpD)
  have hPhiSame : partialV Q φb p = partialV D φb p :=
    Model2.partialV_subset hQD hQ hp
      (hPaper.2.2.2.2.1.differentiableOn (by norm_num) p hpD)
  have hGamma : EqOn (renormLapse Q Ωb rb) (renormLapse D Ωb rb) Q := fun q hq => by
    simp only [renormLapse,hVr hq]
  have hVrPos : 0 < partialV D rb p := by
    change partialV Q rb p ∈ Icc (1/4 : ℝ) (3/4) at hRvPos
    rw [← hVr hp]
    exact (by norm_num : (0:ℝ) < 1/4).trans_le hRvPos.1
  have hΩPos := hPaper.2.2.2.2.2.1 p hpD
  have hdVr := (Calc.contDiffOn_partialV hPaper.2.1 (n := 3) hPaper.2.2.2.1).differentiableOn
    (by norm_num) p hpD
  have hdΩ : DifferentiableWithinAt ℝ Ωb D p :=
    hPaper.2.2.1.differentiableOn (by norm_num) p hpD
  have hdGamma : DifferentiableWithinAt ℝ (renormLapse D Ωb rb) D p := by
    have hQuotient : renormLapse D Ωb rb = Ωb * (partialV D rb)⁻¹ := by
      funext q
      exact div_eq_mul_inv _ _
    rw [hQuotient]
    exact hdΩ.mul (hdVr.inv hVrPos.ne')
  have hdLog : DifferentiableWithinAt ℝ (fun q => Real.log (renormLapse D Ωb rb q)) D p :=
    hdGamma.log (div_pos hΩPos hVrPos).ne'
  have hLogSame :
      partialV Q (fun q => Real.log (renormLapse Q Ωb rb q)) p =
        partialV D (fun q => Real.log (renormLapse D Ωb rb q)) p :=
    (Calc.partialV_congr (fun q hq => congrArg Real.log (hGamma hq)) hp).trans
      (Model2.partialV_subset hQD hQ hp hdLog)
  refine ⟨hpD,?_,?_,?_,?_,?_,?_,hRad,?_,?_,?_⟩
  · rw [← hLogSame]; exact hLog
  · change _ ≤ renormLapse D Ωb rb p
    rw [← hGamma hp]; exact hLo
  · change renormLapse D Ωb rb p ≤ _
    rw [← hGamma hp]; exact hHi
  · change |Real.log (renormLapse D Ωb rb p) - _| ≤ _
    rw [← hGamma hp]; exact hVal
  · rw [← hVr hp]; exact hRv
  · rw [← hVr hp]; exact hRvPos
  · rw [← hUSame]; exact hRu
  · rw [← hPhiSame]; exact hPhi
  · simpa only [← hPhiSame] using hRelative

end CriticalCollapse.Prio4
