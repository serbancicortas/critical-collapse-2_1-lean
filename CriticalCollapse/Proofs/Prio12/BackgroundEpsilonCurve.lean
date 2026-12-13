module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundCEpsWitness
public import CriticalCollapse.Proofs.MiscBGB.BackgroundClosed
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification

@[expose] public section

namespace CriticalCollapse.Prio12

open Set B0 B0x287 Elem NCData Ri211 Model2 MiscBGA MiscBGB

/-- Graph node BG-CEPS (B1–B5). The actual standing
background obeys the uniform background estimates on the perturbed
matching curve. The enlarged Region I witness is identified internally
using the landed BG-STRIP theorem and centre uniqueness. -/
theorem bgCeps_standing {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ epsBG > 0, epsBG ≤ 1/20 ∧
      epsBG ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) ∧ ∃ U > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ω) (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
    let c := b0c n
    let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
    let D := regionK (c^2) (K/4) uIn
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
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hfrac : 0 < 1/(2*(n:ℝ)) := by positivity
  have hcle : (7/8 : ℝ) ≤ c^2 := by
    have hb : 1/(2*(n:ℝ)) ≤ (1/8:ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hn4])
    linarith only [hc,hb]
  have hclt : c^2 < 1 := by linarith only [hc,hfrac]
  obtain ⟨e,he,he20,UB,hUB,C,hC,HB⟩ := bgCeps_background_of_inputs n hn c Λ hΛ hc
  obtain ⟨UG,hUG,_,hUGBg,_,_,_,_,_,HG⟩ := bgStrip hn hΛ
  obtain ⟨eL,heL,_,UL,hUL,_,HL⟩ := bgCeps_actualCurve_location c Λ hcle hclt hΛ
  let eP := 1/(16*(1+|Real.log (|Λ|)/Real.log 4|))
  let eBG := min e (min eL eP)
  let U := min UB (min UG UL)
  have heP : 0 < eP := one_div_pos.mpr (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)))
  refine ⟨eBG,lt_min he (lt_min heL heP),
    (min_le_left _ _).trans he20,(min_le_right _ _).trans (min_le_right _ _),
    U,lt_min hUB (lt_min hUG hUL),C,hC,?_⟩
  intro uIn hu V0 hV0 Ω r φ hSol hCenter c' K D Ωb rb φb
  have huU : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have huBG : |uIn| ≤ UG := huU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huL : uIn ∈ Ico (-UL) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans hu.1,hu.2⟩
  have huSource : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 := by
    have h := huBG.trans hUGBg
    rw [abs_of_neg hu.2] at h
    exact ⟨by linarith only [h],hu.2⟩
  have hK : 0 < K :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hcoeff : (4:ℝ)^(zC c-1)*|Λ|^(1/c^2) = K/4 := by
    rw [Real.rpow_sub_one (by norm_num : (4:ℝ) ≠ 0)]
    dsimp [K,c']
    ring
  obtain ⟨OI,rI,pI,hI,hCI,HI⟩ := HB uIn huB
  have hSolve : IsDoubleNullSolution 2 Λ (regionK (c^2)
      ((4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn) OI rI pI := by
    rw [hcoeff]
    exact hI 2 le_rfl
  have hCent : HasCenterData (regionK (c^2)
      ((4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn) (phiCenterLog c) OI rI pI := by
    rw [hcoeff]
    exact hCI
  obtain ⟨hO,hR,hP,_⟩ := HG uIn hu.2 huBG OI rI pI hSolve hCent
  change EqOn OI _ (regionK (c^2) ((4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn) at hO
  change EqOn rI _ (regionK (c^2) ((4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn) at hR
  change EqOn pI _ (regionK (c^2) ((4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn) at hP
  rw [hcoeff] at hO hR hP
  have hEq : EqOn OI Ωb D ∧ EqOn rI rb D ∧ EqOn pI φb D := by
    have hStanding := rr64A_standingBackgroundNegative hn hΛ huSource hV0 hSol hCenter
    have hSub : D ⊆ b0D uIn := by
      intro p hp
      have hv := hp.2.2.2.trans_lt (neg_neg_of_pos
        (mul_pos (show 0 < K/4 by positivity)
          (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
      exact ⟨hp.1,hp.2.2.1,hv⟩
    exact ⟨fun p hp => (hO hp).trans (hStanding p (hSub hp)).1.symm,
      fun p hp => (hR hp).trans (hStanding p (hSub hp)).2.1.symm,
      fun p hp => (hP hp).trans (hStanding p (hSub hp)).2.2.symm⟩
  intro eps heps u huu
  have he' : eps ∈ Ioc (0:ℝ) e := ⟨heps.1,heps.2.trans (min_le_left _ _)⟩
  have heL' : eps ∈ Ioc (0:ℝ) eL :=
    ⟨heps.1,heps.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  exact ⟨(HL uIn huL eps heL' u huu).2.2.1,HI Ωb rb φb hEq eps he' u huu⟩

end CriticalCollapse.Prio12
