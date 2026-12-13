module

public import CriticalCollapse.Proofs.RrChainC.MatchingConePowerAnomaly
public import CriticalCollapse.Proofs.RrChainB.CurvePhysicalChartJets

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set GammaCe RrChainB

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM T2, (R-I)).
On a contained right-hand fibre, the jets after subtracting the actual
chart anomaly are precisely the power transforms of the signed physical
lapse jets. Restriction preserves the cone jets at both endpoints. -/
theorem rrF1T2_matchingConeSignedPowerRemainder
    {a b eps Λ m lo hi u : ℝ} {G : Set (ℝ × ℝ)} {ell : ℝ × ℝ → ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (hm : 0 < m)
    (hlo : a ≤ lo) (hhi : hi ≤ b) (hInterval : lo < hi)
    (hG : UniqueDiffOn ℝ G) (hLapse : ContDiffOn ℝ 3 ell G)
    (hFibre : ∀ v ∈ Icc lo hi, (u,v) ∈ G) :
    let I := Icc a b
    let P := fun v : ℝ => -|v|^(1/(2*m))
    let J := Icc (P lo) (P hi)
    let v := outgoingPowerInverse m
    let dR := fun w => partialV D.domain D.radius (a,w)
    let H := fun w => eps*(2-eps)*Real.log (2*dR w)
    let h₁ := fun w => eps*(2-eps)*
      (partialV D.domain (partialV D.domain D.radius) (a,w)/dR w)
    let h₂ := fun w => eps*(2-eps)*
      (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,w)/dR w -
        (partialV D.domain (partialV D.domain D.radius) (a,w)/dR w)^2)
    let h₃ := derivWithin h₂ I
    let E := fun V => if P a < V then H (v V) else H (v (P a))
    let L := fun V => ell (u,v V)-E V
    ContDiffOn ℝ 3 L J ∧
    ∀ V ∈ J,
      let p := (u,v V)
      let W := -V
      let j₁ := 2*m*W^(2*m-1)
      let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
      let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
      let e₁ := partialV G ell p-h₁ (v V)
      let e₂ := partialV G (partialV G ell) p-h₂ (v V)
      let e₃ := partialV G (partialV G (partialV G ell)) p-h₃ (v V)
      derivWithin L J V = j₁*e₁ ∧
      iteratedDerivWithin 2 L J V = j₂*e₁+j₁^2*e₂ ∧
      iteratedDerivWithin 3 L J V = j₃*e₁+3*j₁*j₂*e₂+j₁^3*e₃ := by
  intro I P J v dR H h₁ h₂ h₃ E L
  let J₀ := Icc (P a) (P b)
  have hP {s t : ℝ} (hst : s ≤ t) (ht : t < 0) : P s ≤ P t := by
    apply neg_le_neg
    rw [abs_of_neg (hst.trans_lt ht),abs_of_neg ht]
    exact Real.rpow_le_rpow (neg_nonneg.mpr ht.le) (neg_le_neg hst) (by positivity)
  have hSub : J ⊆ J₀ :=
    Icc_subset_Icc (hP hlo (hInterval.trans (hhi.trans_lt hb))) (hP hhi hb)
  have hJoint : P a < P b := by
    apply neg_lt_neg
    rw [abs_of_neg (D.hab.trans hb),abs_of_neg hb]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hb.le) (neg_lt_neg D.hab) (by positivity)
  obtain ⟨hE,hAnomaly⟩ := rrF1T2_matchingConePowerAnomaly D hb hm
  obtain ⟨hJ,hF,hPhysical⟩ := rr64A_physicalChartJets hInterval (hhi.trans_lt hb)
    hm hG hLapse hFibre
  let F := fun V => ell (u,v V)
  have hEF : ContDiffOn ℝ 3 E J := hE.mono hSub
  have hUD : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hJ
  refine ⟨hF.sub hEF,?_⟩
  intro V hV p W j₁ j₂ j₃ e₁ e₂ e₃
  have restrictE (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j E J V = iteratedDerivWithin j E J₀ V := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hSub hUD (uniqueDiffOn_Icc hJoint)
      (hE.of_le (by exact_mod_cast hj)) hV]
  have subtractE (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j L J V =
        iteratedDerivWithin j F J V - iteratedDerivWithin j E J₀ V := by
    change iteratedDerivWithin j (F-E) J V = _
    rw [iteratedDerivWithin_sub hV hUD
      ((hF.of_le (by exact_mod_cast hj)) V hV)
      ((hEF.of_le (by exact_mod_cast hj)) V hV),restrictE j hj]
  obtain ⟨hF₁,hF₂,hF₃⟩ := hPhysical V hV
  obtain ⟨hE₁,hE₂,hE₃⟩ := hAnomaly V (hSub hV)
  have h₁Sub := subtractE 1 (by norm_num)
  simp only [iteratedDerivWithin_one] at h₁Sub
  refine ⟨?_,?_,?_⟩
  · rw [h₁Sub,hF₁,hE₁]
    dsimp only [e₁,j₁,W,p,v]
    ring
  · rw [subtractE 2 (by norm_num),hF₂,hE₂]
    dsimp only [e₁,e₂,j₁,j₂,W,p,v]
    ring
  · rw [subtractE 3 (by norm_num),hF₃,hE₃]
    dsimp only [e₁,e₂,e₃,j₁,j₂,j₃,W,p,v]
    ring

end CriticalCollapse.RrChainC
