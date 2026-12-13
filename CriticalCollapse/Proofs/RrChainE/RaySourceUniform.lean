module

public import CriticalCollapse.Proofs.RrChainE.RaySourceAssembly
public import CriticalCollapse.Proofs.RrChainE.RayCutoffs

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set

/-- Graph node RM61-omega (EXTE-CLOSE §6.1): choose source cone and
epsilon thresholds and prove the actual-field logarithmic and eta-power
lapse bounds from only the source asymptotic/error rows and exact corner
data. Incoming-radius positivity is derived from the chosen thresholds.
Cw precedes eta and all solution fields. This is a complete analytic
source-row implication; the full named graph suppliers remain open. -/
theorem rm61omega_uniformSourceRows {A B c aExp alpha : ℝ}
    (hA : 4 ≤ A) (hB : 0 ≤ B) (hc : |c| ≤ 1)
    (halpha : 0 ≤ alpha) (halpha2 : alpha < 2) (hmargin : 2-alpha ≤ aExp+1) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ eps0 > 0, eps0 ≤ 1 ∧
    ∃ Cw > 0, ∀ eta : ℝ, 0 < eta → eta ≤ 1 → eta ≤ (2-alpha)/2 →
    ∃ Ce > 0, ∀ (Λ left right eps : ℝ) (D DE : Set (ℝ × ℝ))
      (Ω r φ ΩE rE φE : ℝ × ℝ → ℝ),
      -U0 ≤ left → left ≤ right → right < 0 → 0 ≤ eps → eps ≤ eps0 →
      IsDoubleNullSolution 3 Λ D Ω r φ →
      IsDoubleNullSolution 3 Λ DE ΩE rE φE →
      (∀ x ∈ Icc left right, (x,0) ∈ D) →
      (∀ x ∈ Icc left right, (x,0) ∈ DE) →
      (∀ x ∈ Icc left right,
        |r (x,0) - |x| / 2| ≤ A*|x|^(aExp+2) ∧
        |-partialU D r (x,0)-1/2| ≤ A*|x|^(aExp+1) ∧
        abs (partialU D φ (x,0)-c/|x|) ≤ A*|x|^(1-alpha)) →
      (∀ x ∈ Icc left right,
        |partialU DE rE (x,0)-partialU D r (x,0)| ≤ B*eps*|x|^(2-eta)) →
      (∀ x ∈ Icc left right,
        |partialU DE φE (x,0)-(1-eps)*partialU D φ (x,0)| ≤
          B*eps*|x|^(1-alpha-eta)) →
      rE (right,0) = r (right,0) →
      ΩE (right,0) = |right|^(-eps*c^2*(2-eps))*Ω (right,0) →
      ∀ u ∈ Icc left right,
        |Real.log (ΩE (u,0))-Real.log (Ω (u,0))| ≤ Cw*eps*(1+Real.log (1/|u|)) ∧
        |Real.log (ΩE (u,0))-Real.log (Ω (u,0))| ≤ Ce*eps*|u|^(-eta) := by
  have hpower : 0 < aExp+1 := lt_of_lt_of_le (by linarith only [halpha2]) hmargin
  obtain ⟨U0,hU0,hU01,eps0,heps0,heps01,HCut⟩ :=
    rm61omega_incomingCutoffs hA hB hpower
  obtain ⟨Cw,hCw,H⟩ := rm61omega_fromSourceRows
    (by linarith only [hA] : 2 ≤ A) hB hc halpha halpha2 hmargin
  refine ⟨U0,hU0,hU01,eps0,heps0,heps01,Cw,hCw,?_⟩
  intro eta heta heta1 hetaGap
  obtain ⟨Ce,hCe,HE⟩ := H eta heta heta1 hetaGap
  refine ⟨Ce,hCe,?_⟩
  intro Λ left right eps D DE Ω r φ ΩE rE φE hleft hab hb he0 hecut hs hsE
    hline hlineE hrows hIncoming hScalar hcornerR hcornerO
  apply HE Λ left right eps D DE Ω r φ ΩE rE φE
    (by linarith only [hleft,hU01]) hab hb he0 (hecut.trans heps01)
    hs hsE hline hlineE _ hIncoming hScalar hcornerR hcornerO
  intro x hx
  have hx0 : x < 0 := hx.2.trans_lt hb
  have hU : 0 < |x| := abs_pos.mpr hx0.ne
  have hUcut : |x| ≤ U0 := by
    rw [abs_of_neg hx0]
    linarith only [hx.1,hleft]
  have hdiff : |-partialU DE rE (x,0)-(-partialU D r (x,0))| ≤
      B*eps*|x|^(2-eta) := by
    simpa only [neg_sub_neg,abs_sub_comm] using hIncoming x hx
  obtain ⟨hd,hdE,_hdup,_hdEup⟩ := HCut |x| eps eta
    (-partialU D r (x,0)) (-partialU DE rE (x,0)) hU hUcut he0 hecut heta1
    (hrows x hx).2.1 hdiff
  exact ⟨(hrows x hx).1,(hrows x hx).2.1,(hrows x hx).2.2,hd,hdE⟩

end CriticalCollapse.RrChainE
