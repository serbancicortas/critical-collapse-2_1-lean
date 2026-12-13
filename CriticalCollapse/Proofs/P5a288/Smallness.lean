module

public import CriticalCollapse.Proofs.P5a288.Absorption

@[expose] public section
namespace CriticalCollapse.P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region#smallness-choice
(source L1986,L2126; P51-P52-IMPROVE L38–40,L149–151): all four SM52
requirements hold for independent positive U and V_* thresholds. The
thresholds also respect any previously fixed positive U_PA/energy cap
and outgoing-width cap. No epsilon occurs in their choice. -/
theorem mainPropositionAuxiliaryExteriorRegion_smallnessChoice
    (w δ₁ δ₂ K₄ K₃ C₃ M₁ Ucap Vcap : ℝ)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂w : δ₂ < w)
    (hK₄ : 0 ≤ K₄) (hK₃ : 0 ≤ K₃) (hUcap : 0 < Ucap) (hVcap : 0 < Vcap) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ U ≤ Ucap ∧
      0 < Vstar ∧ Vstar ≤ 1 ∧ Vstar ≤ Vcap ∧
      ∀ x V₀ : ℝ, 0 < x → x ≤ U → 0 ≤ V₀ → V₀ ≤ Vstar →
        K₄*V₀*x^(2*δ₁) ≤ 1/2 ∧ K₃*V₀*x^δ₁ ≤ 1/2 ∧
        C₃*x^(w-δ₂) ≤ 1/2 ∧ M₁*x^(δ₂-δ₁) ≤ 1/2 := by
  obtain ⟨U₄,hU₄,_,hs₄⟩ := P52gData.datar_smallness
    (by linarith : 0 < 2*δ₁) (by norm_num : (0:ℝ) < 1/2) K₄
  obtain ⟨U₃,hU₃,_,hs₃⟩ := P52gData.datar_smallness
    hδ₁ (by norm_num : (0:ℝ) < 1/2) K₃
  obtain ⟨U₂,hU₂,_,hs₂⟩ := P52gData.datar_smallness
    (sub_pos.mpr hδ₂w) (by norm_num : (0:ℝ) < 1/2) C₃
  obtain ⟨U₁,hU₁,_,hs₁⟩ := P52gData.datar_smallness
    (sub_pos.mpr hδ₁₂) (by norm_num : (0:ℝ) < 1/2) M₁
  let U := min (1/2) (min Ucap (min U₄ (min U₃ (min U₂ U₁))))
  let Vstar := min 1 Vcap
  have hU : 0 < U := lt_min (by norm_num) (lt_min hUcap
    (lt_min hU₄ (lt_min hU₃ (lt_min hU₂ hU₁))))
  refine ⟨U,Vstar,hU,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    lt_min zero_lt_one hVcap,min_le_left _ _,min_le_right _ _,?_⟩
  intro x V₀ hx hxU _hV₀ hVV
  have hxcap := hxU.trans (min_le_right _ _)
  have hx₄ := hxcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx₃ := hxcap.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hx₂ := hxcap.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hx₁ := hxcap.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hV1 : V₀ ≤ 1 := hVV.trans (min_le_left _ _)
  refine ⟨?_,?_,hs₂ x hx hx₂,hs₁ x hx hx₁⟩
  · calc
      K₄*V₀*x^(2*δ₁) ≤ K₄*1*x^(2*δ₁) := by gcongr
      _ ≤ 1/2 := by simpa using hs₄ x hx hx₄
  · calc
      K₃*V₀*x^δ₁ ≤ K₃*1*x^δ₁ := by gcongr
      _ ≤ 1/2 := by simpa using hs₃ x hx hx₃

end CriticalCollapse.P5a288
