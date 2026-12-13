module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripGeometricSublevels
public import CriticalCollapse.Proofs.RrChainC.WeightContract

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem EpsChainB NCData

/-- RR-64-B1, source L.1542–1618. The geometric sublevels give the
physical weak estimates and deactivate the normalization floor. The
physical half-size estimates then improve the same normalized sublevels. -/
theorem rr64b1_geometricSublevelTransfer (n : ℕ) (c Λ : ℝ) (hn : 4 ≤ n)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ eps ∈ Ioo (0:ℝ) e, ∀ uIn ∈ Ico (-U) 0,
    let d := cEps c eps
    let a := d^2
    let β := 2-alphaC d
    ∀ p ∈ firstStrip c Λ uIn eps, ∀ Ω ν : ℝ,
    let W := (|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹
    let B := 1+|p.1|^(a+2)*|p.2|^(-a)
    let F₃ := |p.1|^(-β/2)*W⁻¹*|Ω/max ν (1/8)-gammaA d Λ p|
    let F₄ := |p.1|^(-β/2)*B⁻¹*|ν-dvRA d Λ p|
    F₃ ≤ 1 → F₄ ≤ 1 →
    1/4 ≤ ν ∧
    |Ω/ν-gammaA d Λ p| ≤ |p.1|^(β/2)*W ∧
    |ν-dvRA d Λ p| ≤ |p.1|^(β/2)*B ∧
    (|Ω/ν-gammaA d Λ p| ≤ (1/2)*|p.1|^(β/2)*W →
      |ν-dvRA d Λ p| ≤ (1/2)*|p.1|^(β/2)*B → F₃ ≤ 1/2 ∧ F₄ ≤ 1/2) := by
  have hnR : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc' : c^2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp
  obtain ⟨U,hU,E,hE,H⟩ := firstStrip_bootstrapCoefficientSublevels n c Λ hnR hc' hΛ
  refine ⟨U,hU,min E (1/16),lt_min hE (by norm_num),min_le_right _ _,?_⟩
  intro eps he uIn hu d a β p hp Ω ν W B F₃ F₄ h₃ h₄
  have he' : eps ∈ Ioo (0:ℝ) E := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hν,hMax,hWeak₃,hWeak₄⟩ := H eps he' uIn hu p hp Ω ν h₃ h₄
  have hpU := hp.1.2.1.trans_lt (uEps_neg he.1)
  have hX := abs_pos.mpr hpU.ne
  have hW : 0 < W := by dsimp [W]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨hν,hWeak₃,hWeak₄,fun hs₃ hs₄ => ?_⟩
  dsimp only [F₃,F₄]
  rw [hMax,neg_div]
  exact ⟨(RiiOwnerA.normalized_source_bound_iff hX hW).mpr hs₃,
    (RiiOwnerA.normalized_source_bound_iff hX hB).mpr hs₄⟩

end CriticalCollapse.RrChainC
