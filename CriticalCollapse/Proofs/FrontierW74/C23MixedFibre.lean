module

public import CriticalCollapse.Proofs.RrChainC.FirstStripMixedRadius
public import CriticalCollapse.Proofs.RrChainC.FirstStripMixedScalar
public import CriticalCollapse.Proofs.RrChainC.FirstStripSecondLapse
public import CriticalCollapse.Proofs.RrChainC.FirstStripThirdRadius

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set RrChainC

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§4.3–5.2). The first-order
rows and the second outgoing scalar row control the two mixed lapse
jets, the outgoing second lapse jet, and the mixed third radius jets
on a corrected fibre with its matching lapse value. -/
theorem rr64b2Sides_lapseAndMixedRadiusOnFibre
    {Λ B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ {a m : ℝ}, 0 ≤ a → ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
    ∀ {u s V : ℝ}, u ≤ s → s < 0 → |u| ≤ 1 → V < 0 → |V| ≤ 1 →
    |V|^m ≤ K*|s| → (∀ t ∈ Icc u s, (t,V) ∈ D) →
    let L := fun q => Real.log (Ω q)
    let dU := partialU D
    let dV := partialV D
    let W := |V|
    let T := |s|
    |dV (dV L) (s,V)| ≤ B*W^(m-2)*T^(-(1/2):ℝ) →
    (∀ t ∈ Icc u s,
      let p := (t,V)
      let U := |t|
      |Ω p| ≤ B*U^a ∧
      |dV L p| ≤ B*(U^(a+1)+W^(m-1)*T^(-(1/2):ℝ)) ∧
      |dU φ p| ≤ B*U⁻¹ ∧
      |dV φ p| ≤ B*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) ∧
      |dU (dV φ) p| ≤ B*(W^(m-1)*U^(-(3/2):ℝ)+U^a) ∧
      |dV (dV φ) p| ≤ B*(W^(m-2)*U^(-(1/2):ℝ)+U^(2*a+2))) →
    let p := (u,V)
    let U := |u|
    |r p| ≤ B*U → |dU r p| ≤ B → |dU L p| ≤ B*U⁻¹ →
    |dV r p| ≤ B*(U^(a+2)+W^(2*m-1)) →
    |dU (dV L) p| ≤ C*(U^a+W^(m-1)*U^(-(3/2):ℝ)) ∧
    |dU (dU (dV r)) p| ≤ C*U^a ∧
    |dU (dV (dV r)) p| ≤ C*(U^(2*a+2)+U^(a+1)*W^(m-1)*T^(-(1/2):ℝ)) ∧
    |dU (dV (dV L)) p| ≤ C*(U^(2*a+1)+W^(m-2)*U^(-(3/2):ℝ)) ∧
    |dV (dV L) p| ≤ C*(U^(2*a+2)+W^(m-2)*T^(-(1/2):ℝ)) := by
  let A₂ := |Λ|/2*B+B^2
  let Rᵤ := |Λ|/2*B*(B^2+B)
  let Rᵥ := |Λ|/2*B*(B^2+B*(1+K))
  let A₃ := B^2*(|Λ|/2*(2+K)+(K+4)+1)
  let L₂ := 2*B+2*A₃
  let C := A₂+Rᵤ+Rᵥ+A₃+L₂+1
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hRᵤ : 0 ≤ Rᵤ := by dsimp [Rᵤ]; positivity
  have hRᵥ : 0 ≤ Rᵥ := by dsimp [Rᵥ]; positivity
  have hA₃ : 0 ≤ A₃ := by dsimp [A₃]; positivity
  have hL₂ : 0 ≤ L₂ := by dsimp [L₂]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro a m ha D Ω r φ hsol hcl u s V hus hs hu hV hV₁ hcurve hseg L dU dV W T htrace hrows p U
    hr hru hLu hrv
  have hu₀ := hus.trans_lt hs
  have hU := abs_pos.mpr hu₀.ne
  have hT := abs_pos.mpr hs.ne
  have hW := abs_pos.mpr hV.ne
  have hTU : T ≤ U := by
    dsimp only [T,U]
    rw [abs_of_neg hs,abs_of_neg hu₀]
    exact neg_le_neg hus
  have hx : u ∈ Icc u s := ⟨le_rfl,hus⟩
  have hp := hseg u hx
  obtain ⟨hΩ,hLv,hφu,hφv,hφuv,hφvv⟩ := hrows u hx
  have b₂ := rr64b2Sides_secondMixedLapseEstimate hsol hp hU hW.le hB hΩ hφu hφv
  have brᵤ := rr64b2Sides_thirdRadiusIncomingEstimate hsol hp hU hB hΩ hr hru hLu
  have brᵥ := rr64b2Sides_thirdRadiusMixedEstimate hsol hp (hcl hp) hU hW hT
    hTU (hTU.trans hu) hB hK hcurve hΩ hr hrv hLv
  have b₃ := rr64b2Sides_thirdMixedLapseEstimate hsol hp (hcl hp) hU hu hW hV₁ hT
    hTU ha hB hK hcurve hΩ hLv hφu hφv hφuv hφvv
  have bL := rr64b2Sides_secondLapseFromScalarRows hsol hus hs hu hV hV₁
    (fun t ht => ⟨hseg t ht,hcl (hseg t ht)⟩) ha hB hK hB hcurve htrace hrows
  refine ⟨b₂.trans ?_,brᵤ.trans ?_,brᵥ.trans ?_,b₃.trans ?_,bL.trans ?_⟩
  all_goals
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    first
    | change A₂ ≤ C
    | change Rᵤ ≤ C
    | change Rᵥ ≤ C
    | change A₃ ≤ C
    | change L₂ ≤ C
    dsimp only [C]
    linarith only [hA₂,hRᵤ,hRᵥ,hA₃,hL₂]

end CriticalCollapse.FrontierW74
