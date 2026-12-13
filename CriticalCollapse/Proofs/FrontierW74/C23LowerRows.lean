module

public import CriticalCollapse.Proofs.FrontierW74.C23Fibre
public import CriticalCollapse.Proofs.FrontierW74.C23MixedFibre

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set RrChainC

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§4–5.1 and C3-Omega-u).
On every corrected fibre with the first-order estimates and its two
second-order matching values, the lower C23 estimates hold with one
coefficient independent of the domain and of the choice of fibre. -/
theorem rr64b2Sides_lowerFibreRows
    {Λ K B : ℝ} (hK : 0 ≤ K) (hB : 1 ≤ B) :
    ∃ C > 0, ∀ {a m : ℝ}, 1/2 ≤ a → 2 ≤ m → ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
    (∀ q ∈ D, 0 < r q) →
    ∀ {u s V : ℝ}, u ≤ s → s < 0 → |u| ≤ 1 → V < 0 → |V| ≤ 1 →
    |V|^m ≤ K*|s| → (∀ t ∈ Icc u s, (t,V) ∈ D) →
    let L := fun q => Real.log (Ω q)
    let dU := partialU D
    let dV := partialV D
    let W := |V|
    let T := |s|
    |dV (fun q => Real.sqrt (r q)*dV φ q) (s,V)| ≤ B*W^(m-2) →
    |dV (dV L) (s,V)| ≤ B*W^(m-2)*T^(-(1/2):ℝ) →
    (∀ t ∈ Icc u s,
      let p := (t,V)
      let U := |t|
      U/4 ≤ r p ∧ |r p| ≤ B*U ∧ |Ω p| ≤ B*U^a ∧
      |dU r p| ≤ B ∧ |dU L p| ≤ B*U⁻¹ ∧
      |dV r p| ≤ B*(U^(a+2)+W^(2*m-1)) ∧
      |dU φ p| ≤ B*U⁻¹ ∧
      |dV φ p| ≤ B*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) ∧
      |dU (dV φ) p| ≤ B*(W^(m-1)*U^(-(3/2):ℝ)+U^a) ∧
      |dV L p| ≤ B*(U^(a+1)+W^(m-1)*T^(-(1/2):ℝ))) →
    let p := (u,V)
    let U := |u|
    |dV (dV r) p| ≤ C*(U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) ∧
    |Real.sqrt (r p)*dV (dV φ) p| ≤ C*(W^(m-2)+U^(2*a+5/2)) ∧
    |dU (dV (dV φ)) p| ≤ C*(U^(-(3/2):ℝ)*W^(m-2)+U^(2*a+1)) ∧
    |dU (dV L) p| ≤ C*(U^a+W^(m-1)*U^(-(3/2):ℝ)) ∧
    |dU (dU (dV r)) p| ≤ C*U^a ∧
    |dU (dV (dV r)) p| ≤ C*(U^(2*a+2)+U^(a+1)*W^(m-1)*T^(-(1/2):ℝ)) ∧
    |dU (dV (dV L)) p| ≤ C*(U^(2*a+1)+U^(-(3/2):ℝ)*W^(m-2)) ∧
    |dV (dV L) p| ≤ C*(U^(2*a+2)+W^(m-2)*T^(-(1/2):ℝ)) ∧
    |dV (dV (dV r)) p| ≤ C*(U^(3*a+4)+U^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(2*m-3)) := by
  have hB₀ := zero_le_one.trans hB
  obtain ⟨R₂,hR₂,S₂,hS₂,H₂⟩ := rr64b2Sides_secondOutgoingFibreRows (Λ := Λ) hK hB
  let G := B+2*S₂+|Λ|/2*B^2
  have hG₂ : 2*S₂ ≤ G := by dsimp only [G]; linarith [show 0 ≤ |Λ|/2*B^2 by positivity]
  have hBG : B ≤ G := by dsimp only [G]; linarith [show 0 ≤ |Λ|/2*B^2 by positivity]
  have hG : 0 ≤ G := hB₀.trans hBG
  obtain ⟨L₂,hL₂,HL⟩ := rr64b2Sides_lapseAndMixedRadiusOnFibre (Λ := Λ) hG hK
  let P := G+L₂+R₂
  have hGP : G ≤ P := by dsimp only [P]; linarith
  have hP : 1 ≤ P := hB.trans (hBG.trans hGP)
  let S₃ := 2*(3*G*B*(1+1+K^2+K*1)+G*B*(1+1)+(G+1)*(2*S₂)+R₂*B*(1+(1+K)+K))
  let R₃ := P^3*(8+4*K)
  let C := 1+R₂+S₂+S₃+L₂+R₃
  have hS₃ : 0 ≤ S₃ := by dsimp only [S₃]; positivity
  have hR₃ : 0 ≤ R₃ := by dsimp only [R₃]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro a m ha hm D Ω r φ hsol hcl hpos u s V hus hs hu hV hV₁ hcurve hseg L dU dV W T
    htraceφ htraceΩ hrows p U
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hW : 0 < W := abs_pos.mpr hV.ne
  have hT : 0 < T := abs_pos.mpr hs.ne
  have hn := hus.trans_lt hs
  have hU : 0 < U := abs_pos.mpr hn.ne
  have hTU : T ≤ U := by
    dsimp only [T,U]
    rw [abs_of_neg hs,abs_of_neg hn]
    exact neg_le_neg hus
  have hScale : ∀ {X : ℝ}, 0 ≤ X → B*X ≤ G*X :=
    fun hX => mul_le_mul_of_nonneg_right hBG hX
  have hjet := H₂ (m := m) ha hsol hcl hpos hus hs hu hV hV₁ hcurve hseg htraceφ (by
    intro t ht
    obtain ⟨hr₀,hr,_,_,_,hrv,hφu,hφv,hφuv,hLv⟩ := hrows t ht
    exact ⟨hr₀,hr,hrv,hφu,hφv,hφuv,hLv⟩)
  have hx : u ∈ Icc u s := ⟨le_rfl,hus⟩
  have hp : p ∈ D := hseg _ hx
  obtain ⟨hr₀,hr,hΩ,hru,hLu,hrv,hφu,hφv,hφuv,hLv⟩ := hrows _ hx
  obtain ⟨hr₂,hφ₂,hφ₂'⟩ := hjet _ hx
  obtain ⟨b₂,brᵤ,brᵥ,b₃,bL⟩ := HL (a := a) (m := m) ha₀ hsol hcl hus hs hu hV hV₁ hcurve hseg
    (htraceΩ.trans (by
      rw [mul_assoc,mul_assoc]
      exact hScale (by positivity)))
    (by
      intro t ht
      obtain ⟨_,_,oh,_,_,_,pu,pv,puv,lv⟩ := hrows t ht
      refine ⟨oh.trans (hScale (by positivity)),lv.trans (hScale (by positivity)),
        pu.trans (hScale (by positivity)),pv.trans (hScale (by positivity)),
        puv.trans (hScale (by positivity)),?_⟩
      rw [add_comm]
      exact (hjet t ht).2.2.trans (mul_le_mul_of_nonneg_right hG₂ (by positivity)))
    (hr.trans (hScale hU.le)) (hru.trans hBG) (hLu.trans (hScale (by positivity)))
    (hrv.trans (hScale (by positivity)))
  have hrvMixed : |dU (dV r) p| ≤ G*U^(a+1) := by
    have hWave := (hsol.2.2.2.2.2.2 p hp).2.1
    have heq : dU (dV r) p = Λ/2*Ω p*r p := by
      change partialU D (partialV D r) p = _
      linarith only [hWave]
    rw [heq,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ |Λ|/2*(B*U^a)*(B*U) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΩ (by positivity)) hr (abs_nonneg _) (by positivity)
      _ = (|Λ|/2*B^2)*U^(a+1) := by rw [Real.rpow_add_one hU.ne']; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [G]
        linarith
  have hweight : W^m*T^(-1:ℝ) ≤ K := by
    rw [Real.rpow_neg_one,← div_eq_mul_inv]
    exact (div_le_iff₀ hT).2 hcurve
  have hS := rr64b2Sides_mixedScalarOnFibre hus hs hV.ne hu ha₀ hK zero_le_one hV₁
    hG hB₀ hB₀ hR₂.le hS₂.le hweight hsol hcl hp hr₀ (hru.trans (by linarith))
    (hrv.trans (hScale (by positivity))) hrvMixed (by rw [← mul_assoc]; exact hr₂)
    (by rw [Real.rpow_neg_one]; exact hφu) hφv hφuv hφ₂
  have hScaleP : ∀ {X : ℝ}, 0 ≤ X → B*X ≤ P*X :=
    fun hX => mul_le_mul_of_nonneg_right (hBG.trans hGP) hX
  have hR := rr64b2Sides_thirdRadiusOutgoingEstimate hsol hp
    hU hu hW hV₁ hT hTU ha₀ hm hP hK hcurve
    (hr.trans (hScaleP hU.le)) (hrv.trans (hScaleP (by positivity)))
    (hr₂.trans (mul_le_mul_of_nonneg_right (by dsimp only [P]; linarith) (by positivity)))
    (by rw [add_comm]; exact hφv.trans (hScaleP (by positivity)))
    (hφ₂'.trans (mul_le_mul_of_nonneg_right (hG₂.trans hGP) (by positivity)))
    (hLv.trans (hScaleP (by positivity)))
    (bL.trans (mul_le_mul_of_nonneg_right (by dsimp only [P]; linarith) (by positivity)))
  rw [mul_comm (W^(m-2)) (U^(-(3/2):ℝ))] at hS b₃
  refine ⟨hr₂.trans ?_,hφ₂.trans ?_,hS.trans ?_,b₂.trans ?_,brᵤ.trans ?_,brᵥ.trans ?_,
    b₃.trans ?_,bL.trans ?_,hR.trans ?_⟩
  all_goals
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    first
    | change R₂ ≤ C
    | change S₂ ≤ C
    | change S₃ ≤ C
    | change L₂ ≤ C
    | change R₃ ≤ C
    dsimp only [C]
    linarith only [hR₂.le,hS₂.le,hS₃,hL₂.le,hR₃]

end CriticalCollapse.FrontierW74
