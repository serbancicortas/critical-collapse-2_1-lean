module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.EnergyCoordinates

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 Elem NCData RiiEps EpsChainB

set_option autoImplicit false

/-- Proposition 6.4, lines 2574–2577. Read the fixed energy operators using
pointwise identities on the closed strip. The entire flux and the inner
integration intervals in the bulk term belong to that strip. -/
theorem firstStrip_frozenEnergyReadings {n : ℕ} (hn : 4 ≤ n) {Λ a ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (he₁ : ε < 1)
    {Φ φ F G : ℝ × ℝ → ℝ} {z : ℝ × ℝ} :
    let c := b0c n
    let d := cEps c ε
    let T := firstStripV n c Λ a ε
    let t := fun u => coordV n (vCurve d Λ u)
    let b := uCurve d Λ (b0vOfV n z.2)
    z ∈ T →
    EqOn (differenceV T n ε Φ (fun q => (1-ε)*φ q)) F T →
    EqOn (differenceU T Φ (fun q => (1-ε)*φ q)) G T →
    differenceEnergyV n c Λ a ε Φ φ z =
      (∫ y in t z.1..z.2, F (z.1,y)^2) +
        (∫ x in z.1..b, ∫ y in t x..z.2, |x|⁻¹*F (x,y)^2) ∧
    differenceEnergyU n c Λ a ε Φ φ z = ∫ x in z.1..b, |x|^(c^2)*G (x,z.2)^2 := by
  intro c d T t b hz hF hG
  have hT : firstStripSourceDomain n Λ a ε = T := firstStrip_sourceDomain_eq hn hΛ
  obtain ⟨hRight, hB, _, hSub, hV, hU, hBound, _⟩ := firstStrip_energyIntegrals_eq hn hΛ he he₁
    (P := fun _ => (0 : ℝ)) continuousOn_const (hT ▸ hz)
  simp only [Eps290.vCurveEps_eq_vCurve] at hRight hB hSub hV hU hBound
  change _ = b at hB
  rw [hB] at hRight hSub hU hBound
  rw [hRight, hT] at hSub
  have hMem {x y : ℝ} (hx : x ∈ Icc z.1 b) (hy : y ≤ z.2) (htx : t x ≤ y) : (x,y) ∈ T := by
    have hTop : (x,z.2) ∈ T := hSub ⟨⟨hx, ⟨hV,le_rfl⟩⟩, hBound x hx⟩
    rw [← hT] at hTop ⊢
    exact ⟨hTop.1,hTop.2.1,htx,hy.trans hTop.2.2.2⟩
  simp only [differenceEnergyV,differenceEnergyU,Eps290.vCurveEps_eq_vCurve]
  refine ⟨congrArg₂ (·+·) ?_ ?_, ?_⟩
  · apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hV] at hy
    change |differenceV T n ε Φ (fun q => (1-ε)*φ q) (z.1,y)|^2 = _
    rw [hF (hMem ⟨le_rfl,hU⟩ hy.2 hy.1), sq_abs]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hU] at hx
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (hBound x hx)] at hy
    change |x|⁻¹ * |differenceV T n ε Φ (fun q => (1-ε)*φ q) (x,y)|^2 = _
    rw [hF (hMem hx hy.2 hy.1), sq_abs]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hU] at hx
    change |x|^(c^2) * |differenceU T Φ (fun q => (1-ε)*φ q) (x,z.2)|^2 = _
    rw [hG (hMem hx le_rfl (hBound x hx)), sq_abs]

end CriticalCollapse.Cond
