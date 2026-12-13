module

public import CriticalCollapse.Proofs.RiiOwnerC.OwnerGammaTransport
public import CriticalCollapse.Proofs.RiiOwnerC.ClosedMixedRegularity
public import CriticalCollapse.Proofs.RiiOwnerB.BoundaryBounds

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set Filter Topology OwnerTransport

/-- Frozen Region II owner witness transfer (arXiv v1 L.1743--1821): every
closed representative of the same source solution satisfies the complete
printed estimates and higher mixed regularity. Both radius and outgoing
radius derivative are positive throughout the closed domain. Coefficients
come from the actual centre-data source, with no boundary estimate assumed. -/
theorem owner_closed_source_rows
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
      ∃ UE > 0, ∃ CE > 0, ∀ c : ℝ,
        c ^ 2 = (2 * (n : ℝ) - 1) / (2*n) → ∀ uIn ∈ Ico (-UE) 0,
        ∀ Ω r φ : ℝ × ℝ → ℝ,
        let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        IsDoubleNullSolution 2 Λ D Ω r φ →
        HasCenterData D (phiCenterLog c) Ω r φ →
      ∀ Ω2V rV φV : ℝ × ℝ → ℝ,
      let RV := regionIIV n c Λ uIn
      let P := RV ∪ coneC0Minus uIn
      let N : ℝ := n
      let α := alphaC c
      let dU := partialU P
      let dV := partialV P
      let γV : ℝ × ℝ → ℝ := fun q => Ω2V q / dV rV q
      let lΩV : ℝ × ℝ → ℝ := fun q => Real.log (Ω2V q)
      let uCV : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      IsDoubleNullSolution 3 Λ P Ω2V rV φV →
      (∀ p ∈ regionII c Λ uIn,
        rV (p.1, coordV n p.2) = r p ∧ φV (p.1, coordV n p.2) = φ p ∧
        Ω2V (p.1, coordV n p.2) = 2 * N * |coordV n p.2| ^ (2 * N - 1) * Ω p) →
      (∀ p ∈ P, 0 < rV p) ∧
      (∀ p ∈ P, 0 < dV rV p) ∧
      ContDiffOn ℝ 2 (dU (dV φV)) P ∧
      ContDiffOn ℝ 2 (dU (dV lΩV)) P ∧
      ContDiffOn ℝ 3 (dU (dV rV)) P ∧
      (∀ p ∈ RV,
        -- `C0 estimates II`
        CE⁻¹ * |p.1| ≤ rV p ∧ rV p ≤ CE * |p.1| ∧
        CE⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γV p ∧
        γV p ≤ CE * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ∧
        CE⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ≤ dV rV p ∧
        dV rV p ≤ CE * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ∧
        CE⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2V p ∧ Ω2V p ≤ CE * |p.1| ^ (c ^ 2) ∧
        -- `du phi leading asymptotic`
        |dU φV p - (c / |p.1|)| ≤ CE * |p.1| ^ (1 - α) ∧
        -- `bound for dV phi II`
        |dV φV p| ≤ CE * (|p.2| ^ (N - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |dU (dV φV) p| ≤ CE * (|p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2)) ∧
        -- `bound for du Omega II`
        |dU lΩV p| ≤ CE * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV lΩV p| + |dV lΩV (uCV p.2, p.2)| ≤
          CE * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV rV) p| ≤ CE * (|p.1| ^ (2 * c ^ 2 + 3) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 2)) ∧
        -- L.1732
        |dU (dU rV) p| ≤ CE * |p.1| ∧
        -- `bound for dV2 phi II`
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ CE * (|p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φV)) p| ≤
          CE * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV lΩV) p| ≤ CE * (|p.1| ^ (c ^ 2) + |p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV lΩV) p| ≤
          CE * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV rV)) p| ≤ CE * |p.1| ^ (c ^ 2) ∧
        |dU (dV (dV rV)) p| ≤ CE * (|p.1| ^ (2 * c ^ 2 + 2) +
          |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV rV)) p| ≤ CE * (|p.1| ^ (3 * c ^ 2 + 4) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 3)) ∧
        -- `bound for dV3 phi II`
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤
          CE * (|p.1| ^ (3 * c ^ 2 + 7 / 2) + |p.2| ^ (N - 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV lΩV)) p| ≤ CE * (|p.1| ^ (3 * c ^ 2 + 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV rV))) p| ≤ CE * (|p.1| ^ (4 * c ^ 2 + 5) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3))) := by
  obtain ⟨U,hU,C,hC,H⟩ := regionII_extension_with_mixed_regularity n hn Λ hΛ
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData O R Φ RV P N α dU dV γV lΩV uCV hClosed hEq
  obtain ⟨OE,RE,ΦE,hsE,hrE,_,_,_,heE,hBounds⟩ := H c hc uIn huIn Ω r φ hSol hData
  obtain ⟨eO0,eR0,eΦ0⟩ := closed_chart_field_eq (by omega : 1 ≤ n) hEq
  obtain ⟨eOE,eRE,eΦE⟩ := closed_chart_field_eq (by omega : 1 ≤ n) heE
  have eO : EqOn O OE P := continuous_closed_eq hn hc hΛ hClosed.2.2.1.continuousOn
    hsE.2.2.1.continuousOn (fun p hp => (eO0 hp).trans (eOE hp).symm)
  have eR : EqOn R RE P := continuous_closed_eq hn hc hΛ hClosed.2.2.2.1.continuousOn
    hsE.2.2.2.1.continuousOn (fun p hp => (eR0 hp).trans (eRE hp).symm)
  have eΦ : EqOn Φ ΦE P := continuous_closed_eq hn hc hΛ hClosed.2.2.2.2.1.continuousOn
    hsE.2.2.2.2.1.continuousOn (fun p hp => (eΦ0 hp).trans (eΦE hp).symm)
  have eL : EqOn (fun p => Real.log (O p)) (fun p => Real.log (OE p)) P :=
    fun p hp => congrArg Real.log (eO hp)
  have cu {f g : ℝ × ℝ → ℝ} (e : EqOn f g P) : EqOn (partialU P f) (partialU P g) P :=
    fun p hp => Calc.partialU_congr e hp
  have cv {f g : ℝ × ℝ → ℝ} (e : EqOn f g P) : EqOn (partialV P f) (partialV P g) P :=
    fun p hp => Calc.partialV_congr e hp
  have hrPos : ∀ p ∈ P, 0 < R p := fun p hp => by rw [eR hp]; exact hrE p hp
  have huNeg : ∀ p ∈ P, p.1 < 0 := by
    intro p hp
    rcases hp with hp | hp
    · exact ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).mp hp).2.1
    · exact hp.2.1
  have hpowU : ContinuousOn (fun p : ℝ × ℝ => |p.1|^(c^2+2)) P :=
    continuous_fst.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (abs_ne_zero.mpr (huNeg p hp).ne))
  have hpowV : ContinuousOn (fun p : ℝ × ℝ => |p.2|^(2*(n:ℝ)-1)) P :=
    continuous_snd.abs.continuousOn.rpow_const (fun p hp => Or.inr (by
      have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
      linarith))
  have hVlo : ∀ p ∈ P,
      C⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n:ℝ)-1)) ≤ partialV P RE p :=
    RiiOwnerB.regionII_boundary_le hn hc hΛ
      (continuousOn_const.mul (hpowU.add hpowV))
      (Calc.contDiffOn_partialV hsE.2.1 hsE.2.2.2.1).continuousOn
      (fun p hp => (hBounds p hp).2.2.2.2.1)
  have hvPos : ∀ p ∈ P, 0 < partialV P R p := by
    intro p hp
    have hu : p.1 < 0 := by
      rcases hp with hp | hp
      · exact ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).mp hp).2.1
      · exact hp.2.1
    rw [cv eR hp]
    exact (mul_pos (inv_pos.mpr hC) (add_pos_of_pos_of_nonneg
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _) (by positivity))).trans_le (hVlo p hp)
  obtain ⟨hmΦ,hmO,hmR⟩ := solution_mixed_regularity hClosed hrPos
  refine ⟨hrPos,hvPos,hmΦ,hmO,hmR,?_⟩
  intro p hp
  have hpP : p ∈ P := Or.inl hp
  have hpC : (uCV p.2,p.2) ∈ P := Or.inl ((RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).2 _ ⟨(RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).1,le_rfl⟩)
  dsimp only [dU,dV,γV,lΩV,uCV,N,α]
  dsimp only [P,RV,uCV] at eO eR eΦ eL cu cv hpC
  simpa only [← eO hpP,← eR hpP,← cv eR hpP,← cu eΦ hpP,← cv eΦ hpP,← cu (cv eΦ) hpP,
    ← cu eL hpP,← cv eL hpP,← cv eL hpC,← cv (cv eR) hpP,← cu (cu eR) hpP,
    ← cv (cv eΦ) hpP,← cu (cv (cv eΦ)) hpP,← cu (cv eL) hpP,← cv (cv eL) hpP,
    ← cu (cu (cv eR)) hpP,← cu (cv (cv eR)) hpP,← cv (cv (cv eR)) hpP,
    ← cv (cv (cv eΦ)) hpP,← cv (cv (cv eL)) hpP,← cv (cv (cv (cv eR))) hpP]
    using hBounds p hp

end CriticalCollapse.RiiOwnerC
