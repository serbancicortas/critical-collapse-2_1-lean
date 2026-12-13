module

public import CriticalCollapse.Proofs.RiiOwnerC.TopJets
public import CriticalCollapse.Proofs.RiiOwnerC.Cancellation
public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set Filter Topology
open scoped ContDiff

section SourceInputs

variable (n : ℕ) (hn : 4 ≤ n) (Λ C0 Cφ Cℓ : ℝ) (hΛ : Λ < 0)
  (c : ℝ) (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (uIn : ℝ)
  (Ω2 r φ : ℝ × ℝ → ℝ)
  (hSolSource : IsDoubleNullSolution 2 Λ
    ((fun p : ℝ × ℝ => (p.1, coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn)) Ω2 r φ)
  (hRiiSm :
    let D := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn)
    ContDiffOn ℝ ∞ Ω2 D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D)
  (hRiiC0B :
    0 < C0 ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      let R := regionIIV n c Λ uIn
      (C0⁻¹ * |p.1| ≤ r p ∧ r p ≤ C0 * |p.1|) ∧
      (C0⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
          Ω2 p / partialV R r p ∧
        Ω2 p / partialV R r p ≤
          C0 * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
      (C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV R r p ∧
        partialV R r p ≤ C0 * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      (C0⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C0 * |p.1| ^ (c ^ 2)) ∧
      |partialU R r p + 1 / 2| ≤ C0 * |p.1| ^ 2 ∧
      |partialU R (partialV R r) p| ≤ C0 * |p.1| ^ (c ^ 2 + 1)) ∧
    ∃ r0 ru0 : ℝ × ℝ → ℝ,
      ContinuousOn r0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      ContinuousOn ru0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn r0 r (regionIIV n c Λ uIn) ∧
      EqOn ru0 (partialU (regionIIV n c Λ uIn) r) (regionIIV n c Λ uIn) ∧
      ∀ p ∈ coneC0Minus uIn,
        (C0⁻¹ * |p.1| ≤ r0 p ∧ r0 p ≤ C0 * |p.1|) ∧
        |ru0 p + 1 / 2| ≤ C0 * |p.1| ^ 2)
  (hDv3Phi :
    0 < Cφ ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      let R := regionIIV n c Λ uIn
      let uC := uCurve c Λ (-|p.2| ^ (2 * n))
      |partialV R (partialV R (fun q => Real.sqrt (r q) * partialV R φ q)) (uC, p.2)| ≤
        Cφ * |p.2| ^ (n - 3) ∧
      |Real.sqrt (r p) * partialV R (partialV R (partialV R φ)) p| ≤
        Cφ * (|p.1| ^ (3 * c ^ 2 + 7 / 2) + |p.2| ^ (n - 3) +
          |p.2| ^ (n - 2) * |uC| ^ (-1 / 2 : ℝ) * |p.1| ^ (c ^ 2 + 3 / 2))) ∧
    ∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialV (regionIIV n c Λ uIn)
        (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ)))
        (regionIIV n c Λ uIn))
  (hDv3LapseCancellation :
    0 < Cℓ ∧
    (∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialV (regionIIV n c Λ uIn)
        (partialV (regionIIV n c Λ uIn)
          (partialV (regionIIV n c Λ uIn) (fun p => Real.log (Ω2 p)))))
        (regionIIV n c Λ uIn)) ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      let R := regionIIV n c Λ uIn
      |partialV R (partialV R (partialV R (fun p => Real.log (Ω2 p)))) p| ≤
        Cℓ * (|p.1| ^ (3 * c ^ 2 + 3) +
          |p.2| ^ (n - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ) +
          |p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ))) ∧
    (∀ V ∈ Ico (coordV n (vCurve c Λ uIn)) 0,
      let uC := uCurve c Λ (-|V| ^ (2 * n))
      4 * c ^ 2 * iteratedDerivWithin 3
          (fun W : ℝ => Real.log (1 + |W| ^ n / Real.sqrt |uC|)) (Iio 0) V +
        2 * c * iteratedDerivWithin 3 (GarfEight.chartPhi c n uC) (Iio 0) V = 0) ∧
    (let B : ℝ → ℝ := fun V => 2 * c * iteratedDerivWithin 3
        (GarfEight.chartPhi c n (uCurve c Λ (-|V| ^ (2 * n)))) (Iio 0) V;
      Asymptotics.IsTheta (𝓝[<] 0) B
        (fun V => |V| ^ (n - 3) * |uCurve c Λ (-|V| ^ (2 * n))| ^ (-1 / 2 : ℝ)) ∧
      Asymptotics.IsTheta (𝓝[<] 0)
        (fun V => |V| ^ (n - 3) * |uCurve c Λ (-|V| ^ (2 * n))| ^ (-1 / 2 : ℝ))
        (fun V => |V| ^ ((n : ℝ) - 3 - 2 * (n : ℝ) ^ 2 / (6 * n - 1))) ∧
      (n = 4 → Tendsto (fun V => |B V|) (𝓝[<] 0) atTop)))

include hn hΛ hc hSolSource hRiiSm hRiiC0B hDv3Phi hDv3LapseCancellation

/-- Source adapter for the Region II regularity nodes (RII-MAIN-GAPS 5.2;
arXiv v1 L.1839--1813): the full C0B and two third-derivative conclusions
provide Q0/Q1'. All their quantitative, trace and cancellation clauses are
retained in the named inputs, even though only their extension clauses are
needed in this regularity assembly. Smoothness is the standing source solution. -/
theorem reg41Inputs_of_sourceTopNodes : B0.Reg41Inputs n Λ uIn Ω2 r φ := by
  have hsub : regionIIV n c Λ uIn ⊆
      (fun p : ℝ × ℝ => (p.1, coordV n p.2)) ''
        (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro p ⟨q, hq, rfl⟩
    exact ⟨q, Or.inr hq, rfl⟩
  have hSmooth : ∀ k : ℕ, 2 ≤ k →
      IsDoubleNullSolution k Λ (regionIIV n c Λ uIn) Ω2 r φ :=
    fun k hk => Model2.isDoubleNullSolution_mono (solution_all_orders hSolSource hRiiSm k hk) hsub
      (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  apply reg41Inputs_of_topJets hn hc hΛ hSmooth
  · intro u1 hu1 V1 hV1
    refine ⟨C0⁻¹ * |u1|, mul_pos (inv_pos.2 hRiiC0B.1) (abs_pos.2 hu1.ne), ?_⟩
    intro p hp
    have hV1' : V1 ∈ Ioo (B0.b0VC n Λ u1) 0 := by
      simpa only [B0.b0VC, B0.b0Vchart, coordV, b0Curve_eq_vCurve hn hc] using hV1
    have hpR : p ∈ regionIIV n c Λ uIn := by
      rw [← b0Region_eq_regionIIV hn hc]
      exact B0.product_subset_regionII (by omega) hΛ hu1 hV1' hp
    have hpu : p.1 < 0 := hp.1.2.trans_lt hu1
    have hX : |u1| ≤ |p.1| := by rw [abs_of_neg hu1, abs_of_neg hpu]; linarith [hp.1.2]
    exact (mul_le_mul_of_nonneg_left hX (inv_nonneg.2 hRiiC0B.1.le)).trans
      (hRiiC0B.2.1 p hpR).1.1
  · intro f hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact hDv3Phi.2.2
    · exact hDv3LapseCancellation.2.1

/-- Graph node P:main-proposition-region-ii#mixed-derivative-continuity
(arXiv v1 L.1850, L.1815): all three specified mixed derivatives extend
continuously on the actual frozen domain. Conditional on the full C0B,
third-scalar and third-lapse source conclusions, with the standing smooth
solution. No mixed extension or lower pure-V extension is a premise. -/
theorem mixedDerivativeContinuity_of_sourceTopNodes :
    let R := regionIIV n c Λ uIn
    let S := R ∪ coneC0Minus uIn
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialV R (partialV R (fun p => Real.log (Ω2 p))))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialU R (partialV R (partialV R r)))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialV R (partialV R (partialV R r)))) R) := by
  have h := reg41Inputs_of_sourceTopNodes n hn Λ C0 Cφ Cℓ hΛ c hc uIn Ω2 r φ
    hSolSource hRiiSm hRiiC0B hDv3Phi hDv3LapseCancellation
  simpa only [b0Region_eq_regionIIV hn hc, b0Cone_eq_coneC0Minus] using
    mixedDerivativeContinuity_of_reg41Inputs hn hΛ h

/-- Qualitative part of graph node #extension-to-C0-minus (arXiv v1 L.1880):
the full third-derivative source inputs give an actual one-sided C3/C4/C3
solution on Region II union the cone. The remaining quantitative estimates
for that node are not replaced by this qualitative assertion. -/
theorem extensionToC0Minus_of_sourceTopNodes :
    ∃ Ω2' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω2' Ω2 (regionIIV n c Λ uIn) ∧
      EqOn r' r (regionIIV n c Λ uIn) ∧
      EqOn φ' φ (regionIIV n c Λ uIn) ∧
      IsDoubleNullSolution 3 Λ
        (regionIIV n c Λ uIn ∪ coneC0Minus uIn) Ω2' r' φ' := by
  have h := reg41Inputs_of_sourceTopNodes n hn Λ C0 Cφ Cℓ hΛ c hc uIn Ω2 r φ
    hSolSource hRiiSm hRiiC0B hDv3Phi hDv3LapseCancellation
  simpa only [b0Region_eq_regionIIV hn hc, b0Cone_eq_coneC0Minus] using
    extensionToC0Minus_of_reg41Inputs hn hΛ h

/-- Continuity clauses of graph node #pure-du-derivative-continuity
(arXiv v1 L.1835, L.1819): transfer every listed pure and near-pure u word
to the frozen carrier from the full source top-derivative inputs. The
unspecified global quantitative pure-u estimates remain separate obligations. -/
theorem pureDuDerivativeContinuity_of_sourceTopNodes :
    let R := regionIIV n c Λ uIn
    let S := R ∪ coneC0Minus uIn
    (∀ f ∈ ({φ, fun p => Real.log (Ω2 p)} : Set (ℝ × ℝ → ℝ)),
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧ EqOn F (partialU R (partialU R f)) R) ∧
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
        EqOn F (partialU R (partialU R (partialV R f))) R) ∧
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
        EqOn F (partialU R (partialU R (partialU R f))) R)) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialU R (partialU R r))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialU R (partialU R (partialV R r)))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialU R (partialU R (partialU R r)))) R) := by
  have h := reg41Inputs_of_sourceTopNodes n hn Λ C0 Cφ Cℓ hΛ c hc uIn Ω2 r φ
    hSolSource hRiiSm hRiiC0B hDv3Phi hDv3LapseCancellation
  simpa only [b0Region_eq_regionIIV hn hc, b0Cone_eq_coneC0Minus] using
    pureDuDerivativeContinuity_of_reg41Inputs hn hΛ h

end SourceInputs

end CriticalCollapse.RiiOwnerC
