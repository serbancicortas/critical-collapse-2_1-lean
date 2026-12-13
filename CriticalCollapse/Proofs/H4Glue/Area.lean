module

public import CriticalCollapse.Proofs.Upg277.ForwardAreaFull
public import CriticalCollapse.Proofs.H4Glue.CompactInterior

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory CextO Upg277 intervalIntegral
open scoped ENNReal

/-- Graph node H4-AREA (H4-CHECK L31–35,44–49,259–273): all source
area-radius regularity clauses from the separate Region II and exterior
predecessor estimates. Compact interior smoothness supplies the centre
portion; the Region II estimate is only assumed from the curve onwards.
No global fourth-bound or area regularity premise is inserted. -/
theorem h4Area_of_inputs {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hd : ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      HasDerivWithinAt
        (iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
        (iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t)
        (forwardConeInterval n V0 ε) t)
    (c : ℝ) (hc : c < 0) (hac : (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) ≤ c)
    (hH4RII : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico c 0,
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤ C*(1+|t|^(forwardHolderExponent n-1)))
    (hH4EXT : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 V0, |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤ C)
    (hrs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => rbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0))
    (hφs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => φbg (Elem.uEps ε,V))
      (Ico (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) 0)) :
    let J := Icc 0 (forwardRadius rbg V0 ε)
    let f := forwardDatum n rbg φbg V0 ε
    ContDiffOn ℝ 3 f J ∧
    (∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
      |iteratedDerivWithin 3 f J x-iteratedDerivWithin 3 f J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f J) 0 (forwardRadius rbg V0 ε) ∧
    (∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j f J) 2 (volume.restrict J)) ∧
    (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ J → ψ 0=0 → ψ (forwardRadius rbg V0 ε)=0 →
      (∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin j f J x*derivWithin ψ J x) =
        -(∫ x in 0..forwardRadius rbg V0 ε, iteratedDerivWithin (j+1) f J x*ψ x)) ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun r => (1+r^2)^j*(iteratedDerivWithin j f J r)^2*r) J) ∧
    (∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 f J)
      (ENNReal.ofReal p) (volume.restrict J)) ∧
    (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 4 (fun W => φbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
        C*(1+|V|^(-(9/23:ℝ)))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f (Ico 0 (rbg (Elem.uEps ε,0))) := by
  have ha : (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε).ne) _)
  have hnegative := h4Area_fourth_continuous_interior ha hV0.le hφs
  obtain ⟨Cm,hCm,hm⟩ := h4Area_compactInterior_bound hac hc hnegative hH4RII
  obtain ⟨Cp,hCp,hp⟩ := hH4EXT
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤ C*(1+|t|^(forwardHolderExponent n-1)) := by
    refine ⟨Cm+Cp,add_nonneg hCm hCp,?_⟩
    intro t ht ht0
    by_cases htneg : t < 0
    · exact (hm t ⟨ht.1,htneg⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCp) (by positivity))
    · have htpos : 0 < t := lt_of_le_of_ne (le_of_not_gt htneg) (Ne.symm ht0)
      calc |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤ Cp := hp t ⟨htpos,ht.2⟩
        _ ≤ Cm+Cp := le_add_of_nonneg_left hCm
        _ ≤ (Cm+Cp)*(1+|t|^(forwardHolderExponent n-1)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (show (1:ℝ) ≤ 1+|t|^(forwardHolderExponent n-1) from
              le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg t) _)) (add_nonneg hCm hCp)
  exact h4Area_forwardDatum_full_of_physical_inputs hε hV0 hr hcentre hderiv hφ hd hbound hrs hφs

end CriticalCollapse.H4Glue
