module

public import CriticalCollapse.Proofs.H4Glue.Area
public import CriticalCollapse.Proofs.H4Glue.ConeDerivative

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory CextO Upg277 intervalIntegral Filter Topology
open scoped ENNReal

/-- Graph node H4-AREA (H4-CHECK L31–35,44–49,259–273): all
area-radius conclusions from the actual one-sided scalar trace outputs.
The fourth-jet derivative relation is derived from interior smoothness
and recovered exterior C4. Region II jets are accepted on their own
closed interval and transferred by locality; compactness fills the
centre portion. No derivative-compatibility input is added. -/
theorem h4Area_of_trace_inputs {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hH4EXT_regular : ContDiffOn ℝ 4 (fun V => φbg (Elem.uEps ε,V)) (Icc 0 V0))
    (c : ℝ) (hc : c < 0) (hac : (-|Elem.uEps ε|^(1/(2*(n:ℝ)))) ≤ c)
    (hH4RII : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico c 0,
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (Icc c 0) t| ≤ C*(1+|t|^(forwardHolderExponent n-1)))
    (hH4EXT : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 V0, |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (Icc 0 V0) t| ≤ C)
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
  let a := -|Elem.uEps ε|^(1/(2*(n:ℝ)))
  let f := fun V => φbg (Elem.uEps ε,V)
  have ha : a < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε).ne) _)
  have hd := h4Glue_fourth_derivative ha hV0 (hφs.of_le (by simp)) hH4EXT_regular
  have hjet {J K : Set ℝ} {x : ℝ} (he : J =ᶠ[𝓝 x] K) :
      iteratedDerivWithin 4 f J x = iteratedDerivWithin 4 f K x :=
    congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => ℝ) ℝ => M (fun _ => 1))
      (iteratedFDerivWithin_congr_set (𝕜 := ℝ) he 4)
  have hRII : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico (c/2) 0,
      |iteratedDerivWithin 4 f (forwardConeInterval n V0 ε) t| ≤
        C*(1+|t|^(forwardHolderExponent n-1)) := by
    obtain ⟨C,hC,h⟩ := hH4RII
    refine ⟨C,hC,?_⟩
    intro t ht
    have hct : c < t := by linarith only [hc,ht.1]
    have he : Icc c 0 =ᶠ[𝓝 t] forwardConeInterval n V0 ε := by
      filter_upwards [Ioo_mem_nhds hct ht.2] with y hy
      apply propext
      constructor
      · intro _
        exact ⟨hac.trans hy.1.le,hy.2.le.trans hV0.le⟩
      · intro _
        exact ⟨hy.1.le,hy.2.le⟩
    rw [← hjet he]
    exact h t ⟨hct.le,ht.2⟩
  have hEXT : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 V0,
      |iteratedDerivWithin 4 f (forwardConeInterval n V0 ε) t| ≤ C := by
    obtain ⟨C,hC,h⟩ := hH4EXT
    refine ⟨C,hC,?_⟩
    intro t ht
    have he : Icc 0 V0 =ᶠ[𝓝 t] forwardConeInterval n V0 ε := by
      filter_upwards [Ioi_mem_nhds ht.1] with y hy
      apply propext
      exact ⟨fun h => ⟨ha.le.trans h.1,h.2⟩,fun h => ⟨hy.le,h.2⟩⟩
    rw [← hjet he]
    exact h t ht
  exact h4Area_of_inputs hε hV0 hr hcentre hderiv hφ hd (c/2)
    (by linarith only [hc]) (by linarith only [hac,hc]) hRII hEXT hrs hφs

end CriticalCollapse.H4Glue
