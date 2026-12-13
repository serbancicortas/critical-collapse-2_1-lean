module

public import CriticalCollapse.Proofs.BnChainD.DiagonalTail
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Loc4Thm171.Compactness

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology GtCt14

/--: the full ordered coordinate jet
through order two, in the order value,U,V,UU,VU,UV,VV. The mixed
orders are both retained, with derivatives within the ambient polygon. -/
noncomputable def bnc05Jet (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 7 → ℝ :=
  ![f p,partialU D f p,partialV D f p,
    partialU D (partialU D f) p,partialV D (partialU D f) p,
    partialU D (partialV D f) p,partialV D (partialV D f) p]

/-- Graph node BNC-05#compactness:
a bounded first coordinate jet yields a Lipschitz bound on the whole
convex domain, with no distance from the centre or initial edge. -/
theorem bnc05_first_jet_lipschitz {D : Set (ℝ × ℝ)} (hD : Convex ℝ D)
    {f : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ 1 f D) (hb : JetDist 1 D f (fun _ => 0) C) :
    ∀ p ∈ D, ∀ q ∈ D, dist (f p) (f q) ≤ 2*C*dist p q := by
  have hd (p : ℝ × ℝ) (hp : p ∈ D) : ‖fderivWithin ℝ f D p‖ ≤ 2*C := by
    rw [← CextO.derivativeFromPartials_eq]
    apply CextO.norm_derivativeFromPartials_le hC
    · simpa only [partialU,sub_zero] using (jetDist_zero_succ.mp hb).2.1 p hp
    · simpa only [partialV,sub_zero] using (jetDist_zero_succ.mp hb).2.2 p hp
  intro p hp q hq
  simpa only [dist_eq_norm] using hD.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun p hp => (hf.differentiableOn one_ne_zero p hp).hasFDerivWithinAt) hd hq hp

/-- Graph node BNC-05#compactness:
the actual C3 bound gives a continuous, bounded, uniformly Lipschitz
finite vector containing every ordered jet through order two. -/
theorem bnc05_finite_jet_bounds {D : Set (ℝ × ℝ)} (hD : Convex ℝ D)
    (hU : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ 3 f D) (hb : JetDist 3 D f (fun _ => 0) C) :
    ContinuousOn (bnc05Jet D f) D ∧ (∀ p ∈ D, ‖bnc05Jet D f p‖ ≤ C) ∧
      ∀ p ∈ D, ∀ q ∈ D, dist (bnc05Jet D f p) (bnc05Jet D f q) ≤ 2*C*dist p q := by
  have hU2 := Calc.contDiffOn_partialU hU hf
  have hV2 := Calc.contDiffOn_partialV hU hf
  have hUU := Calc.contDiffOn_partialU hU hU2
  have hVU := Calc.contDiffOn_partialV hU hU2
  have hUV := Calc.contDiffOn_partialU hU hV2
  have hVV := Calc.contDiffOn_partialV hU hV2
  have hbu : JetDist 2 D (partialU D f) (fun _ => 0) C := by
    simpa [Loc4b.pd] using hb.pd_zero true
  have hbv : JetDist 2 D (partialV D f) (fun _ => 0) C := by
    simpa [Loc4b.pd] using hb.pd_zero false
  have hbuu : JetDist 1 D (partialU D (partialU D f)) (fun _ => 0) C := by
    simpa [Loc4b.pd] using hbu.pd_zero true
  have hbvu : JetDist 1 D (partialV D (partialU D f)) (fun _ => 0) C := by
    simpa [Loc4b.pd] using hbu.pd_zero false
  have hbuv : JetDist 1 D (partialU D (partialV D f)) (fun _ => 0) C := by
    simpa [Loc4b.pd] using hbv.pd_zero true
  have hbvv : JetDist 1 D (partialV D (partialV D f)) (fun _ => 0) C := by
    simpa [Loc4b.pd] using hbv.pd_zero false
  have hc (j : Fin 7) : ContinuousOn (fun p => bnc05Jet D f p j) D := by
    fin_cases j
    · exact hf.continuousOn
    · exact hU2.continuousOn
    · exact hV2.continuousOn
    · exact hUU.continuousOn
    · exact hVU.continuousOn
    · exact hUV.continuousOn
    · exact hVV.continuousOn
  have hval (j : Fin 7) (p : ℝ × ℝ) (hp : p ∈ D) : |bnc05Jet D f p j| ≤ C := by
    fin_cases j
    · simpa [bnc05Jet] using hb.zero p hp
    · simpa [bnc05Jet] using hbu.zero p hp
    · simpa [bnc05Jet] using hbv.zero p hp
    · simpa [bnc05Jet] using hbuu.zero p hp
    · simpa [bnc05Jet] using hbvu.zero p hp
    · simpa [bnc05Jet] using hbuv.zero p hp
    · simpa [bnc05Jet] using hbvv.zero p hp
  refine ⟨continuousOn_pi.mpr hc,fun p hp => (pi_norm_le_iff_of_nonneg hC).mpr ?_,?_⟩
  · intro j
    exact hval j p hp
  · intro p hp q hq
    apply (dist_pi_le_iff (by positivity : 0 ≤ 2*C*dist p q)).mpr
    intro j
    fin_cases j
    · exact bnc05_first_jet_lipschitz hD hC (hf.of_le (by norm_num))
        hb.lower.lower p hp q hq
    · exact bnc05_first_jet_lipschitz hD hC (hU2.of_le (by norm_num))
        hbu.lower p hp q hq
    · exact bnc05_first_jet_lipschitz hD hC (hV2.of_le (by norm_num))
        hbv.lower p hp q hq
    · exact bnc05_first_jet_lipschitz hD hC hUU hbuu p hp q hq
    · exact bnc05_first_jet_lipschitz hD hC hVU hbvu p hp q hq
    · exact bnc05_first_jet_lipschitz hD hC hUV hbuv p hp q hq
    · exact bnc05_first_jet_lipschitz hD hC hVV hbvv p hp q hq

end CriticalCollapse.BnChainD
