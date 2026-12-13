module

public import CriticalCollapse.Proofs.Upg277.AreaSobolevTransport
public import CriticalCollapse.Proofs.Upg277.FourthWeakSource

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory CextO DoubleNull
open scoped ENNReal

/-- Graph nodes H4-AREA and C3-D1, and wcc.tex L.593–601:
the actual area-radius datum has an AC third jet, all four weighted
Sobolev integrals, and the sharp finite Lp range for its fourth jet.
The physical radius chart and matched one-sided fourth estimates remain
explicit predecessor inputs; no area-coordinate or measurability premise
is added. Constants here may depend on fixed epsilon. -/
theorem h4Area_forwardDatum_sobolev_of_fourth_inputs {n : ℕ} {V0 ε : ℝ}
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
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤
        C*(1+|t|^(forwardHolderExponent n-1))) :
    let J := Icc 0 (forwardRadius rbg V0 ε)
    let f := forwardDatum n rbg φbg V0 ε
    ContDiffOn ℝ 3 f J ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f J) 0 (forwardRadius rbg V0 ε) ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn
      (fun r => (1+r^2)^j*(iteratedDerivWithin j f J r)^2*r) J) ∧
    (∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 f J)
      (ENNReal.ofReal p) (volume.restrict J)) := by
  dsimp only
  let a := -|Elem.uEps ε|^(1/(2*(n:ℝ)))
  let I := forwardConeInterval n V0 ε
  let J := Icc 0 (forwardRadius rbg V0 ε)
  let f := fun V => φbg (Elem.uEps ε,V)
  let g := forwardAreaInverse n rbg V0 ε
  have hab : a < V0 := Mga268.mgApp_cone_endpoints hε hV0
  have hR := Mga268.mgApp_forwardRadius_pos hε hV0 hr.continuousOn hcentre hderiv
  have himage := Mga268.mgApp_radius_image hε hV0 hr.continuousOn hcentre hderiv
  have hnt : I.Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,V0,⟨hab.le,le_rfl⟩,hab.ne⟩
  let : IsFiniteMeasure (volume.restrict I) := by
    dsimp only [I,forwardConeInterval]
    infer_instance
  have hD : IsIncrDiffeoOn 4 (fun V => rbg (Elem.uEps ε,V)) g I J := by
    change IsIncrDiffeoOn 4 (fun V => rbg (Elem.uEps ε,V))
      (Function.invFunOn (fun V => rbg (Elem.uEps ε,V)) I) I
      (Icc 0 (forwardRadius rbg V0 ε))
    rw [← himage]
    exact Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
      ordConnected_Icc hnt hr (by norm_num) hderiv
  have hpG : ∀ x ∈ J, 0 < derivWithin g J x := fun x hx => hD.symm.derivWithin_pos (by norm_num) hx
  have hw := h4Glue_cone_weak_Lp_of_fourth_inputs hε hV0 hφ hd hbound
  have hsourceLp (p : ℝ) (hp : 0 < p) (hpmax : p < 23/9) :
      MemLp (iteratedDerivWithin 4 f I) (ENNReal.ofReal p) (volume.restrict I) := by
    by_cases hn : n=4
    · exact hw.2.2.1 hn p hp hpmax
    · exact (hw.2.2.2 hn).mono_exponent le_top
  have hL1 : IntegrableOn (iteratedDerivWithin 4 f I) I := by
    have hh := hsourceLp 1 (by norm_num) (by norm_num)
    rw [ENNReal.ofReal_one,memLp_one_iff_integrable] at hh
    exact hh
  have htrans (p : ℝ) (hp : 0 < p) (hpmax : p < 23/9) :=
    h4Area_sobolev_comp hR hab hp hφ hD.contDiffOn_inv hD.mapsTo_inv hpG hw.1 hd hL1 (hsourceLp p hp hpmax)
  have hjets (j : ℕ) : iteratedDerivWithin j (forwardDatum n rbg φbg V0 ε) J =
      fun x => (1-ε)*iteratedDerivWithin j (f ∘ g) J x := by
    funext x
    exact iteratedDerivWithin_const_mul_field (1-ε) (f ∘ g)
  have hc := (htrans 2 (by norm_num) (by norm_num)).1
  have hac := (htrans 2 (by norm_num) (by norm_num)).2.1
  have hdatum : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) J := contDiffOn_const.mul hc
  have hLp (p : ℝ) (hp : 0 < p) (hpmax : p < 23/9) :
      MemLp (iteratedDerivWithin 4 (forwardDatum n rbg φbg V0 ε) J)
        (ENNReal.ofReal p) (volume.restrict J) := by
    rw [hjets 4]
    exact ((htrans p hp hpmax).2.2).const_mul (1-ε)
  refine ⟨hdatum,?_,?_,hLp⟩
  · rw [hjets 3]
    exact hac.const_mul (1-ε)
  · apply h4Area_weighted_H4_integrable hR hdatum
    have hh := hLp 2 (by norm_num) (by norm_num)
    simpa only [ENNReal.ofReal_ofNat] using hh

end CriticalCollapse.Upg277
