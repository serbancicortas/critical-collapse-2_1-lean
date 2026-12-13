module

public import CriticalCollapse.Proofs.RrChainC.WeightGeometry
public import CriticalCollapse.Proofs.RrChainC.RadiusMonotonicity

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node RR-64-B-W (RR-64-B §4.2): the two pointwise outgoing
radius comparisons give the full two-sided derivative ratio. This is a
numerical implication of the C0 bounds, not an existence assertion. -/
theorem rr64bW_ratioComparison {A X Xp Y p pp : ℝ}
    (hA : 0 < A) (hX : 0 < X) (hXp : 0 < Xp) (hY : 0 < Y)
    (hp0 : (X+Y)/(A*Y) ≤ p) (hp1 : p ≤ A*(X+Y)/Y)
    (hpp0 : (Xp+Y)/(A*Y) ≤ pp) (hpp1 : pp ≤ A*(Xp+Y)/Y) :
    (Xp+Y)/(A^2*(X+Y)) ≤ pp/p ∧ pp/p ≤ A^2*(Xp+Y)/(X+Y) := by
  have hp : 0 < p := (by positivity : 0 < (X+Y)/(A*Y)).trans_le hp0
  have hpp : 0 < pp := (by positivity : 0 < (Xp+Y)/(A*Y)).trans_le hpp0
  constructor
  · calc
      _ = ((Xp+Y)/(A*Y))/(A*(X+Y)/Y) := by field_simp
      _ ≤ pp/p := div_le_div₀ (by positivity) hpp0 hp hp1
  · calc
      pp/p ≤ (A*(Xp+Y)/Y)/((X+Y)/(A*Y)) :=
        div_le_div₀ (by positivity) hpp1 (by positivity) hp0
      _ = _ := by field_simp

/-- Graph node RR-64-B-W (RR-64-B §4.2): multiplying the radius and
gamma comparisons proves the full two-sided W estimate with explicit
constants, and retains both sides of the derivative-ratio estimate.
The variables X,Xp are the source power weights; s=|u'|. -/
theorem rr64bW_twoSidedWeight {A X Xp Y s p pp gamma r lambda : ℝ}
    (hA : 0 < A) (hX : 0 < X) (hXp : 0 < Xp) (hY : 0 < Y) (hs : 0 < s)
    (hlambda : 0 ≤ lambda)
    (hp0 : (X+Y)/(A*Y) ≤ p) (hp1 : p ≤ A*(X+Y)/Y)
    (hpp0 : (Xp+Y)/(A*Y) ≤ pp) (hpp1 : pp ≤ A*(Xp+Y)/Y)
    (hg0 : Xp/(A*(Xp+Y)*s^2) ≤ gamma)
    (hg1 : gamma ≤ A*Xp/((Xp+Y)*s^2))
    (hr0 : s/A ≤ r) (hr1 : r ≤ A*s) :
    (Xp+Y)/(A^2*(X+Y)) ≤ pp/p ∧ pp/p ≤ A^2*(Xp+Y)/(X+Y) ∧
    lambda/A^6*((Xp+Y)*Xp/((X+Y)^2*s)) ≤ (pp/p)^2*lambda*gamma*r ∧
    (pp/p)^2*lambda*gamma*r ≤ lambda*A^6*((Xp+Y)*Xp/((X+Y)^2*s)) := by
  obtain ⟨hlo,hhi⟩ := rr64bW_ratioComparison hA hX hXp hY hp0 hp1 hpp0 hpp1
  have hgamma : 0 ≤ gamma := (by positivity : 0 ≤ Xp/(A*(Xp+Y)*s^2)).trans hg0
  have hr : 0 ≤ r := (by positivity : 0 ≤ s/A).trans hr0
  have hpp : 0 ≤ pp/p := (by positivity : 0 ≤ (Xp+Y)/(A^2*(X+Y))).trans hlo
  have hgr0 : Xp/(A^2*(Xp+Y)*s) ≤ gamma*r := by
    calc
      _ = (Xp/(A*(Xp+Y)*s^2))*(s/A) := by field_simp
      _ ≤ gamma*r := mul_le_mul hg0 hr0 (by positivity) hgamma
  have hgr1 : gamma*r ≤ A^2*Xp/((Xp+Y)*s) := by
    calc
      _ ≤ (A*Xp/((Xp+Y)*s^2))*(A*s) := mul_le_mul hg1 hr1 hr (by positivity)
      _ = _ := by field_simp
  refine ⟨hlo,hhi,?_,?_⟩
  · calc
      _ = ((Xp+Y)/(A^2*(X+Y)))^2*lambda*(Xp/(A^2*(Xp+Y)*s)) := by field_simp
      _ ≤ (pp/p)^2*lambda*(gamma*r) := by gcongr
      _ = _ := by ring
  · calc
      (pp/p)^2*lambda*gamma*r = (pp/p)^2*lambda*(gamma*r) := by ring
      _ ≤ (A^2*(Xp+Y)/(X+Y))^2*lambda*(A^2*Xp/((Xp+Y)*s)) := by gcongr
      _ = _ := by field_simp

end CriticalCollapse.RrChainC
