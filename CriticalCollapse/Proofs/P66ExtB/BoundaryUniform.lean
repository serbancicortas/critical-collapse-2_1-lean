module

public import CriticalCollapse.Proofs.P66ExtB.Boundary
public import CriticalCollapse.Proofs.P66ExtB.UniformSmallness

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-B (P66-CLOSE §5.2; §4), radius
component: from normalized C1 traces and the gammabar difference, obtain
both asymptotic rows and all four B3 comparisons. The single threshold
is chosen before the cone, epsilon and trace functions. The reviewed
condition eta<=1-q is essential. These primitive trace controls must
still be obtained from the full CORNER/STRIP2-G/BD/background exports. -/
theorem p66B_uniformRadius_from_traces {C D q η : ℝ}
    (hD : 0 ≤ D) (hq : -1 < q) (hη : η ≤ 1-q) :
    ∃ U ∈ Ioc (0 : ℝ) 1, ∀ a b ε : ℝ,
      b < 0 → |a| ≤ U → 0 ≤ ε → ε ≤ 1 →
      ∀ f fε g gε : ℝ → ℝ,
      (∀ u ∈ Icc a b,
        HasDerivWithinAt (fun u => fε u-f u) (gε u-g u) (Icc a b) u) →
      fε b = f b →
      (∀ u ∈ Icc a b, |gε u-g u| ≤ D*ε*|u|^(2-η)) →
      (∀ u ∈ Icc a b, |f u+u/2| ≤ C*|u|^(q+2) ∧
        |g u+1/2| ≤ C*|u|^(q+1)) →
      ∀ u ∈ Icc a b,
        |fε u+u/2| ≤ (C+D)*|u|^(q+2) ∧
        |gε u+1/2| ≤ (C+D)*|u|^(q+1) ∧
        |u|/4 ≤ fε u ∧ fε u ≤ 3*|u|/4 ∧
        1/4 ≤ -gε u ∧ -gε u ≤ 3/4 := by
  obtain ⟨U,hU,hSmall⟩ := finite_power_threshold (fun _ : Unit => C+D)
    (fun _ => q+1) (fun _ => (1/4 : ℝ)) (fun _ => by linarith) (fun _ => by norm_num)
  refine ⟨U,hU,?_⟩
  intro a b ε hb haU he he1 f fε g gε hf hfb hDiff hBg u hu
  have hu0 : u < 0 := hu.2.trans_lt hb
  have hua : |u| ≤ |a| := by
    have ha : a < 0 := hu.1.trans_lt hu0
    rw [abs_of_neg hu0,abs_of_neg ha]
    linarith [hu.1]
  have huU : |u| ∈ Icc (0 : ℝ) U := ⟨abs_nonneg u,hua.trans haU⟩
  have hu1 : |u| ≤ 1 := huU.2.trans hU.2
  have hExp : 0 ≤ 2-η := by linarith
  have hRadius := radiusDifference_from_endpoint hb hD he hExp hf
    (sub_eq_zero.mpr hfb) hDiff u hu
  have hRpow : |u|^((2-η)+1) ≤ |u|^(q+2) :=
    Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu0.ne) hu1 (by linarith)
  have hUpow : |u|^(2-η) ≤ |u|^(q+1) :=
    Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu0.ne) hu1 (by linarith)
  have hR : |fε u-f u| ≤ D*|u|^(q+2) := by
    calc
      _ ≤ D*ε*|u|^((2-η)+1) := hRadius
      _ ≤ D*1*|u|^(q+2) := by gcongr
      _ = _ := by ring
  have hG : |gε u-g u| ≤ D*|u|^(q+1) := by
    calc
      _ ≤ D*ε*|u|^(2-η) := hDiff u hu
      _ ≤ D*1*|u|^(q+1) := by gcongr
      _ = _ := by ring
  have hRsum : |fε u+u/2| ≤ (C+D)*|u|^(q+2) := by
    have ht := abs_add_le (fε u-f u) (f u+u/2)
    have heq : fε u-f u+(f u+u/2) = fε u+u/2 := by ring
    rw [heq] at ht
    nlinarith [(hBg u hu).1]
  have hGsum : |gε u+1/2| ≤ (C+D)*|u|^(q+1) := by
    have ht := abs_add_le (gε u-g u) (g u+1/2)
    have heq : gε u-g u+(g u+1/2) = gε u+1/2 := by ring
    rw [heq] at ht
    nlinarith [(hBg u hu).2]
  have hq2 : q+1+1 = q+2 := by ring
  have hComp := p66B_comparability (β := q+1) hu0 (hSmall |u| huU ())
    (by simpa only [hq2] using hRsum) hGsum
  exact ⟨hRsum,hGsum,hComp⟩

end CriticalCollapse.P66ExtB
