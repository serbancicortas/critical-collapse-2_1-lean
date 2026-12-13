module

public import CriticalCollapse.Proofs.Mgp282.TransportBoundary

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L636–641): the integrated
identity extends to a limiting whole generator by continuity on a compact
flow rectangle. The functions are assumed continuous only on that rectangle;
continuous extensions are constructed in the proof. -/
lemma transport_integrated_boundary_family {a b c d : ℝ} {g h : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d)
    (hg : ContinuousOn g (Icc c d ×ˢ Icc a b))
    (hh : ContinuousOn h (Icc c d ×ˢ Icc a b))
    (hid : ∀ x ∈ Ico c d, ∀ s ∈ Icc a b,
      g (x,s) - g (x,a) = ∫ t in a..s, h (x,t)) :
    ∀ x ∈ Icc c d, ∀ s ∈ Icc a b,
      g (x,s) - g (x,a) = ∫ t in a..s, h (x,t) := by
  let S := Icc c d ×ˢ Icc a b
  have hS : IsClosed S := isClosed_Icc.prod isClosed_Icc
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hS
    (⟨fun p : S => g p, continuousOn_iff_continuous_domRestrict.mp hg⟩ : C(S, ℝ))
  obtain ⟨H, hH⟩ := ContinuousMap.exists_restrict_eq hS
    (⟨fun p : S => h p, continuousOn_iff_continuous_domRestrict.mp hh⟩ : C(S, ℝ))
  have eG : EqOn G g S := by
    intro p hp
    exact congrArg (fun f : C(S, ℝ) => f ⟨p,hp⟩) hG
  have eH : EqOn H h S := by
    intro p hp
    exact congrArg (fun f : C(S, ℝ) => f ⟨p,hp⟩) hH
  intro x hx s hs
  have eI : ∀ y ∈ Icc c d, (∫ t in a..s, H (y,t)) = ∫ t in a..s, h (y,t) := by
    intro y hy
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.1] at ht
    exact eH ⟨hy, ht.1, ht.2.trans hs.2⟩
  have eL : ∀ y ∈ Icc c d, G (y,s) - G (y,a) = g (y,s) - g (y,a) := by
    intro y hy
    rw [eG ⟨hy,hs⟩, eG ⟨hy,le_rfl,hab.le⟩]
  have ec : EqOn (fun y => G (y,s) - G (y,a)) (fun y => ∫ t in a..s, H (y,t)) (Ico c d) := by
    intro y hy
    change G (y,s) - G (y,a) = ∫ t in a..s, H (y,t)
    rw [eL y ⟨hy.1,hy.2.le⟩, eI y ⟨hy.1,hy.2.le⟩]
    exact hid y hy s hs
  have hLc : Continuous (fun y => G (y,s) - G (y,a)) :=
    (G.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (G.continuous.comp (continuous_id.prodMk continuous_const))
  have hRc : Continuous (fun y => ∫ t in a..s, H (y,t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y t => H (y,t)) (by fun_prop) a s
  have hc := ec.closure hLc hRc
  rw [closure_Ico hcd.ne] at hc
  have he := hc hx
  change G (x,s) - G (x,a) = ∫ t in a..s, H (x,t) at he
  rw [eL x hx, eI x hx] at he
  exact he

end CriticalCollapse.Mgp282
