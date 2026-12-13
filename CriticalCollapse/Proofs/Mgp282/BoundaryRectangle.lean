module

public import CriticalCollapse.Proofs.Mgp282.WeakLocal
public import CriticalCollapse.Proofs.Mgp282.BoundaryFamily

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L636–641): the integrated
identity for an interior transport derivative extends to every edge of a
closed flow rectangle, including its initial-time edge and whole boundary
generators. Only continuity is required on the closed rectangle. -/
lemma transport_integrated_rectangle {a b c d : ℝ} {g h : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hh : ContinuousOn h (Icc a b ×ˢ Icc c d))
    (hd : ∀ x ∈ Ioo c d, ∀ s ∈ Ioo a b,
      HasDerivAt (fun t => g (t,x)) (h (s,x)) s) :
    ∀ x ∈ Icc c d, ∀ s ∈ Icc a b,
      g (s,x) - g (a,x) = ∫ t in a..s, h (t,x) := by
  let K := Icc a b ×ˢ Icc c d
  have hK : IsClosed K := isClosed_Icc.prod isClosed_Icc
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq hK
    (⟨fun p : K => g p, continuousOn_iff_continuous_domRestrict.mp hg⟩ : C(K,ℝ))
  obtain ⟨H,hH⟩ := ContinuousMap.exists_restrict_eq hK
    (⟨fun p : K => h p, continuousOn_iff_continuous_domRestrict.mp hh⟩ : C(K,ℝ))
  have eG : EqOn G g K := fun p hp => congrArg (fun F : C(K,ℝ) => F ⟨p,hp⟩) hG
  have eH : EqOn H h K := fun p hp => congrArg (fun F : C(K,ℝ) => F ⟨p,hp⟩) hH
  intro x hx s hs
  have eL : ∀ y ∈ Icc c d, G (s,y) - G (a,y) = g (s,y) - g (a,y) := by
    intro y hy
    rw [eG ⟨hs,hy⟩, eG ⟨⟨le_rfl,hab.le⟩,hy⟩]
  have eI : ∀ y ∈ Icc c d, (∫ t in a..s, H (t,y)) = ∫ t in a..s, h (t,y) := by
    intro y hy
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.1] at ht
    exact eH ⟨⟨ht.1,ht.2.trans hs.2⟩,hy⟩
  have he : EqOn (fun y => G (s,y) - G (a,y))
      (fun y => ∫ t in a..s, H (t,y)) (Ioo c d) := by
    intro y hy
    change G (s,y) - G (a,y) = ∫ t in a..s, H (t,y)
    rw [eL y ⟨hy.1.le,hy.2.le⟩,eI y ⟨hy.1.le,hy.2.le⟩]
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    · exact hg.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨⟨ht.1,ht.2.trans hs.2⟩,hy.1.le,hy.2.le⟩)
    · intro t ht
      exact hd y hy t ⟨ht.1,ht.2.trans_le hs.2⟩
    · exact (hh.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨⟨ht.1,ht.2.trans hs.2⟩,hy.1.le,hy.2.le⟩)).intervalIntegrable_of_Icc hs.1
  have hcL : Continuous (fun y => G (s,y) - G (a,y)) := by fun_prop
  have hcR : Continuous (fun y => ∫ t in a..s, H (t,y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y t => H (t,y)) (by fun_prop) a s
  have hec := he.closure hcL hcR
  rw [closure_Ioo hcd.ne] at hec
  have hev := hec hx
  change G (s,x) - G (a,x) = ∫ t in a..s, H (t,x) at hev
  rwa [eL x hx,eI x hx] at hev

end CriticalCollapse.Mgp282
