module

public import CriticalCollapse.Proofs.Mgp282.H1Supremum
public import CriticalCollapse.Proofs.Mgp282.H1Slice

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 Cont180

/-- Graph node MG-H1#bootstrap, Step 8 (MASS-GAP L418–422): the
source slice supremum of |rX| is continuous on every compact time truncation.
The slice includes the centre; all continuity is within the source domain. -/
theorem mgH1Bootstrap_modelSliceSup {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a u₀ u₁ : ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (h₀ : 0 ≤ u₀) (_h₀₁ : u₀ ≤ u₁) (h₁ : u₁ < a) :
    ContinuousOn (fun t => sSup ((fun y => |y * bondiX D r φ a (uB D r t,y)|) ''
      Icc 0 (r (t,a)))) (Icc u₀ u₁) := by
  let I := Icc u₀ u₁
  have htime : I ⊆ Ico 0 a := fun t ht => ⟨h₀.trans ht.1,ht.2.trans_lt h₁⟩
  have hm : MapsTo (fun t => (t,a)) I D := by
    intro t ht
    exact hDp (mem_deltaP_iff.mpr ⟨(htime ht).1,(htime ht).2.le,le_rfl,(htime ht).2⟩)
  have hrc : ContinuousOn (fun t => r (t,a)) I :=
    h.2.2.2.2.2.1.2.2.2.1.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) hm
  have hrn : ∀ t ∈ I, 0 ≤ r (t,a) := fun t ht =>
    (h.2.2.2.2.2.2.1 (t,a) (hm ht)).1
  have hub : ContinuousOn (uB D r) I := by
    intro t ht
    exact ((uB_hasDerivWithinAt (uB_integrand_continuousOn h hDp) (htime ht)).mono htime).continuousWithinAt
  let V : Set (ℝ × ℝ) := {p | p.1 ∈ I ∧ p.2 ∈ Icc 0 (r (p.1,a))}
  have hmap : MapsTo (fun p : ℝ × ℝ => (uB D r p.1,p.2)) V (bondiImage D r a) := by
    intro p hp
    obtain ⟨v, _, hd, he⟩ := Mgv242.section_mem hΛ h hDp hv
      (show (0:ℝ) ∈ Ico 0 a from ⟨le_rfl,ha⟩) (htime hp.1) hp.2
    exact ⟨(p.1,v),hd,he⟩
  have hXc : ContinuousOn (bondiX D r φ a) (bondiImage D r a) :=
    fun _ hq => (Mgv242.bondiX_differentiableWithinAt (φ := φ) hΛ h ha hDp hv hq).continuousWithinAt
  have hFc : ContinuousOn (fun p : ℝ × ℝ => p.2 * bondiX D r φ a (uB D r p.1,p.2)) V :=
    continuous_snd.continuousOn.mul (hXc.comp
      ((hub.comp continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk continuous_snd.continuousOn) hmap)
  exact mgH1Bootstrap_sliceSup hrc hrn hFc

end CriticalCollapse.Mgp282
