module

public import CriticalCollapse.Proofs.CextO.Locality
public import CriticalCollapse.Proofs.Cm232.ScalarMain

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244
open Set Filter Topology

/-- P52G-FB (source L2026–2031): restricting the background
to a smaller positive collar preserves all normal jets at V = 0,
without requiring the log-radius to be regular on the larger strip. -/
theorem p52gFb_normal_germ {B D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hBD : B =ᶠ[𝓝 p] D) (j : ℕ) (f : ℝ × ℝ → ℝ) :
    ((partialV B)^[j] f =ᶠ[𝓝[B] p] (partialV D)^[j] f) ∧
      ((partialV B)^[j] f) p = ((partialV D)^[j] f) p := by
  induction j with
  | zero => exact ⟨Filter.EventuallyEq.rfl,rfl⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨CextO.partialV_germ_eventuallyEq hBD ih.1,
      CextO.partialV_germ_eq hBD ih.1 ih.2⟩

/-- P52G-FB (source L2026–2031): the mixed log-radius jets
are likewise independent of the qualitative positive collar. -/
theorem p52gFb_mixed_germ {B D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hBD : B =ᶠ[𝓝 p] D) (j : ℕ) (f : ℝ × ℝ → ℝ) :
    partialU B ((partialV B)^[j] f) p = partialU D ((partialV D)^[j] f) p :=
  CextO.partialU_germ_eq hBD (p52gFb_normal_germ hBD j f).1
    (p52gFb_normal_germ hBD j f).2

/-- P52G-FB (source L2026–2031): two background strips
with positive widths have the same domain germ on their common top edge. -/
theorem p52gFb_strip_germ (I : Set ℝ) {s S u : ℝ}
    (hs : 0 < s) (hsS : s ≤ S) :
    (I ×ˢ Icc (-s) 0) =ᶠ[𝓝 (u,0)] (I ×ˢ Icc (-S) 0) := by
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (u,0), -s < q.2 :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds (by simpa using neg_neg_of_pos hs)
  filter_upwards [hnear] with q hq
  apply propext
  constructor
  · intro hp
    exact ⟨hp.1,⟨by linarith [hp.2.1],hp.2.2⟩⟩
  · intro hp
    exact ⟨hp.1,hq.le,hp.2.2⟩

/-- P52G-FB (source L2008–2012): the mixed operator on
the actual auxiliary u slice respects equality of scalar fields on D. -/
theorem p52gFb_mixed_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g D) (j : ℕ) {p : ℝ × ℝ} (hp : p ∈ D) :
    Cm232.mixedV {u | (u,p.2) ∈ D} D j f p =
      Cm232.mixedV {u | (u,p.2) ∈ D} D j g p := by
  unfold Cm232.mixedV
  apply derivWithin_congr
  · intro u hu
    exact Calc.iterate_partialV_congr j he hu
  · exact Calc.iterate_partialV_congr j he hp

/-- P52G-FB (source L2008–2012): the actual forcing
residual respects equality of the renormalized scalar on its source domain. -/
theorem p52gFb_residual_congr {D : Set (ℝ × ℝ)} {f g r : ℝ × ℝ → ℝ}
    (he : EqOn f g D) (i : ℕ) {p : ℝ × ℝ} (hp : p ∈ D) :
    Cm232.renormalizedForcing {u | (u,p.2) ∈ D} D r f i p =
      Cm232.renormalizedForcing {u | (u,p.2) ∈ D} D r g i p := by
  unfold Cm232.renormalizedForcing Cm232.waveCommutator
  simp_rw [p52gFb_mixed_congr he _ hp,Calc.iterate_partialV_congr _ he hp]

end CriticalCollapse.Ext244
