module

public import CriticalCollapse.Proofs.Pers270.HalfOpen

@[expose] public section
namespace CriticalCollapse.Pers270
open Set YClass

/-- Graph node CTX-PERS, area-radius interval:
a continuous strictly increasing cone radius, zero at the vertex and
bounded above, maps its half-open cone onto a half-open radius interval. -/
theorem coneRadius_halfOpen_image {u a : ℝ} {χ : ℝ → ℝ} (hu : u < a)
    (hc : ContinuousOn χ (Ico u a)) (hm : StrictMonoOn χ (Ico u a))
    (hzero : χ u = 0) (hb : BddAbove (χ '' Ico u a)) :
    ∃ q : ℝ, 0 < q ∧ χ '' Ico u a = Ico 0 q := by
  let S := χ '' Ico u a
  let q := sSup S
  have hne : S.Nonempty := ⟨χ u,u,⟨le_rfl,hu⟩,rfl⟩
  obtain ⟨w,huw,hwa⟩ := exists_between hu
  have hp : 0 < q := by
    have hh : 0 < χ w := by rw [← hzero]; exact hm ⟨le_rfl,hu⟩ ⟨huw.le,hwa⟩ huw
    exact hh.trans_le (le_csSup hb ⟨w,⟨huw.le,hwa⟩,rfl⟩)
  refine ⟨q,hp,Set.ext (fun x => ⟨?_,?_⟩)⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,hvw,hwa⟩ := exists_between hv.2
    refine ⟨?_,(hm hv ⟨hv.1.trans hvw.le,hwa⟩ hvw).trans_le
      (le_csSup hb ⟨w,⟨hv.1.trans hvw.le,hwa⟩,rfl⟩)⟩
    rw [← hzero]
    exact hm.monotoneOn ⟨le_rfl,hu⟩ hv hv.1
  · intro hx
    obtain ⟨z,hz,hxz⟩ := exists_lt_of_lt_csSup hne hx.2
    obtain ⟨v,hv,rfl⟩ := hz
    have hsub : Icc u v ⊆ Ico u a := fun y hy => ⟨hy.1,hy.2.trans_lt hv.2⟩
    have he : χ '' Icc u v = Icc 0 (χ v) := by
      simpa only [hzero] using (hc.mono hsub).image_Icc_of_monotoneOn hv.1
        (hm.monotoneOn.mono hsub)
    have hx' : x ∈ χ '' Icc u v := by rw [he]; exact ⟨hx.1,hxz.le⟩
    obtain ⟨y,hy,hyx⟩ := hx'
    exact ⟨y,hsub hy,hyx⟩

/-- Graph node CTX-PERS, area-radius datum on the whole half-open cone
: compatible closed-cone data with one Y cap determine
one representative on the full radius image with the same Y cap. The
inverse is used only on that image. -/
theorem halfOpen_areaDatum {α u a A : ℝ} {χ ψ : ℝ → ℝ}
    (hu : u < a) (hA : 0 ≤ A)
    (hc : ContinuousOn χ (Ico u a)) (hm : StrictMonoOn χ (Ico u a))
    (hzero : χ u = 0) (hb : BddAbove (χ '' Ico u a))
    (hd : ∀ b ∈ Ioo u a, ∃ F : ℝ → ℝ,
      MemY α (χ b) F ∧ yNorm α (χ b) F ≤ A ∧
      ∀ v ∈ Icc u b, ψ v = F (χ v)) :
    ∃ q : ℝ, 0 < q ∧ χ '' Ico u a = Ico 0 q ∧
      ∃ F : ℝ → ℝ, MemYOpen α q F ∧ yOpenNorm α q F ≤ A ∧
        ∀ v ∈ Ico u a, ψ v = F (χ v) := by
  obtain ⟨q,hq,himg⟩ := coneRadius_halfOpen_image hu hc hm hzero hb
  let F : ℝ → ℝ := fun x => ψ (Function.invFunOn χ (Ico u a) x)
  have hF : ∀ v ∈ Ico u a, ψ v = F (χ v) := by
    intro v hv
    change ψ v = ψ (Function.invFunOn χ (Ico u a) (χ v))
    rw [hm.injOn.leftInvOn_invFunOn hv]
  have hlocal : ∀ t ∈ Ioo 0 q, MemY α t F ∧ yNorm α t F ≤ A := by
    intro t ht
    obtain ⟨z,hz,htz⟩ := exists_lt_of_lt_csSup
      (show (χ '' Ico u a).Nonempty from ⟨χ u,u,⟨le_rfl,hu⟩,rfl⟩) (show t < sSup (χ '' Ico u a) from by
        have hsup : sSup (χ '' Ico u a) = q := by rw [himg]; exact csSup_Ico hq
        rw [hsup]
        exact ht.2)
    obtain ⟨b,hb,rfl⟩ := hz
    have hub : u < b := by
      by_contra hn
      have he : b = u := le_antisymm (le_of_not_gt hn) hb.1
      rw [he,hzero] at htz
      linarith only [ht.1,htz]
    obtain ⟨G,hG,hGN,hdata⟩ := hd b ⟨hub,hb.2⟩
    have hsub : Icc u b ⊆ Ico u a := fun v hv => ⟨hv.1,hv.2.trans_lt hb.2⟩
    have himgb : χ '' Icc u b = Icc 0 (χ b) := by
      simpa only [hzero] using (hc.mono hsub).image_Icc_of_monotoneOn hub.le
        (hm.monotoneOn.mono hsub)
    have heq : EqOn F G (Icc 0 (χ b)) := by
      intro x hx
      rw [← himgb] at hx
      obtain ⟨v,hv,rfl⟩ := hx
      exact (hF v (hsub hv)).symm.trans (hdata v hv)
    have hr := memY_restrict hG ht.1 htz.le
    have heqt : EqOn F G (Icc 0 t) := heq.mono (Icc_subset_Icc le_rfl htz.le)
    exact ⟨Pers259.memY_congr hr.1 heqt,by rw [yNorm_congr heqt]; exact hr.2.trans hGN⟩
  have h := memYOpen_of_uniform hA hlocal
  exact ⟨q,hq,himg,F,h.1,h.2,hF⟩

end CriticalCollapse.Pers270
