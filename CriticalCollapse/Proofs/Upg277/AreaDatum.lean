module

public import CriticalCollapse.Proofs.Cxt273.ConeClosure
public import CriticalCollapse.Proofs.Pers259.InverseRadius
public import CriticalCollapse.Proofs.Cext206.GaugeSlopes

@[expose] public section
namespace CriticalCollapse.Upg277
open Set DoubleNull YClass Rs264

/-- Graph node GT-CT-CEXT#stage2, area-radius conversion
: an actual physical Y datum
on a positive-slope C3 source cone gives the canonical area-radius
Y datum. Compactness supplies all general-c chart constants; no
uniformity in the extension width is needed or claimed. -/
theorem coneDatum_memY_of_physical {Λ R α u l : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hα : 1/2 < α ∧ α < 1)
    (hl : 0 < l) (hS : ∀ v ∈ Icc u (u+l), (u,v) ∈ D)
    (hv : ∀ v ∈ Icc u (u+l), 0 < partialV D r (u,v))
    (hf : MemY α l (fun x => φ (u,u+x))) :
    MemY α (r (u,u+l)) (coneDatum r φ u l) := by
  let χ := fun x => r (u,u+x)
  let f := fun x => φ (u,u+x)
  have hmap : ∀ x ∈ Icc (0:ℝ) l, (u,u+x) ∈ D :=
    fun x hx => hS (u+x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hs := hdev.2.2.2.2.2.1
  have hχ : ContDiffOn ℝ 3 χ (Icc 0 l) := hs.2.2.2.1.comp (by fun_prop) hmap
  have hχ0 : χ 0 = 0 := by
    simpa only [χ,add_zero] using
      (hdev.2.2.2.2.2.2.1 (u,u) (hS u ⟨le_rfl,by linarith⟩)).2.mpr rfl
  have hχ' : ∀ x ∈ Icc 0 l, 0 < derivWithin χ (Icc 0 l) x := by
    intro x hx
    have hline : HasDerivWithinAt (fun x : ℝ => ((u,u+x) : ℝ × ℝ)) (0,1) (Icc 0 l) x := by
      simpa using ((hasDerivAt_const x u).prodMk ((hasDerivAt_const x u).add (hasDerivAt_id x))).hasDerivWithinAt
    have he := (hs.2.2.2.1.differentiableOn (by norm_num) _ (hmap x hx)).hasFDerivWithinAt.comp_hasDerivWithinAt
      x hline hmap
    rw [show derivWithin χ (Icc 0 l) x = partialV D r (u,u+x) from
      he.derivWithin (uniqueDiffOn_Icc hl x hx)]
    exact hv _ ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hχd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc (0:ℝ) l).Nontrivial from ⟨0,⟨le_rfl,hl.le⟩,l,⟨hl.le,le_rfl⟩,hl.ne⟩)
    hχ (by norm_num) hχ'
  obtain ⟨c,hc,hslopes⟩ := Cext206.Gauge3.ctxGc_compact_slopes hχd
  have hm := Pers259.memY_inverse_radius hα (inv_pos.mpr hc) hl hχ hχ0
    (by simpa only [inv_inv] using hslopes) hf
  have hchart := gtCtRs_coneChart hdev hl hS hv
  have hχl : χ l = r (u,u+l) := rfl
  rw [hχl] at hm
  apply Pers259.memY_congr hm
  intro y hy
  have himg : χ '' Icc (0:ℝ) l = Icc 0 (r (u,u+l)) := by
    simpa only [hχ0,hχl] using hχ.continuousOn.image_Icc_of_monotoneOn hl.le hχd.strictMonoOn.monotoneOn
  have hy' : y ∈ χ '' Icc (0:ℝ) l := by rwa [himg]
  obtain ⟨x,hx,hxy⟩ := hy'
  have hinv := hχd.leftInvOn hx
  rw [← hxy]
  change coneDatum r φ u l (r (u,u+x)) = φ (u,u+Function.invFunOn χ (Icc 0 l) (χ x))
  rw [hinv]
  exact hchart.2.2.2.2 (u+x) ⟨by linarith [hx.1],by linarith [hx.2]⟩

end CriticalCollapse.Upg277
