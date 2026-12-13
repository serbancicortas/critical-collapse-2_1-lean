module

public import CriticalCollapse.Proofs.RiEps.FiniteMixed

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU ( §2, closed sides):
the highest pure-u jet has its outgoing one-sided derivative on a
rectangle contained in the original domain. Every jet is computed on
that original domain, so boundary normals are not silently changed.
This also applies at the initial cone and on either closed seam side. -/
theorem thirdU_rectangle_of_mixed_regular
    {D : Set (ℝ × ℝ)} {I J : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial)
    (hsub : I ×ˢ J ⊆ D) (hf : ContDiffOn ℝ 3 f D)
    (hm : ∀ q ∈ I ×ˢ J,
      ContDiffWithinAt ℝ 2 (partialU D (partialV D f)) D q)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    HasDerivWithinAt (fun t => partialU D (partialU D (partialU D f)) (p.1,t))
      (partialU D (partialU D (partialU D (partialV D f))) p) J p.2 := by
  let W := partialU D (partialU D f)
  let M := partialU D (partialV D f)
  have hfU : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU hf hD
  have hW : ContDiffOn ℝ 1 W D := contDiffOn_partialU hfU hD
  have he : EqOn (partialV D W) (partialU D M) D := by
    intro q hq
    have hs : EqOn (partialV D (partialU D f)) (partialU D (partialV D f)) D :=
      fun z hz => (partialU_partialV_comm (hf.of_le (by norm_num)) hD hz (hclosure hz)).symm
    exact (partialU_partialV_comm hfU hD hq (hclosure hq)).symm.trans (partialU_congr hs hq)
  have hWV (q : ℝ × ℝ) (hq : q ∈ I ×ˢ J) :
      ContDiffWithinAt ℝ 1 (partialV D W) D q := by
    have H := (hm q hq).fderivWithin_right_apply (m := 1)
      (k := fun _ : ℝ × ℝ => (1,0)) contDiffWithinAt_const hD (by norm_num) (hsub hq)
    exact H.congr (fun z hz => he hz) (he (hsub hq))
  have hU (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (hq : q ∈ I ×ˢ J)
      (hg : DifferentiableWithinAt ℝ g D q) :
      HasDerivWithinAt (fun t => g (t,q.2)) (partialU D g q) I q.1 := by
    have H := hg.hasFDerivWithinAt.comp_hasDerivWithinAt q.1
      ((hasDerivWithinAt_id q.1 I).prodMk (hasDerivWithinAt_const q.1 I q.2))
      (fun t ht => hsub ⟨ht,hq.2⟩)
    convert! H using 1
  have hV (q : ℝ × ℝ) (hq : q ∈ I ×ˢ J) :
      HasDerivWithinAt (fun t => W (q.1,t)) (partialV D W q) J q.2 := by
    have H := ((hW.differentiableOn (by norm_num)) q (hsub hq)).hasFDerivWithinAt.comp_hasDerivWithinAt q.2
      ((hasDerivWithinAt_const q.2 J q.1).prodMk (hasDerivWithinAt_id q.2 J))
      (fun t ht => hsub ⟨hq.1,ht⟩)
    convert! H using 1
  have hc : ContinuousOn (partialU D (partialV D W)) (I ×ˢ J) := by
    intro q hq
    exact ((hWV q hq).fderivWithin_right_apply (m := 0)
      (k := fun _ : ℝ × ℝ => (1,0)) contDiffWithinAt_const hD (by norm_num)
      (hsub hq)).continuousWithinAt.mono hsub
  have H := Ext.schwarzPeano_rect_on hJ hI hIn
    (f := fun q => W q.swap)
    (fx := fun q => partialV D W q.swap)
    (fy := fun q => partialU D W q.swap)
    (fyx := fun q => partialU D (partialV D W) q.swap)
    (fun (q : ℝ × ℝ) hq => by simpa only [Prod.swap] using hV q.swap ⟨hq.2,hq.1⟩)
    (fun (q : ℝ × ℝ) hq => by
      simpa only [Prod.swap] using (hU W q.swap ⟨hq.2,hq.1⟩ ((hW.differentiableOn (by norm_num)) q.swap (hsub ⟨hq.2,hq.1⟩))))
    (fun (q : ℝ × ℝ) hq => by
      simpa only [Prod.swap] using (hU (partialV D W) q.swap ⟨hq.2,hq.1⟩ ((hWV q.swap ⟨hq.2,hq.1⟩).differentiableWithinAt (by norm_num))))
    (hc.comp continuous_swap.continuousOn (fun q hq => ⟨hq.2,hq.1⟩))
    p.swap ⟨hp.2,hp.1⟩
  change HasDerivWithinAt (fun t => partialU D W (p.1,t)) (partialU D (partialV D W) p) J p.2 at H
  rw [partialU_congr he (hsub hp)] at H
  exact H

end CriticalCollapse.RiEps
