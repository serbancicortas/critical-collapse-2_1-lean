module

public import CriticalCollapse.Proofs.Cext206.GaugeScalar

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt GC3 Loc4b ZClass
open scoped ENNReal

/-- Graph node CTX-GC(d), linear chart calculus: finite source rho-t Hölder size at any order
n≥2 gives finite ordered null-coordinate Hölder size. This proves the
complete affine chain rule on compact convex domains, within their
boundaries, without a global differentiability premise. -/
theorem ctxGc_holderSize_rhoT_to_null {Q : Set (ℝ × ℝ)} {n : ℕ} {β : ℝ}
    {f : ℝ × ℝ → ℝ} (hn : 2 ≤ n) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hQ : UniqueDiffOn ℝ Q) (hcpt : IsCompact Q) (hconv : Convex ℝ Q)
    (hf : ContDiffOn ℝ n f Q)
    (hfin : c3xHolderDerivativeSize n β (rhoTDomain Q) (pullbackRhoT f) < ⊤) :
    c3xHolderDerivativeSize n β Q f < ⊤ := by
  let T := rhoTDomain Q
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_rhoTDomain hQ
  have hP := goodPred_holder hcpt hβ.2
  have hmap : MapsTo rhoTMap Q T := by
    intro q hq
    change rhoTInv (rhoTMap q) ∈ Q
    rwa [rhoTInv_rhoTMap]
  have hz : holderSemi β Q (fun _ => (0:ℝ)) < ⊤ :=
    hP.lip _ 0 (fun x hx y hy => by simp)
  have htop (s : ℝ) : holderSemi β Q
      (fun q => iteratedDerivWithin n id (univ : Set ℝ) (q.2+s*q.1)) < ⊤ := by
    have he : (fun q : ℝ × ℝ => iteratedDerivWithin n id (univ : Set ℝ) (q.2+s*q.1)) =
        fun _ => (0:ℝ) := by
      funext q
      rw [iteratedDerivWithin_id (h := uniqueDiffOn_univ) (hx := mem_univ _)]
      simp only [show n ≠ 0 by omega,show n ≠ 1 by omega,ite_false]
    rwa [he]
  have hm := cls_lift hP hQ hconv hcpt uniqueDiffOn_univ
    (s := (-1:ℝ)) (fun q hq => mem_univ _) n id contDiffOn_id (htop (-1))
  have hp := cls_lift hP hQ hconv hcpt uniqueDiffOn_univ
    (s := (1:ℝ)) (fun q hq => mem_univ _) n id contDiffOn_id (htop 1)
  have hψ1 : Cls Q (fun g => holderSemi β Q g < ⊤) n (fun q => (rhoTMap q).1) :=
    cls_congr hP (cls_const_mul hP hQ hconv hcpt (1/2) hm) (fun q hq => by
      dsimp [rhoTMap]; ring)
  have hψ2 : Cls Q (fun g => holderSemi β Q g < ⊤) n (fun q => (rhoTMap q).2) :=
    cls_congr hP (cls_const_mul hP hQ hconv hcpt (1/2) hp) (fun q hq => by
      dsimp [rhoTMap]; ring)
  have hLip : ∀ x y : ℝ × ℝ, zDist (rhoTMap x) (rhoTMap y) ≤ 1*zDist x y := by
    intro x y
    have he : zDist (rhoTMap x) (rhoTMap y)^2 = (zDist x y)^2/2 := by
      rw [zDist_sq,zDist_sq]
      dsimp [rhoTMap]
      ring
    nlinarith [zDist_nonneg x y,zDist_nonneg (rhoTMap x) (rhoTMap y)]
  have h0 : ∀ g, ContinuousOn g T → holderSemi β T g < ⊤ →
      holderSemi β Q (g ∘ fun q => ((rhoTMap q).1,(rhoTMap q).2)) < ⊤ := by
    intro g hg hgf
    exact (c3xGC_holderSemi_comp_lipschitz hβ.1 (by norm_num : (0:ℝ) ≤ 1) hmap
      (fun x hx y hy => hLip x y) hgf).trans_lt ENNReal.ofReal_lt_top
  have hsource : Cls T (fun g => holderSemi β T g < ⊤) n (pullbackRhoT f) :=
    (cls_iff_forall hT n _ (contDiffOn_pullbackRhoT hf)).2
      ((holderSize_lt_top_iff _ _ _ _).1 hfin)
  have hcomp := cls_comp hP hQ hconv hcpt hmap h0 hψ1 hψ2 hsource
  have hfield : Cls Q (fun g => holderSemi β Q g < ⊤) n f :=
    cls_congr hP hcomp (fun q hq => by
      change f (rhoTInv (rhoTMap q)) = f q
      rw [rhoTInv_rhoTMap])
  exact (holderSize_lt_top_iff _ _ _ _).2 ((cls_iff_forall hQ n _ hf).1 hfield)

end CriticalCollapse.Cext206
