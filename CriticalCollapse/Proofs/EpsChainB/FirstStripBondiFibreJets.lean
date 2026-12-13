module

public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set BdBondi RiiEps

/-- RIIE1-E (E4), source L.896–898. If a corrected-chart fibre carries
the canonical physical radius datum, its iterated Bondi derivatives
agree with that datum's full within-radius jets. A compact subinterval
of an open chart side suffices, and its endpoints are included. -/
theorem firstStrip_bondiFibreJets {D : Set (ℝ × ℝ)} {J : Set ℝ}
    {r φ : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {u l b : ℝ}
    (hlb : l < b) (hD : UniqueDiffOn ℝ D) (hJ : UniqueDiffOn ℝ J)
    (hr : ContDiffOn ℝ 4 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hf : ContDiffOn ℝ 3 f J)
    (hSlope : ∀ p ∈ D, partialV D r p ≠ 0)
    (hFibre : MapsTo (fun x => ((u,x) : ℝ × ℝ)) (Icc l b) D)
    (hImage : MapsTo (fun x => r (u,x)) (Icc l b) J)
    (hValue : EqOn (fun x => f (r (u,x))) (fun x => φ (u,x)) (Icc l b)) :
    ∀ j : ℕ, j ≤ 3 → ∀ x ∈ Icc l b,
      iteratedDerivWithin j f J (r (u,x)) = ((radial D r)^[j] φ) (u,x) := by
  let I := Icc l b
  have hTraceDeriv {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D)
      {x : ℝ} (hx : x ∈ I) :
      HasDerivWithinAt (fun y => g (u,y)) (partialV D g (u,x)) I x :=
    (hg.differentiableOn (by norm_num) _ (hFibre hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x
      (((hasDerivAt_const x u).prodMk (hasDerivAt_id x)).hasDerivWithinAt) hFibre
  intro j
  induction j with
  | zero =>
    intro _ x hx
    simpa only [iteratedDerivWithin_zero,Function.iterate_zero,id_eq] using hValue hx
  | succ j ih =>
    intro hj x hx
    have hj' : j ≤ 3 := by omega
    have hEq : EqOn (fun y => iteratedDerivWithin j f J (r (u,y)))
        (fun y => ((radial D r)^[j] φ) (u,y)) I := fun y hy => ih hj' y hy
    have hR := hTraceDeriv (hr.of_le (by norm_num)) hx
    have hFn := hf.differentiableOn_iteratedDerivWithin (m := j)
      (by exact_mod_cast (by omega : j < 3)) hJ
    let g := (radial D r)^[j] φ
    have hFD : HasDerivWithinAt (iteratedDerivWithin j f J)
        (derivWithin (iteratedDerivWithin j f J) J (r (u,x))) J (r (u,x)) :=
      (hFn _ (hImage hx)).hasDerivWithinAt
    have hComp : HasDerivWithinAt
        (iteratedDerivWithin j f J ∘ (fun y => r (u,y)))
        (derivWithin (iteratedDerivWithin j f J) J (r (u,x))*partialV D r (u,x)) I x :=
      hFD.comp x hR hImage
    have hLeft := hComp.congr_of_mem (fun y hy => (hEq hy).symm) hx
    have hRadial : ContDiffOn ℝ 1 ((radial D r)^[j] φ) D :=
      iterated_radial_operator_contDiffOn hD hSlope j 1
        (hr.of_le (by exact_mod_cast (by omega : 1+j+1 ≤ 4)))
        (hφ.of_le (by exact_mod_cast (by omega : 1+j ≤ 3)))
    have hRight : HasDerivWithinAt (fun y => g (u,y)) (partialV D g (u,x)) I x :=
      hTraceDeriv hRadial hx
    have hUnique : UniqueDiffWithinAt ℝ I x := uniqueDiffOn_Icc hlb x hx
    have hDeriv := (hLeft.derivWithin hUnique).symm.trans (hRight.derivWithin hUnique)
    rw [iteratedDerivWithin_succ,Function.iterate_succ_apply']
    change derivWithin (iteratedDerivWithin j f J) J (r (u,x)) =
      partialV D g (u,x) / partialV D r (u,x)
    exact (eq_div_iff (hSlope _ (hFibre hx))).mpr hDeriv

end CriticalCollapse.EpsChainB
