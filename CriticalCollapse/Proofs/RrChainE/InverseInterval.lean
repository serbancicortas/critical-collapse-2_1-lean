module

public import CriticalCollapse.Proofs.RrChainE.Jacobian
public import CriticalCollapse.Proofs.Gt36.InverseWithin

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Filter Topology

/-- Graph node P:region-ii-epsilon-part-2-proposition#jacobian-derivatives
(source L.2686-L.2710): the actual inverse of a positive-Jacobian coordinate
on a closed interval is C3, including its two one-sided endpoint jets.
The inverse is the set-theoretic inverse on the actual coordinate image. -/
theorem inverseInterval_regular {a b eps ell0 : ℝ} {F ell : ℝ → ℝ}
    (hab : a < b) (hell : ContDiffOn ℝ 2 ell (Icc a b))
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F
      (Real.exp (- (eps*(2-eps)*(ell x-ell0)))) (Icc a b) x) :
    F '' Icc a b = Icc (F a) (F b) ∧ F a < F b ∧
    MapsTo (Function.invFunOn F (Icc a b)) (Icc (F a) (F b)) (Icc a b) ∧
    RightInvOn (Function.invFunOn F (Icc a b)) F (Icc (F a) (F b)) ∧
    ContDiffOn ℝ 3 (Function.invFunOn F (Icc a b)) (Icc (F a) (F b)) ∧
    ∀ w ∈ Icc (F a) (F b), HasDerivWithinAt (Function.invFunOn F (Icc a b))
      (Real.exp (eps*(2-eps)*(ell (Function.invFunOn F (Icc a b) w)-ell0)))
      (Icc (F a) (F b)) w := by
  have hu := uniqueDiffOn_Icc hab
  have hFc : ContinuousOn F (Icc a b) := fun x hx => (hF x hx).continuousWithinAt
  have hm : StrictMonoOn F (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hFc
      (fun x hx => (hF x (interior_subset hx)).mono interior_subset)
      (fun _ _ => Real.exp_pos _)
  have himage := hFc.image_Icc_of_monotoneOn hab.le hm.monotoneOn
  have hFab := hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  let g := Function.invFunOn F (Icc a b)
  have hgmap : MapsTo g (F '' Icc a b) (Icc a b) := fun _ hx => Function.invFunOn_mem hx
  have hgr : RightInvOn g F (F '' Icc a b) := fun _ hx => Function.invFunOn_eq hx
  have hgc := Gt36.gt36_continuousOn_invFunOn isCompact_Icc hFc hm.injOn
  have hd : EqOn (derivWithin F (Icc a b))
      (fun x => Real.exp (-(eps*(2-eps)*(ell x-ell0)))) (Icc a b) :=
    fun x hx => (hF x hx).derivWithin (hu x hx)
  have hF3 : ContDiffOn ℝ 3 F (Icc a b) := by
    rw [show (3 : WithTop ℕ∞) = 2+1 by norm_num, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨fun x hx => (hF x hx).differentiableWithinAt, by simp, ?_⟩
    exact ((contDiffOn_const.mul (hell.sub contDiffOn_const)).neg.exp).congr hd
  let e : ℝ → ℝ ≃L[ℝ] ℝ := fun x =>
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0
      (Real.exp (-(eps*(2-eps)*(ell x-ell0)))) (Real.exp_pos _).ne')
  have he : ∀ x ∈ Icc a b, HasFDerivWithinAt F (e x : ℝ →L[ℝ] ℝ) (Icc a b) x :=
    fun x hx => (hF x hx).hasFDerivWithinAt
  have hg3 := Gt36.gt36_inverse_contDiffOn (m := 2) hu hF3 e he hgc hgmap hgr
  refine ⟨himage, hFab, himage ▸ hgmap, himage ▸ hgr, himage ▸ hg3, ?_⟩
  intro w hw
  have hw' : w ∈ F '' Icc a b := himage.symm ▸ hw
  have hgi := HasFDerivWithinAt.of_local_left_inverse
    ((hgc w hw').tendsto_nhdsWithin hgmap) (he _ (hgmap hw')) hw'
    (eventually_mem_nhdsWithin.mono (fun _ hz => hgr hz))
  have hgi' : HasDerivWithinAt g
      (Real.exp (-(eps*(2-eps)*(ell (g w)-ell0))))⁻¹ (F '' Icc a b) w := by
    simpa [e, g, ContinuousLinearEquiv.unitsEquivAut] using hgi.hasDerivWithinAt
  rw [Real.exp_neg, inv_inv] at hgi'
  exact himage ▸ hgi'

/-- Graph node P:region-ii-epsilon-part-2-proposition#jacobian-derivatives
(source L.2707-L.2710): both higher-derivative estimates for the actual
inverse chart. This calculus lemma derives inverse regularity and the sign
after chart composition, rather than assuming inverse jets. -/
theorem inverseInterval_jacobianBounds {a b eps ell0 k : ℝ} {F ell : ℝ → ℝ}
    (hab : a < b) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hk : 0 < k)
    (hell : ContDiffOn ℝ 2 ell (Icc a b))
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F
      (Real.exp (-(eps*(2-eps)*(ell x-ell0)))) (Icc a b) x)
    (hsign : ∀ x ∈ Icc a b, 0 ≤ derivWithin ell (Icc a b) x)
    (hlower : ∀ x ∈ Icc a b, k ≤ derivWithin F (Icc a b) x) :
    let V := Function.invFunOn F (Icc a b)
    let S := Icc (F a) (F b)
    ∀ w ∈ S,
      |derivWithin (derivWithin V S) S w| ≤
        4*k⁻¹*eps*derivWithin (ell ∘ V) S w ∧
      |derivWithin (derivWithin (derivWithin V S) S) S w| ≤
        4*k⁻¹*(eps*|derivWithin (derivWithin (ell ∘ V) S) S w| +
          eps^2*|derivWithin (ell ∘ V) S w|^2) := by
  obtain ⟨_, hFab, hmap, _, hV3, hV⟩ := inverseInterval_regular hab hell hF
  let V := Function.invFunOn F (Icc a b)
  let S := Icc (F a) (F b)
  have hlog : ContDiffOn ℝ 2 (ell ∘ V) S :=
    hell.comp (hV3.of_le (by norm_num)) hmap
  have hsign' : ∀ w ∈ S, 0 ≤ derivWithin (ell ∘ V) S w := by
    intro w hw
    have hh := ((hell.differentiableOn (by norm_num) _ (hmap hw)).hasDerivWithinAt).comp w
      (hV w hw) hmap
    rw [hh.derivWithin (uniqueDiffOn_Icc hFab w hw)]
    exact mul_nonneg (hsign _ (hmap hw)) (Real.exp_pos _).le
  apply jacobian_within_bounds hFab he0 he1 hlog hV hsign'
  intro w hw
  have hlow := hlower _ (hmap hw)
  rw [(hF _ (hmap hw)).derivWithin (uniqueDiffOn_Icc hab _ (hmap hw))] at hlow
  have hi := inv_anti₀ hk hlow
  simpa only [Real.exp_neg, inv_inv, Function.comp_apply, V] using hi

end CriticalCollapse.RrChainE
