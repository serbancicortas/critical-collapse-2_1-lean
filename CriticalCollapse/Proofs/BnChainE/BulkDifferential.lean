module

public import CriticalCollapse.Proofs.BnChainE.BulkStability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology MeasureTheory

/-- Graph node BND-BULK, characteristic integration
. A within-domain directional
derivative bound and a boundary value imply the characteristic
integral estimate; that estimate is proved, not assumed. -/
theorem bndBulk_characteristic_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set (ℝ × ℝ)} {f : ℝ × ℝ → E} {path : ℝ → ℝ × ℝ}
    {v : ℝ × ℝ} {l β : ℝ} {g : ℝ → ℝ}
    (hl : 0 ≤ l) (hf : DifferentiableOn ℝ f P)
    (hfc : ContinuousOn f P)
    (hpath : ∀ s, HasDerivAt path v s)
    (hmap : MapsTo path (Icc 0 l) P)
    (hg : ContinuousOn g (Icc 0 l))
    (hbound : ∀ s ∈ Icc 0 l,
      ‖fderivWithin ℝ f P (path s) v‖ ≤ g s)
    (hb : ‖f (path l)‖ ≤ β) :
    ‖f (path 0)‖ ≤ β + ∫ s in (0:ℝ)..l, g s := by
  have hc : ContinuousOn path (Icc 0 l) :=
    fun s _ => (hpath s).continuousAt.continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ Ioo 0 l) :
      HasDerivAt (fun s => f (path s)) (fderivWithin ℝ f P (path s) v) s := by
    have hw := (hf _ (hmap ⟨hs.1.le,hs.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt s
      (hpath s).hasDerivWithinAt hmap
    exact hw.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hi := norm_sub_le_integral_of_norm_deriv_le_of_le hl
    (hfc.comp hc hmap)
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall (fun s hs => by
      change ‖deriv (fun s => f (path s)) s‖ ≤ g s
      rw [(hd s hs).deriv]
      exact hbound s ⟨hs.1.le,hs.2.le⟩))
    (hg.intervalIntegrable_of_Icc hl)
  calc
    ‖f (path 0)‖ ≤ ‖f (path l)‖ + ‖f (path l)-f (path 0)‖ :=
      norm_le_insert _ _
    _ ≤ β + ∫ s in (0:ℝ)..l, g s := add_le_add hb hi

/-- Graph node BND-BULK, differential-system stability
. X, U and V are the source
differences, with error the sum of their norms. Directional bounds
are required only while that error is at most kappa, as obtained
from the smooth first-order system on the convex bootstrap set.
The characteristic estimates, time slices, bootstrap propagation,
and exact factor six are all derived in this theorem. -/
theorem bndBulk_from_directional_system
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {uBase uL uTop X δ L β κ : ℝ}
    {dX : ℝ × ℝ → E} {dU : ℝ × ℝ → F} {dV : ℝ × ℝ → G}
    (hbase : uBase ≤ uL) (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hβ : 0 ≤ β) (hκ : 0 < κ)
    (hX : ContDiffOn ℝ 1 dX (bndBulkDomain uL uTop X δ))
    (hU : ContDiffOn ℝ 1 dU (bndBulkDomain uL uTop X δ))
    (hV : ContDiffOn ℝ 1 dV (bndBulkDomain uL uTop X δ))
    (hboundary : ∀ p ∈ bndBulkDomain uL uTop X δ, p.2=p.1+δ/2 →
      ‖dX p‖+‖dU p‖+‖dV p‖ ≤ β)
    (htop : ∀ p ∈ bndBulkDomain uL uTop X δ, p.1=uTop → ‖dV p‖ ≤ β)
    (hsystem : ∀ p ∈ bndBulkDomain uL uTop X δ,
      ‖dX p‖+‖dU p‖+‖dV p‖ ≤ κ →
      ‖fderivWithin ℝ dU (bndBulkDomain uL uTop X δ) p (0,1)‖ ≤
        L*(‖dX p‖+‖dU p‖+‖dV p‖) ∧
      ‖fderivWithin ℝ dV (bndBulkDomain uL uTop X δ) p (1,0)‖ ≤
        L*(‖dX p‖+‖dU p‖+‖dV p‖) ∧
      ‖fderivWithin ℝ dX (bndBulkDomain uL uTop X δ) p (0,1)‖ ≤
        ‖dX p‖+‖dU p‖+‖dV p‖)
    (hsmall : 6*β*Real.exp ((2*(2*L+1))*((uTop-uBase)+(X-uBase))) ≤ κ/2) :
    ∀ p ∈ bndBulkDomain uL uTop X δ,
      ‖dX p‖+‖dU p‖+‖dV p‖ ≤
        6*β*Real.exp ((2*(2*L+1))*((uTop-uBase)+(X-uBase))) := by
  let P := bndBulkDomain uL uTop X δ
  let τ := bndBulkTime uBase uTop
  let e := fun p => ‖dX p‖+‖dU p‖+‖dV p‖
  let T := (uTop-uBase)+(X-uBase)
  let tI := uTop+δ/2-uBase
  let lenH := fun p : ℝ × ℝ => p.2-p.1-δ/2
  let lenV := fun p : ℝ × ℝ => min uTop (p.2-δ/2)-p.1
  let pathH := fun (p : ℝ × ℝ) (s : ℝ) => (p.1,p.2-s)
  let pathV := fun (p : ℝ × ℝ) (s : ℝ) => (p.1+s,p.2)
  have hPc : IsCompact P := by
    have heq : P = (Icc uL uTop ×ˢ Icc (uL+δ/2) X) ∩
        {p : ℝ × ℝ | p.1+δ/2 ≤ p.2} := by
      ext p
      constructor
      · intro hp
        exact ⟨⟨⟨hp.1,hp.2.1⟩,⟨by linarith [hp.1,hp.2.2.1],hp.2.2.2⟩⟩,hp.2.2.1⟩
      · rintro ⟨⟨hu,hv⟩,hs⟩
        exact ⟨hu.1,hu.2,hs,hv.2⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add_const _) continuous_snd)
  have hec : ContinuousOn e P := (hX.continuousOn.norm.add hU.continuousOn.norm).add hV.continuousOn.norm
  have hen : ∀ p ∈ P, 0 ≤ e p := fun p _ => by dsimp [e]; positivity
  have hτc : Continuous τ := by
    change Continuous (fun p : ℝ × ℝ => uTop-p.1+p.2-uBase)
    fun_prop
  have hτ0 : ∀ p ∈ P, 0 ≤ τ p := by
    intro p hp
    dsimp [τ,bndBulkTime]
    linarith [hp.1,hp.2.1,hp.2.2.1]
  have hτT : ∀ p ∈ P, τ p ≤ T := by
    intro p hp
    dsimp [τ,bndBulkTime,T]
    linarith [hp.1,hp.2.2.2]
  have hHpath (p : ℝ × ℝ) (s : ℝ) : HasDerivAt (pathH p) (0,-1) s := by
    simpa using (hasDerivAt_const s p.1).prodMk ((hasDerivAt_const s p.2).sub (hasDerivAt_id s))
  have hVpath (p : ℝ × ℝ) (s : ℝ) : HasDerivAt (pathV p) (1,0) s := by
    simpa using ((hasDerivAt_const s p.1).add (hasDerivAt_id s)).prodMk (hasDerivAt_const s p.2)
  have hHp (p : ℝ × ℝ) (hp : p ∈ P) : 0 ≤ lenH p ∧
      MapsTo (pathH p) (Icc 0 (lenH p)) P := by
    refine ⟨by dsimp [lenH]; linarith [hp.2.2.1],?_⟩
    intro s hs
    exact ⟨hp.1,hp.2.1,by dsimp [pathH,lenH] at *; linarith [hs.2],
      by dsimp [pathH]; linarith [hp.2.2.2,hs.1]⟩
  have hVp (p : ℝ × ℝ) (hp : p ∈ P) : 0 ≤ lenV p ∧
      MapsTo (pathV p) (Icc 0 (lenV p)) P := by
    have hmin : p.1 ≤ min uTop (p.2-δ/2) := le_min hp.2.1 (by linarith [hp.2.2.1])
    refine ⟨sub_nonneg.mpr hmin,?_⟩
    intro s hs
    have hs' : p.1+s ≤ min uTop (p.2-δ/2) := by dsimp [lenV] at hs; linarith [hs.2]
    exact ⟨by dsimp [pathV]; linarith [hp.1,hs.1],
      hs'.trans (min_le_left _ _),by dsimp [pathV]; linarith [hs'.trans (min_le_right _ _)],hp.2.2.2⟩
  have hHt (p : ℝ × ℝ) (s : ℝ) : τ (pathH p s)=τ p-s := by dsimp [τ,bndBulkTime,pathH]; ring
  have hVt (p : ℝ × ℝ) (s : ℝ) : τ (pathV p s)=τ p-s := by dsimp [τ,bndBulkTime,pathV]; ring
  have hbound (t : ℝ) (hboot : ∀ p ∈ P, τ p ≤ t → e p ≤ κ) :
      ∀ p ∈ P, τ p ≤ t → e p ≤ 6*β*Real.exp ((2*(2*L+1))*T) := by
    let S := P ∩ {p | τ p ≤ t}
    have hSc : IsCompact S := hPc.inter_right (isClosed_le hτc continuous_const)
    have hHS (p : ℝ × ℝ) (hp : p ∈ S) : MapsTo (pathH p) (Icc 0 (lenH p)) S := by
      intro s hs
      exact ⟨(hHp p hp.1).2 hs,by
        change τ (pathH p s) ≤ t
        have ht : τ p ≤ t := hp.2
        rw [hHt]
        linarith [hs.1]⟩
    have hVS (p : ℝ × ℝ) (hp : p ∈ S) : MapsTo (pathV p) (Icc 0 (lenV p)) S := by
      intro s hs
      exact ⟨(hVp p hp.1).2 hs,by
        change τ (pathV p s) ≤ t
        have ht : τ p ≤ t := hp.2
        rw [hVt]
        linarith [hs.1]⟩
    suffices hres : ∀ p ∈ S, e p ≤ 6*β*Real.exp ((2*(2*L+1))*T) from
      fun p hp ht => hres p ⟨hp,ht⟩
    apply bndBulk_from_integrals hSc hτc.continuousOn (hec.mono inter_subset_left)
      hL hβ (fun p hp => hen p hp.1) (fun p hp => hτ0 p hp.1) (fun p hp => hτT p hp.1)
      (lenH := lenH) (lenV := lenV) (pathH := pathH) (pathV := pathV)
    · intro p hp
      exact ⟨(hHp p hp.1).1,(fun s _ => (hHpath p s).continuousAt.continuousWithinAt),
        hHS p hp,fun s _ => hHt p s⟩
    · intro p hp
      exact ⟨(hVp p hp.1).1,(fun s _ => (hVpath p s).continuousAt.continuousWithinAt),
        hVS p hp,fun s _ => hVt p s⟩
    · intro p hp
      have hH := hHp p hp.1
      have hVgeo := hVp p hp.1
      have hUbound : ‖dU (pathH p (lenH p))‖ ≤ β := by
        have hb := hboundary _ (hH.2 ⟨hH.1,le_rfl⟩) (by dsimp [pathH,lenH]; ring)
        dsimp [e] at *
        linarith [norm_nonneg (dX (pathH p (lenH p))),norm_nonneg (dV (pathH p (lenH p)))]
      have hXbound : ‖dX (pathH p (lenH p))‖ ≤ β := by
        have hb := hboundary _ (hH.2 ⟨hH.1,le_rfl⟩) (by dsimp [pathH,lenH]; ring)
        linarith [norm_nonneg (dU (pathH p (lenH p))),norm_nonneg (dV (pathH p (lenH p)))]
      have hVbound : ‖dV (pathV p (lenV p))‖ ≤ β := by
        by_cases ht : uTop ≤ p.2-δ/2
        · apply htop _ (hVgeo.2 ⟨hVgeo.1,le_rfl⟩)
          dsimp [pathV,lenV]
          rw [min_eq_left ht]
          ring
        · have hb := hboundary _ (hVgeo.2 ⟨hVgeo.1,le_rfl⟩) (by
            dsimp [pathV,lenV]
            rw [min_eq_right (le_of_not_ge ht)]
            ring)
          linarith [norm_nonneg (dX (pathV p (lenV p))),norm_nonneg (dU (pathV p (lenV p)))]
      have hsysH (s : ℝ) (hs : s ∈ Icc 0 (lenH p)) :=
        hsystem _ (hH.2 hs) (hboot _ (hH.2 hs) (hHS p hp hs).2)
      have hsysV (s : ℝ) (hs : s ∈ Icc 0 (lenV p)) :=
        hsystem _ (hVgeo.2 hs) (hboot _ (hVgeo.2 hs) (hVS p hp hs).2)
      have hIntU := bndBulk_characteristic_integral (g := fun s => L*e (pathH p s)) hH.1
        (hU.differentiableOn (by norm_num)) hU.continuousOn (hHpath p) hH.2
        (continuousOn_const.mul (hec.comp (fun s _ => (hHpath p s).continuousAt.continuousWithinAt) hH.2))
        (fun s hs => by
          rw [show ((0,-1):ℝ × ℝ) = -(0,1) by ext <;> simp,map_neg,norm_neg]
          exact (hsysH s hs).1) hUbound
      have hIntX := bndBulk_characteristic_integral (g := fun s => e (pathH p s)) hH.1
        (hX.differentiableOn (by norm_num)) hX.continuousOn (hHpath p) hH.2
        (hec.comp (fun s _ => (hHpath p s).continuousAt.continuousWithinAt) hH.2)
        (fun s hs => by
          rw [show ((0,-1):ℝ × ℝ) = -(0,1) by ext <;> simp,map_neg,norm_neg]
          exact (hsysH s hs).2.2) hXbound
      have hIntV := bndBulk_characteristic_integral (g := fun s => L*e (pathV p s)) hVgeo.1
        (hV.differentiableOn (by norm_num)) hV.continuousOn (hVpath p) hVgeo.2
        (continuousOn_const.mul (hec.comp (fun s _ => (hVpath p s).continuousAt.continuousWithinAt) hVgeo.2))
        (fun s hs => (hsysV s hs).2.1) hVbound
      simp only [pathH,pathV,sub_zero,add_zero,intervalIntegral.integral_const_mul] at hIntU hIntX hIntV
      dsimp [e]
      linarith
  by_cases hne : P.Nonempty
  · have hT0 : 0 ≤ T := by obtain ⟨p,hp⟩ := hne; exact (hτ0 p hp).trans (hτT p hp)
    have hexp : 1 ≤ Real.exp ((2*(2*L+1))*T) := Real.one_le_exp_iff.mpr (by positivity)
    have hβκ : β ≤ κ/2 := by
      have hh := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 6*β by positivity)
      nlinarith
    have hhalf : ∀ p ∈ P, e p/κ ≤ 1/2 := by
      apply bndBulk_bootstrap (tI := tI) (τ := τ) hPc (hec.div_const κ) hτT
      · intro p hp t ht htp
        let q : ℝ × ℝ := (p.1,p.1+t-uTop+uBase)
        have hq : q ∈ P := ⟨hp.1,hp.2.1,
          by dsimp [q,tI] at *; linarith,
          by dsimp [q,τ,bndBulkTime] at *; linarith [hp.2.2.2]⟩
        refine ⟨q,hq,by dsimp [q,τ,bndBulkTime]; linarith,?_⟩
        rw [Prod.dist_eq,max_le_iff]
        constructor
        · simpa only [q,dist_self] using sub_nonneg.mpr htp
        · change |p.2-(p.1+t-uTop+uBase)| ≤ _
          rw [abs_of_nonneg (by dsimp [τ,bndBulkTime] at htp; linarith)]
          dsimp [τ,bndBulkTime]
          linarith
      · intro p hp ht
        have he : p.2=p.1+δ/2 := by dsimp [τ,bndBulkTime,tI] at ht; linarith [hp.2.2.1]
        exact (div_le_iff₀ hκ).mpr (by linarith [hboundary p hp he])
      · intro t _ hboot p hp ht
        have hh := hbound t (fun q hq hqt =>
          (div_le_one hκ).mp (hboot q hq hqt)) p hp ht
        apply (div_le_iff₀ hκ).mpr
        linarith
    have hfull : ∀ p ∈ P, e p ≤ κ := by
      intro p hp
      have hh := (div_le_iff₀ hκ).mp (hhalf p hp)
      linarith
    exact fun p hp => hbound T (fun q hq _ => hfull q hq) p hp (hτT p hp)
  · exact fun p hp => False.elim (hne ⟨p,hp⟩)

end CriticalCollapse.BnChainE
