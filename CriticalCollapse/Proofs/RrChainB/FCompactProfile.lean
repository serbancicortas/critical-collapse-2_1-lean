module

public import CriticalCollapse.Proofs.RrChainB.SourceRadial
public import CriticalCollapse.Proofs.RrChainB.ConsBondiPullback
public import CriticalCollapse.Proofs.P66ExtA.SourceSlices

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull

/-- RR-63-F, I-m: a fixed closed outgoing cone gives a compact Bondi
profile. Its three radial jets agree with the within-image derivatives
at both endpoints, and compactness supplies a single bound for all four
orders. A fixed background cone can be used for every epsilon. -/
theorem rr63F_compactRadialProfile
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 1 r D) (hf : ContDiffOn ℝ 3 phi D)
    (hV : ∀ p ∈ D, 0 < partialV D r p)
    (hInv : ContDiffOn ℝ 3 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D))
    (hseg : ∀ v ∈ Icc a b, (u,v) ∈ D) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let F := fun q => phi (Function.invFunOn chart D q)
    let J := Icc (r (u,a)) (r (u,b))
    let profile := fun x => F (u,x)
    ContDiffOn ℝ 3 profile J ∧
    (∀ k ≤ 3, ∀ x ∈ J,
      iteratedDerivWithin k profile J x = ((partialV B)^[k] F) (u,x)) ∧
    ∃ M ≥ 0, ∀ k ≤ 3, ∀ x ∈ J, |iteratedDerivWithin k profile J x| ≤ M := by
  intro chart B F J profile
  obtain ⟨hm,hIm⟩ := rr63F_sourceRadialImage hr hseg (fun v hv => hV _ (hseg v hv))
  have hJ0 : r (u,a) < r (u,b) := hm ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  have hMap : MapsTo (fun x : ℝ => (u,x)) J B := by
    intro x hx
    change x ∈ Icc (r (u,a)) (r (u,b)) at hx
    rw [← hIm hab.le] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    exact mem_image_of_mem chart (hseg v hv)
  have hB := RiEps.bondiImage_uniqueDiffOn hD (hr.differentiableOn (by norm_num))
    (fun q hq => (hV q hq).ne')
  have hF : ContDiffOn ℝ 3 F B := hf.comp hInv (surjOn_image chart D).mapsTo_invFunOn
  have hProfile : ContDiffOn ℝ 3 profile J :=
    hF.comp (contDiffOn_const.prodMk contDiffOn_id) hMap
  have hJets := P66ExtA.sourceSlice_partialV_jets hB (uniqueDiffOn_Icc hJ0) hMap hF
  refine ⟨hProfile,hJets,?_⟩
  have hBound (k : ℕ) (hk : k ≤ 3) :
      ∃ M ≥ 0, ∀ x ∈ J, |iteratedDerivWithin k profile J x| ≤ M := by
    have hCont : ContDiffOn ℝ 0 ((partialV B)^[k] F) B :=
      Calc.contDiffOn_iterate_partialV hB k 0
        (hF.of_le (by exact_mod_cast (show 0+k ≤ 3 by omega)))
    have hc : ContinuousOn (iteratedDerivWithin k profile J) J :=
      (hCont.continuousOn.comp (by fun_prop) hMap).congr (hJets k hk)
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc.abs
    exact ⟨max M 0,le_max_right _ _,fun x hx =>
      (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  obtain ⟨M0,hM0,H0⟩ := hBound 0 (by omega)
  obtain ⟨M1,hM1,H1⟩ := hBound 1 (by omega)
  obtain ⟨M2,hM2,H2⟩ := hBound 2 (by omega)
  obtain ⟨M3,hM3,H3⟩ := hBound 3 (by omega)
  refine ⟨M0+M1+M2+M3,by positivity,?_⟩
  intro k hk x hx
  interval_cases k
  · exact (H0 x hx).trans (by linarith only [hM1,hM2,hM3])
  · exact (H1 x hx).trans (by linarith only [hM0,hM2,hM3])
  · exact (H2 x hx).trans (by linarith only [hM0,hM1,hM3])
  · exact (H3 x hx).trans (by linarith only [hM0,hM1,hM2])

/-- RR-63-F, I-m: the enlarged background radial interval contains
the epsilon image once the endpoint displacement fits within its
vertical margin. Both cone profiles vanish at the common centre. -/
theorem rr63F_initialRadiusCoverage
    {r rE : ℝ → ℝ} {a b bE : ℝ}
    (ha : a ≤ bE) (hb : bE ≤ b)
    (hr : ContinuousOn r (Icc a b)) (hE : ContinuousOn rE (Icc a bE))
    (hm : MonotoneOn r (Icc a b)) (hmE : MonotoneOn rE (Icc a bE))
    (hc : r a = rE a)
    (hSlope : ∀ v ∈ Ioo a b, ∃ p ≥ (1/4:ℝ), HasDerivWithinAt r p (Icc a b) v)
    (hShift : |rE bE-r bE| ≤ (b-bE)/4) :
    rE '' Icc a bE ⊆ r '' Icc a b := by
  have hmShift : MonotoneOn (fun v => r v-v/4) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (hr.sub (continuous_id.div_const 4).continuousOn)
      (f' := fun v => derivWithin (fun x => r x-x/4) (Icc a b) v)
    · intro v hv
      rw [interior_Icc] at hv
      obtain ⟨p,_,d⟩ := hSlope v hv
      have hd : HasDerivWithinAt (fun x => r x-x/4) (p-1/4) (Icc a b) v :=
        d.sub (((hasDerivAt_id v).div_const 4).hasDerivWithinAt (s := Icc a b))
      rw [hd.derivWithin (uniqueDiffOn_Icc (hv.1.trans hv.2) v ⟨hv.1.le,hv.2.le⟩)]
      exact hd.mono interior_subset
    · intro v hv
      rw [interior_Icc] at hv
      obtain ⟨p,hp,d⟩ := hSlope v hv
      have hd : HasDerivWithinAt (fun x => r x-x/4) (p-1/4) (Icc a b) v :=
        d.sub (((hasDerivAt_id v).div_const 4).hasDerivWithinAt (s := Icc a b))
      rw [hd.derivWithin (uniqueDiffOn_Icc (hv.1.trans hv.2) v ⟨hv.1.le,hv.2.le⟩)]
      linarith only [hp]
  have hTop : rE bE ≤ r b := by
    have H := hmShift ⟨ha,hb⟩ ⟨ha.trans hb,le_rfl⟩ hb
    change r bE-bE/4 ≤ r b-b/4 at H
    linarith only [H,le_abs_self (rE bE-r bE),hShift]
  rw [hE.image_Icc_of_monotoneOn ha hmE,hr.image_Icc_of_monotoneOn (ha.trans hb) hm]
  exact Icc_subset_Icc hc.le hTop

/-- RR-63-F, I-m: a fixed full background cone controls the
same-radius error even when the background comparison radius
lies beyond the image of the smaller null-coordinate segment. -/
theorem rr63F_equalRadiusFromProfiles
    {r rE f fE : ℝ → ℝ} {a bE ra rb eps M C R : ℝ}
    (hJ : ra < rb) (hF : ContDiffOn ℝ 3 f (Icc ra rb))
    (hM0 : 0 ≤ M) (hM : ∀ k ≤ 3, ∀ x ∈ Icc ra rb,
      |iteratedDerivWithin k f (Icc ra rb) x| ≤ M)
    (he : eps ∈ Icc (0:ℝ) 1)
    (hcover : rE '' Icc a bE ⊆ Icc ra rb)
    (hB : ∀ v ∈ Icc a bE, r v ∈ Icc ra rb)
    (hR : ∀ v ∈ Icc a bE, |rE v-r v| ≤ R*eps)
    (hPaired : ∀ v ∈ Icc a bE, ∀ i ≤ 2,
      |iteratedDerivWithin i fE (rE '' Icc a bE) (rE v)-
        (1-eps)*iteratedDerivWithin i f (Icc ra rb) (r v)| ≤ C*eps) :
    ∀ x ∈ rE '' Icc a bE, ∀ i ≤ 2,
      |iteratedDerivWithin i fE (rE '' Icc a bE) x-
        iteratedDerivWithin i f (Icc ra rb) x| ≤ (C+M*R+M)*eps := by
  intro x hx i hi
  obtain ⟨v,hv,rfl⟩ := hx
  exact Rrx294.regionIIEpsilonPart2_commonRadiusC2 hJ (hcover (mem_image_of_mem _ hv))
    (hB v hv) hF hM hM0 he.1 he.2 (hR v hv) (hPaired v hv) i hi

/-- RR-63-F, I-m: physical background fields with the same
source values have the same inverse-chart profile on the full image.
This identifies the fixed background as the epsilon family varies. -/
theorem rr63F_fixedBackgroundProfile
    {D : Set (ℝ × ℝ)} {r r' phi phi' : ℝ × ℝ → ℝ}
    (hr : EqOn r r' D) (hf : EqOn phi phi' D)
    (hi : InjOn (Gt36.bondiMap r) D) :
    let chart := Gt36.bondiMap r
    let chart' := Gt36.bondiMap r'
    let B := chart '' D
    let B' := chart' '' D
    let F := fun q => phi (Function.invFunOn chart D q)
    let F' := fun q => phi' (Function.invFunOn chart' D q)
    B = B' ∧ EqOn F F' B := by
  intro chart chart' B B' F F'
  have hEq : EqOn chart chart' D := fun q hq => congrArg (fun x => (q.1,x)) (hr hq)
  have hi' : InjOn chart' D := by
    intro x hx y hy h
    exact hi hx hy ((hEq hx).trans (h.trans (hEq hy).symm))
  refine ⟨hEq.image_eq,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  change phi (Function.invFunOn chart D (chart q)) =
    phi' (Function.invFunOn chart' D (chart q))
  rw [hi.leftInvOn_invFunOn hq,hf hq,hEq hq,hi'.leftInvOn_invFunOn hq]

end CriticalCollapse.RrChainB
