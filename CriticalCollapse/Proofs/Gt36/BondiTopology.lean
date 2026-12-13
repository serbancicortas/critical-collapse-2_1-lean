module

public import CriticalCollapse.Proofs.Gt36.BondiInverse
public import CriticalCollapse.Model.DomainOfDependence

@[expose] public section

namespace CriticalCollapse.Gt36

open Set Filter Topology

/-- Graph node GT-36, strict radial monotonicity: the positive frozen outgoing derivative makes every interval
vertical section strictly increasing in area radius. -/
theorem gt36_slice_strictMono {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : DifferentiableOn ℝ r D) (hv : ∀ p ∈ D, 0 < partialV D r p)
    (u : ℝ) : StrictMonoOn (fun v => r (u, v)) {v : ℝ | (u, v) ∈ D} := by
  apply strictMonoOn_of_deriv_pos (hsections u).convex
  · intro t ht
    exact ((hr (u, t) ht).continuousWithinAt).comp
      ((continuous_const.prodMk continuous_id).continuousWithinAt) (fun _ h => h)
  · intro t ht
    have hpoint : (u, t) ∈ D := (show t ∈ {v : ℝ | (u, v) ∈ D} from interior_subset ht)
    have hmem : {v : ℝ | (u, v) ∈ D} ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
    have hd := (hr (u, t) hpoint).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt
      (fun s hs => hs)
    change HasDerivWithinAt (fun s => r (u, s)) (partialV D r (u, t))
      {v : ℝ | (u, v) ∈ D} t at hd
    rw [(hd.hasDerivAt hmem).deriv]
    exact hv (u, t) hpoint

/-- Graph node GT-36, topology of the one-sided inverse
: the Bondi inverse is continuous on the
whole image of a relatively open triangular region with interval vertical
sections. The diagonal lower bound and finite upper edge handle the
one-sided boundary; interior points are trapped between nearby radial
levels. No compactness or inverse-continuity assumption is added. -/
theorem gt36_inverse_continuous {R : ℝ} {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ domainOfDependence R)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : DifferentiableOn ℝ r D) (hv : ∀ p ∈ D, 0 < partialV D r p) :
    ContinuousOn (Function.invFunOn (bondiMap r) D) (bondiMap r '' D) := by
  classical
  let B := bondiMap r
  let g := Function.invFunOn B D
  let T := B '' D
  obtain ⟨U, hU, hEq⟩ := hrel
  have hsub : D ⊆ domainOfDependence R := by rw [hEq]; exact inter_subset_right
  have hinj := gt36_injOn hsections hr hv
  have hmap : MapsTo g T D := (surjOn_image B D).mapsTo_invFunOn
  have hright : RightInvOn g B T := (surjOn_image B D).rightInvOn_invFunOn
  have hleft : LeftInvOn g B D := hinj.leftInvOn_invFunOn
  have hmono := gt36_slice_strictMono hsections hr hv
  rintro y ⟨p, hp, rfl⟩
  change ContinuousWithinAt g T (B p)
  rw [ContinuousWithinAt]
  rw [hleft hp]
  let l := 𝓝[T] (B p)
  have hmem : ∀ᶠ y in l, y ∈ T := eventually_mem_nhdsWithin
  have hfst : ∀ᶠ y in l, (g y).1 = y.1 := by
    filter_upwards [hmem] with y hy
    have hh := congrArg Prod.fst (hright hy)
    exact hh
  have hsnd : ∀ᶠ y in l, r (g y) = y.2 := by
    filter_upwards [hmem] with y hy
    have hh := congrArg Prod.snd (hright hy)
    exact hh
  have hu : Tendsto (fun y => (g y).1) l (𝓝 p.1) := by
    have hh : Tendsto (fun y : ℝ × ℝ => y.1) l (𝓝 p.1) :=
      (continuous_fst.tendsto (B p)).mono_left nhdsWithin_le_nhds
    apply hh.congr'
    filter_upwards [hfst] with y hy using hy.symm
  have htarg : Tendsto (fun y : ℝ × ℝ => y.2) l (𝓝 (r p)) :=
    (continuous_snd.tendsto (B p)).mono_left nhdsWithin_le_nhds
  have hpU : p ∈ U := by rw [hEq] at hp; exact hp.1
  have hpT := hsub hp
  have hlevels (w : ℝ) (hwU : (p.1, w) ∈ U) (hwlo : p.1 < w) (hwhi : w ≤ 2 * R) :
      (p.1, w) ∈ D ∧ (∀ᶠ y in l, ((g y).1, w) ∈ D) ∧
      Tendsto (fun y => r ((g y).1, w)) l (𝓝 (r (p.1, w))) := by
    have hwD : (p.1, w) ∈ D := by
      rw [hEq]
      exact ⟨hwU, hpT.1, hwlo.le, hwhi⟩
    have hpair : Tendsto (fun y => ((g y).1, w)) l (𝓝 (p.1, w)) :=
      hu.prodMk_nhds tendsto_const_nhds
    have hevU : ∀ᶠ y in l, ((g y).1, w) ∈ U := hpair.eventually (hU.mem_nhds hwU)
    have hevlo := (tendsto_order.mp hu).2 w hwlo
    have hevD : ∀ᶠ y in l, ((g y).1, w) ∈ D := by
      filter_upwards [hmem, hevU, hevlo] with y hy hyU hylo
      rw [hEq]
      exact ⟨hyU, (hsub (hmap hy)).1, hylo.le, hwhi⟩
    exact ⟨hwD, hevD, (hr _ hwD).continuousWithinAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hpair, hevD⟩)⟩
  have hvlim : Tendsto (fun y => (g y).2) l (𝓝 p.2) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      by_cases hcu : c < p.1
      · filter_upwards [hmem, (tendsto_order.mp hu).1 c hcu] with y hy hcy
        exact hcy.trans_le (hsub (hmap hy)).2.1
      have hopen : {w : ℝ | (p.1, w) ∈ U} ∈ 𝓝 p.2 :=
        (hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hpU
      obtain ⟨a, b, hpab, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hopen
      obtain ⟨w, hwlo, hwp⟩ := exists_between (max_lt hpab.1 hc)
      have hwU : (p.1, w) ∈ U := habU ⟨(le_max_left a c).trans_lt hwlo, hwp.trans hpab.2⟩
      have hwc : c < w := (le_max_right a c).trans_lt hwlo
      have hwu : p.1 < w := (le_of_not_gt hcu).trans_lt hwc
      obtain ⟨hwD, hevmem, hlim⟩ := hlevels w hwU hwu (hwp.le.trans hpT.2.2)
      have hlt : r (p.1, w) < r p := hmono p.1 hwD hp hwp
      filter_upwards [hmem, hevmem, hlim.eventually_lt htarg hlt, hsnd] with y hy hyw hylt hys
      rw [← hys] at hylt
      have hwv : w < (g y).2 := (hmono (g y).1).lt_iff_lt hyw (hmap hy) |>.mp hylt
      exact hwc.trans hwv
    · intro c hc
      by_cases hpmax : p.2 = 2 * R
      · filter_upwards [hmem] with y hy
        exact (hsub (hmap hy)).2.2.trans_lt (by simpa only [← hpmax] using hc)
      have hpmaxlt : p.2 < 2 * R := lt_of_le_of_ne hpT.2.2 hpmax
      have hopen : {w : ℝ | (p.1, w) ∈ U} ∈ 𝓝 p.2 :=
        (hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hpU
      obtain ⟨a, b, hpab, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hopen
      obtain ⟨w, hpw, hwupper⟩ := exists_between (lt_min hpab.2 (lt_min hc hpmaxlt))
      have hwU : (p.1, w) ∈ U := habU ⟨hpab.1.trans hpw, hwupper.trans_le (min_le_left _ _)⟩
      have hwc : w < c := hwupper.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hwmax : w ≤ 2 * R := (hwupper.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
      obtain ⟨hwD, hevmem, hlim⟩ := hlevels w hwU (hpT.2.1.trans_lt hpw) hwmax
      have hlt : r p < r (p.1, w) := hmono p.1 hp hwD hpw
      filter_upwards [hmem, hevmem, htarg.eventually_lt hlim hlt, hsnd] with y hy hyw hylt hys
      rw [← hys] at hylt
      have hvw : (g y).2 < w := (hmono (g y).1).lt_iff_lt (hmap hy) hyw |>.mp hylt
      exact hvw.trans hwc
  exact hu.prodMk_nhds hvlim

end CriticalCollapse.Gt36
