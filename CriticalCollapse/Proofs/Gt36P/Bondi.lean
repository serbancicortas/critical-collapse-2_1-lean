module

public import Mathlib
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Model.IsDevelopment
public import CriticalCollapse.Proofs.BpMon4.RadiusWave

@[expose] public section

namespace CriticalCollapse.Gt36P.Chart

open CriticalCollapse.Gt36 Set Filter Topology Calc


/- Reused from, Gt36/InverseWithin.lean. -/

open Set Filter Topology

/-- Graph node GT-36, one-sided inverse bootstrap: a continuous inverse on the image of a unique-differentiable
set inherits every finite order of the forward map when its within-domain
differential is invertible. No open-set extension at boundary points is used. -/
theorem gt36_inverse_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} {f : E → F} {g : F → E} {m : ℕ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ (m + 1 : ℕ) f D)
    (e : E → E ≃L[ℝ] F)
    (he : ∀ x ∈ D, HasFDerivWithinAt f (e x : E →L[ℝ] F) D x)
    (hg : ContinuousOn g (f '' D)) (hmap : MapsTo g (f '' D) D)
    (hright : RightInvOn g f (f '' D)) : ContDiffOn ℝ (m + 1 : ℕ) g (f '' D) := by
  let T := f '' D
  have hT : UniqueDiffOn ℝ T := hD.image he (fun x _ => (e x).surjective.denseRange)
  have hdg : ∀ y ∈ T, HasFDerivWithinAt g ((e (g y)).symm : F →L[ℝ] E) T y := by
    intro y hy
    exact HasFDerivWithinAt.of_local_left_inverse
      ((hg y hy).tendsto_nhdsWithin hmap) (he (g y) (hmap hy)) hy
      (eventually_mem_nhdsWithin.mono fun z hz => hright hz)
  have hdereq : EqOn (fderivWithin ℝ g T)
      (fun y => ContinuousLinearMap.inverse (fderivWithin ℝ f D (g y))) T := by
    intro y hy
    change fderivWithin ℝ g T y = ContinuousLinearMap.inverse (fderivWithin ℝ f D (g y))
    rw [(hdg y hy).fderivWithin (hT y hy),
      (he (g y) (hmap hy)).fderivWithin (hD _ (hmap hy)),
      ContinuousLinearMap.inverse_equiv]
  have hf' : ContDiffOn ℝ m (fderivWithin ℝ f D) D :=
    hf.fderivWithin hD (by norm_cast)
  have boot : ∀ n : ℕ, n ≤ m + 1 → ContDiffOn ℝ n g T := by
    intro n
    induction n with
    | zero => intro _; simpa using hg
    | succ n ih =>
      intro hn
      have hgₙ := ih (by omega)
      have hcomp : ContDiffOn ℝ n (fun y => fderivWithin ℝ f D (g y)) T :=
        (hf'.of_le (by exact_mod_cast (show n ≤ m by omega))).comp hgₙ hmap
      have hinv : ContDiffOn ℝ n
          (fun y => ContinuousLinearMap.inverse (fderivWithin ℝ f D (g y))) T := by
        intro y hy
        have hi : ContDiffAt ℝ n ContinuousLinearMap.inverse (fderivWithin ℝ f D (g y)) := by
          rw [(he (g y) (hmap hy)).fderivWithin (hD _ (hmap hy))]
          exact contDiffAt_map_inverse (e (g y))
        simpa only [Function.comp_def] using hi.comp_contDiffWithinAt y (hcomp y hy)
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_fderivWithin hT]
      exact ⟨fun y hy => (hdg y hy).differentiableWithinAt, by simp, hinv.congr hdereq⟩
  exact boot (m + 1) le_rfl

/-- Graph node GT-36, compact chart topology:
on a compact piece an injective continuous forward map has a continuous
set-theoretic inverse on its image, including the boundary. -/
theorem gt36_continuousOn_invFunOn {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [T2Space F] [Nonempty E] {D : Set E} {f : E → F}
    (hD : IsCompact D) (hf : ContinuousOn f D) (hinj : InjOn f D) :
    ContinuousOn (Function.invFunOn f D) (f '' D) := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let ff : D → f '' D := fun x => ⟨f x, mem_image_of_mem f x.property⟩
  have hff : Continuous ff := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp hf
  have hsurj : Function.Surjective ff := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hquot := Topology.IsQuotientMap.of_surjective_continuous hsurj hff
  rw [continuousOn_iff_continuous_domRestrict]
  apply hquot.continuous_iff.mpr
  have heq : (f '' D).domRestrict (Function.invFunOn f D) ∘ ff =
      (Subtype.val : D → E) := by
    funext x
    exact hinj.leftInvOn_invFunOn x.property
  rw [heq]
  exact continuous_subtype_val


/- Reused from, Gt36/BondiInverse.lean. -/

open Set Filter Topology

/-- The differential of the Bondi map, and
L.967–968: `(du,dv) ↦ (du, r_u du + r_v dv)`. -/
def bondiDifferential (a b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Inverse differential from the two conversion formulas,
. -/
noncomputable def bondiInverseDifferential (a b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((1 / b) • ContinuousLinearMap.snd ℝ ℝ ℝ -
      (a / b) • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Graph node GT-36: the triangular
Bondi differential is a continuous linear equivalence whenever r_v is
nonzero. This is the differential-level inverse statement at the boundary. -/
noncomputable def bondiDifferentialEquiv (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (bondiDifferential a b) (bondiInverseDifferential a b)
    (by
      intro p
      apply Prod.ext
      · rfl
      · simp [bondiDifferential, bondiInverseDifferential]
        field_simp
        ring)
    (by
      intro p
      apply Prod.ext
      · rfl
      · simp [bondiDifferential, bondiInverseDifferential]
        field_simp
        ring)

/-- Graph node GT-36: positive outgoing
radius derivative makes the Bondi map injective on any region with interval
vertical sections. This is the section geometry of centre triangles and
past development domains. -/
theorem gt36_injOn {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : DifferentiableOn ℝ r D) (hv : ∀ p ∈ D, 0 < partialV D r p) :
    InjOn (bondiMap r) D := by
  rintro ⟨u, v⟩ hp ⟨u', w⟩ hq heq
  change (u, r (u, v)) = (u', r (u', w)) at heq
  have hu := congrArg Prod.fst heq
  dsimp at hu
  subst u'
  have hrpq := congrArg Prod.snd heq
  change r (u, v) = r (u, w) at hrpq
  have hmono : StrictMonoOn (fun v => r (u, v)) {v : ℝ | (u, v) ∈ D} := by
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
  exact Prod.ext rfl (hmono.injOn hp hq hrpq)

/-- Graph node GT-36, compact-region chart construction
. On a compact unique-differentiable region
with interval vertical sections and r_v>0, the Bondi map is a C^(k+1)
diffeomorphism onto its image, using the actual one-sided inverse.
Compactness is local chart geometry, not a premise of the full GT-36 node. -/
theorem gt36_compact_chart {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {k : ℕ}
    (hD : UniqueDiffOn ℝ D) (hcompact : IsCompact D)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) r D)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    BijOn B D (B '' D) ∧ LeftInvOn Bi B D ∧ RightInvOn Bi B (B '' D) ∧
    ContDiffOn ℝ (k + 1 : ℕ) B D ∧
    ContDiffOn ℝ (k + 1 : ℕ) Bi (B '' D) := by
  classical
  let B := bondiMap r
  let Bi := Function.invFunOn B D
  have hdr : DifferentiableOn ℝ r D := hr.differentiableOn (by exact_mod_cast (show k + 1 ≠ 0 by omega))
  have hB : ContDiffOn ℝ (k + 1 : ℕ) B D := contDiffOn_fst.prodMk hr
  have hinj : InjOn B D := gt36_injOn hsections hdr hv
  have hsurj : SurjOn B D (B '' D) := surjOn_image B D
  have hmap := hsurj.mapsTo_invFunOn
  have hright := hsurj.rightInvOn_invFunOn
  let e : (ℝ × ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun p =>
    if h : partialV D r p ≠ 0 then
      bondiDifferentialEquiv (partialU D r p) (partialV D r p) h
    else ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have he : ∀ p ∈ D, HasFDerivWithinAt B (e p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) D p := by
    intro p hp
    have hvne := (hv p hp).ne'
    dsimp [e]
    rw [dite_eq_left hvne]
    change HasFDerivWithinAt B (bondiDifferential (partialU D r p) (partialV D r p)) D p
    have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
      (hdr p hp).hasFDerivWithinAt
    change HasFDerivWithinAt B ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (fderivWithin ℝ r D p)) D p at hd
    rw [Calc.fderivWithin_eq_partials] at hd
    exact hd
  refine ⟨⟨fun x hx => mem_image_of_mem B hx, hinj, hsurj⟩,
    hinj.leftInvOn_invFunOn, hright, hB, ?_⟩
  exact gt36_inverse_contDiffOn hD hB e he
    (gt36_continuousOn_invFunOn hcompact hB.continuousOn hinj) hmap hright


/- Reused from, Gt36/BondiTopology.lean. -/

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


/- Reused from, Gt36/Region.lean. -/

open Set

/-- Graph node GT-36, full one-sided chart on a model region
: compactness is unnecessary for the
C^(k+1) Bondi map and inverse on the entire region. Relative openness
and interval sections specify the region's geometry explicitly. -/
theorem gt36_region_chart {R : ℝ} {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {k : ℕ}
    (hD : UniqueDiffOn ℝ D)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ domainOfDependence R)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) r D)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    BijOn B D (B '' D) ∧ LeftInvOn Bi B D ∧ RightInvOn Bi B (B '' D) ∧
    ContDiffOn ℝ (k + 1 : ℕ) B D ∧ ContDiffOn ℝ (k + 1 : ℕ) Bi (B '' D) := by
  classical
  let B := bondiMap r
  let Bi := Function.invFunOn B D
  have hdr : DifferentiableOn ℝ r D := hr.differentiableOn
    (by exact_mod_cast (show k + 1 ≠ 0 by omega))
  have hB : ContDiffOn ℝ (k + 1 : ℕ) B D := contDiffOn_fst.prodMk hr
  have hinj : InjOn B D := gt36_injOn hsections hdr hv
  have hsurj : SurjOn B D (B '' D) := surjOn_image B D
  have hmap := hsurj.mapsTo_invFunOn
  have hright := hsurj.rightInvOn_invFunOn
  let e : (ℝ × ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun p =>
    if h : partialV D r p ≠ 0 then
      bondiDifferentialEquiv (partialU D r p) (partialV D r p) h
    else ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have he : ∀ p ∈ D, HasFDerivWithinAt B (e p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) D p := by
    intro p hp
    have hvne := (hv p hp).ne'
    dsimp [e]
    rw [dite_eq_left hvne]
    change HasFDerivWithinAt B (bondiDifferential (partialU D r p) (partialV D r p)) D p
    have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
      (hdr p hp).hasFDerivWithinAt
    change HasFDerivWithinAt B ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (fderivWithin ℝ r D p)) D p at hd
    rw [Calc.fderivWithin_eq_partials] at hd
    exact hd
  exact ⟨⟨fun x hx => mem_image_of_mem B hx, hinj, hsurj⟩,
    hinj.leftInvOn_invFunOn, hright, hB,
    gt36_inverse_contDiffOn hD hB e he (gt36_inverse_continuous hrel hsections hdr hv) hmap hright⟩

/-- Graph node GT-36, Bondi fields on the whole model region
: the frozen solution supplies classical
C^k Bondi fields on the full image of the C^(k+1) chart, up to its boundary. -/
theorem gt36_region_bondi {k : ℕ} {Λ R : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ domainOfDependence R)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    BijOn B D (B '' D) ∧ LeftInvOn Bi B D ∧ RightInvOn Bi B (B '' D) ∧
    ContDiffOn ℝ (k + 1 : ℕ) B D ∧ ContDiffOn ℝ (k + 1 : ℕ) Bi (B '' D) ∧
    ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' D) ∧
    ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' D) ∧
    ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' D) := by
  let B := bondiMap r
  let Bi := Function.invFunOn B D
  obtain ⟨hbij, hleft, hright, hB, hBi⟩ := gt36_region_chart hsol.2.1 hrel hsections hsol.2.2.2.1 hv
  have hmap : MapsTo Bi (B '' D) D := (surjOn_image B D).mapsTo_invFunOn
  have hBik : ContDiffOn ℝ k Bi (B '' D) := hBi.of_le (by exact_mod_cast Nat.le_succ k)
  have hfields := gt36_forward_regularity hsol hv
  exact ⟨hbij, hleft, hright, hB, hBi, hfields.2.1.comp hBik hmap,
    hfields.2.2.1.comp hBik hmap, hfields.2.2.2.comp hBik hmap⟩


/- Reused from, Gt36/RegionEquivalence.lean. -/

open Set Calc

/-- Graph node GT-36, regularity equivalence on the full model Bondi region
( and L.969). For a C^(k+1) radius with r_v>0,
classical C^k regularity of the double-null lapse and scalar is equivalent
to classical C^k regularity of gamma, gammabar and scalar in Bondi
coordinates, up to the closed boundary. The extra radius order is exactly
the chart order, and is shared by both sides of this equivalence. -/
theorem gt36_region_regularity_iff {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {k : ℕ} {R : ℝ}
    (hD : UniqueDiffOn ℝ D)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ domainOfDependence R)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) r D)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    (ContDiffOn ℝ k Ω2 D ∧ ContDiffOn ℝ k φ D) ↔
      (ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' D) ∧
       ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' D) ∧
       ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' D)) := by
  let B := bondiMap r
  let Bi := Function.invFunOn B D
  obtain ⟨hbij, hleft, _, hB, hBi⟩ := gt36_region_chart hD hrel hsections hr hv
  change LeftInvOn Bi B D at hleft
  have hmap : MapsTo Bi (B '' D) D := (surjOn_image B D).mapsTo_invFunOn
  have hBk : ContDiffOn ℝ k B D := hB.of_le (by exact_mod_cast Nat.le_succ k)
  have hBik : ContDiffOn ℝ k Bi (B '' D) := hBi.of_le (by exact_mod_cast Nat.le_succ k)
  have hrv : ContDiffOn ℝ k (partialV D r) D := contDiffOn_partialV hD hr
  have hru : ContDiffOn ℝ k (partialU D r) D := contDiffOn_partialU hD hr
  constructor
  · rintro ⟨hΩ, hφ⟩
    have hγ : ContDiffOn ℝ k (bondiGamma D Ω2 r) D :=
      hΩ.div hrv (fun p hp => (hv p hp).ne')
    have hb : ContDiffOn ℝ k (bondiGammabar D r) D := contDiffOn_const.mul hru
    exact ⟨hγ.comp hBik hmap, hb.comp hBik hmap, hφ.comp hBik hmap⟩
  · rintro ⟨hγ, _, hφ⟩
    have hγpull := hγ.comp hBk hbij.mapsTo
    have hφpull := hφ.comp hBk hbij.mapsTo
    refine ⟨(hγpull.mul hrv).congr ?_, hφpull.congr ?_⟩
    · intro p hp
      change Ω2 p = bondiGamma D Ω2 r (Bi (B p)) * partialV D r p
      rw [hleft hp]
      unfold bondiGamma
      rw [div_mul_cancel₀ _ (hv p hp).ne']
    · intro p hp
      change φ p = φ (Bi (B p))
      rw [hleft hp]


/- Reused from, Gt36/PositiveRegion.lean. -/

open Set Filter Topology Calc

/-- The region in GT-36, with r_v>0 measured
using the original frozen double-null domain. -/
noncomputable def positiveBondiRegion (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ D ∧ 0 < partialV D r p}

/-- Graph node GT-36, domain geometry ( and
L.958): every development has interval vertical sections, by pastness. -/
theorem gt36_development_sections {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ) (u : ℝ) :
    ({v : ℝ | (u, v) ∈ D}).OrdConnected := by
  constructor
  intro v hv w hw t ht
  have hvT := hdev.2.1 hv
  have hwT := hdev.2.1 hw
  exact hdev.2.2.2.1 (u, w) hw (u, t) ⟨hvT.1, hvT.2.1.trans ht.1, ht.2.trans hwT.2.2⟩
    le_rfl ht.2

/-- Graph node GT-36, relative openness of the positive Bondi region
: it is an open relative subregion of the
original domain, because r_v is continuous. The same representation
also supplies unique within-domain derivatives. -/
theorem gt36_positiveRegion_relOpen {k : ℕ} {Λ R : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ domainOfDependence R) :
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧ positiveBondiRegion D r = U ∩ domainOfDependence R) ∧
    UniqueDiffOn ℝ (positiveBondiRegion D r) := by
  have hrv := (contDiffOn_partialV hsol.2.1 hsol.2.2.2.1).continuousOn
  obtain ⟨V, hV, heqV⟩ := continuousOn_iff'.mp hrv (Ioi 0) isOpen_Ioi
  have hE : positiveBondiRegion D r = D ∩ V := by
    ext p
    have hh := Set.ext_iff.mp heqV p
    simpa only [positiveBondiRegion, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, and_comm] using hh
  refine ⟨?_, hE ▸ hsol.2.1.inter hV⟩
  obtain ⟨U, hU, hEq⟩ := hrel
  refine ⟨U ∩ V, hU.inter hV, ?_⟩
  rw [hE, hEq]
  ext p
  simp only [mem_inter_iff]
  tauto

/-- Graph node GT-36, Raychaudhuri geometry of the positive region
(frozen Ray-v equation): along each development
section, Omega^-2 r_v is nonincreasing. Its positive superlevel set,
and hence r_v>0, is an interval. No sign of Lambda is needed. -/
theorem gt36_positiveRegion_sections {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ) (u : ℝ) :
    ({v : ℝ | (u, v) ∈ positiveBondiRegion D r}).OrdConnected := by
  let F : ℝ × ℝ → ℝ := fun p => (Ω2 p)⁻¹ * partialV D r p
  have hsol := hdev.2.2.2.2.2.1
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hsol.2.2.1.of_le
    (by exact_mod_cast (show 1 ≤ k by have := hsol.1; omega))
  have hrv1 : ContDiffOn ℝ 1 (partialV D r) D :=
    (contDiffOn_partialV hsol.2.1 hsol.2.2.2.1).of_le
      (by exact_mod_cast (show 1 ≤ k by have := hsol.1; omega))
  have hF : ContDiffOn ℝ 1 F D :=
    (hΩ1.inv (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')).mul hrv1
  have hanti : AntitoneOn (fun v => F (u, v)) {v : ℝ | (u, v) ∈ D} := by
    apply antitoneOn_of_deriv_nonpos (gt36_development_sections hdev u).convex
      (hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ht))
    · intro v hv
      have hp : (u, v) ∈ D := (show v ∈ {v : ℝ | (u, v) ∈ D} from interior_subset hv)
      exact ((hF.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt v
        ((hasDerivAt_const v u).prodMk (hasDerivAt_id v)).hasDerivWithinAt (fun _ ht => ht)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hv) |>.differentiableAt.differentiableWithinAt
    · intro v hv
      have hp : (u, v) ∈ D := (show v ∈ {v : ℝ | (u, v) ∈ D} from interior_subset hv)
      have hd := (hF.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt v
        ((hasDerivAt_const v u).prodMk (hasDerivAt_id v)).hasDerivWithinAt (fun _ ht => ht)
      change HasDerivWithinAt (fun v => F (u, v)) (partialV D F (u, v)) {v | (u, v) ∈ D} v at hd
      change deriv (fun v => F (u, v)) v ≤ 0
      rw [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp hv)).deriv]
      have he := (hsol.2.2.2.2.2.2 (u, v) hp).2.2.2.2
      change partialV D F (u, v) = -((Ω2 (u, v))⁻¹ * r (u, v) * partialV D φ (u, v) ^ 2) at he
      rw [he]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg
        (inv_nonneg.mpr (hsol.2.2.2.2.2.1 _ hp).le) (hdev.2.2.2.2.2.2.1 _ hp).1) (sq_nonneg _))
  constructor
  intro v hv w hw t ht
  have htD := (gt36_development_sections hdev u).out hv.1 hw.1 ht
  refine ⟨htD, ?_⟩
  have hwpos : 0 < F (u, w) := mul_pos (inv_pos.mpr (hsol.2.2.2.2.2.1 _ hw.1)) hw.2
  have htpos : 0 < F (u, t) := hwpos.trans_le (hanti htD hw.1 ht.2)
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr (hsol.2.2.2.2.2.1 _ htD))).mp htpos

/-- Graph node GT-36, restriction to the precise r_v>0 region
: the frozen solution restricts to this region
and its canonical outgoing derivative is positive there. This discharges
both region-regularity and derivative-identification obligations. -/
theorem gt36_positiveRegion_solution {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ) :
    IsDoubleNullSolution k Λ (positiveBondiRegion D r) Ω2 r φ ∧
    (∀ p ∈ positiveBondiRegion D r, 0 < partialV (positiveBondiRegion D r) r p) := by
  have hsol := hdev.2.2.2.2.2.1
  have hEU := (gt36_positiveRegion_relOpen hsol hdev.2.2.1).2
  have hsub : positiveBondiRegion D r ⊆ D := fun _ hp => hp.1
  refine ⟨Model2.isDoubleNullSolution_mono hsol hsub hEU, ?_⟩
  intro p hp
  rw [Model2.partialV_subset hsub hEU hp
    (hsol.2.2.2.1.differentiableOn (by exact_mod_cast (show k + 1 ≠ 0 by omega)) p hp.1)]
  exact hp.2


/- Reused from, Gt36/BondiMetric.lean. -/

open Set

/-- The Bondi metric coefficient nu reconstructed from positive gamma and
gammabar (arXiv v1 L.925–929): the logarithmic
solution of gamma=2 exp(nu+lambda), gammabar=exp(nu-lambda). -/
noncomputable def bondiNu (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  (Real.log (bondiGamma D Ω2 r p / 2) + Real.log (bondiGammabar D r p)) / 2

/-- The Bondi metric coefficient lambda, from the same two metric relations
(arXiv v1 L.925–929). -/
noncomputable def bondiLambda (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  (Real.log (bondiGamma D Ω2 r p / 2) - Real.log (bondiGammabar D r p)) / 2

/-- Graph node GT-36, metric identities:
positive gamma and gammabar determine real metric coefficients nu and
lambda satisfying both source identities exactly. -/
theorem gt36_metric_relations {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hg : 0 < bondiGamma D Ω2 r p) (hb : 0 < bondiGammabar D r p) :
    bondiGamma D Ω2 r p = 2 * Real.exp (bondiNu D Ω2 r p + bondiLambda D Ω2 r p) ∧
    bondiGammabar D r p = Real.exp (bondiNu D Ω2 r p - bondiLambda D Ω2 r p) := by
  have hp : bondiNu D Ω2 r p + bondiLambda D Ω2 r p =
      Real.log (bondiGamma D Ω2 r p / 2) := by unfold bondiNu bondiLambda; ring
  have hm : bondiNu D Ω2 r p - bondiLambda D Ω2 r p =
      Real.log (bondiGammabar D r p) := by unfold bondiNu bondiLambda; ring
  rw [hp, hm, Real.exp_log (by positivity), Real.exp_log hb]
  constructor <;> ring

/-- Graph node GT-36, centre gauge equivalences (arXiv v1 L.936): nu=0 iff gammabar=1 iff r_u=-1/2. Positivity and the
centre metric identity are derived from the landed regular-centre theorem. -/
theorem gt36_nu_zero_iff {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : BPIds2.RegularCentre Λ D Ω2 r φ) {t : ℝ} (ht : (t, t) ∈ D) :
    (bondiNu D Ω2 r (t, t) = 0 ↔ bondiGammabar D r (t, t) = 1) ∧
    (bondiGammabar D r (t, t) = 1 ↔ partialU D r (t, t) = -1 / 2) := by
  have hc := gt36_centre_normalization h ht
  have ha := BPIds2.gt04_centre_firstOrder h ht
  have hb : 0 < bondiGammabar D r (t, t) := by
    unfold bondiGammabar
    rw [ha.1]
    linarith [ha.2.1]
  have hnu : bondiNu D Ω2 r (t, t) = Real.log (bondiGammabar D r (t, t)) := by
    unfold bondiNu
    rw [hc.1]
    ring_nf
  refine ⟨?_, hc.2⟩
  rw [hnu]
  constructor
  · intro hzero
    have he := Real.exp_log hb
    rw [hzero, Real.exp_zero] at he
    exact he.symm
  · intro hone
    rw [hone, Real.log_one]

/-- Graph node GT-36, metric coefficient
regularity and the exponential identities on a development's Bondi region.
The sign of r_u is supplied by landed GT-08, not assumed. -/
theorem gt36_development_metric {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    ContDiffOn ℝ k (bondiNu D Ω2 r) D ∧
    ContDiffOn ℝ k (bondiLambda D Ω2 r) D ∧
    ∀ p ∈ D,
      bondiGamma D Ω2 r p = 2 * Real.exp (bondiNu D Ω2 r p + bondiLambda D Ω2 r p) ∧
      bondiGammabar D r p = Real.exp (bondiNu D Ω2 r p - bondiLambda D Ω2 r p) := by
  have hsol := hdev.2.2.2.2.2.1
  have hreg := gt36_forward_regularity hsol hv
  have hg : ∀ p ∈ D, 0 < bondiGamma D Ω2 r p :=
    fun p hp => div_pos (hsol.2.2.2.2.2.1 p hp) (hv p hp)
  have hb : ∀ p ∈ D, 0 < bondiGammabar D r p := by
    intro p hp
    exact mul_pos_of_neg_of_neg (by norm_num) (BpMon4.gt08_duRadiusNegative hdev hΛ hp)
  have hlg : ContDiffOn ℝ k (fun p => Real.log (bondiGamma D Ω2 r p / 2)) D :=
    (hreg.2.1.div contDiffOn_const (by intro p hp; norm_num)).log
      (fun p hp => (div_pos (hg p hp) (by norm_num)).ne')
  have hlb := hreg.2.2.1.log (fun p hp => (hb p hp).ne')
  exact ⟨(hlg.add hlb).div contDiffOn_const (by intro p hp; norm_num),
    (hlg.sub hlb).div contDiffOn_const (by intro p hp; norm_num),
    fun p hp => gt36_metric_relations (hg p hp) (hb p hp)⟩


/- Reused from, Gt36b/DevelopmentBondi.lean. -/

open Gt36

open Set

/-- Graph node GT-36, development specialization of the complete chart
and field-regularity conclusions: on the
precise r_v>0 region of a frozen development, the Bondi map and its inverse
are C^(k+1), and all three Bondi fields are C^k on the entire image.
All region geometry is proved, rather than supplied as an extra premise. -/
theorem gt36_development_bondi {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ) :
    let E := positiveBondiRegion D r
    let B := bondiMap r
    let Bi := Function.invFunOn B E
    BijOn B E (B '' E) ∧ LeftInvOn Bi B E ∧ RightInvOn Bi B (B '' E) ∧
    ContDiffOn ℝ (k + 1 : ℕ) B E ∧ ContDiffOn ℝ (k + 1 : ℕ) Bi (B '' E) ∧
    ContDiffOn ℝ k (fun q => bondiGamma E Ω2 r (Bi q)) (B '' E) ∧
    ContDiffOn ℝ k (fun q => bondiGammabar E r (Bi q)) (B '' E) ∧
    ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' E) := by
  obtain ⟨hsol, hv⟩ := gt36_positiveRegion_solution hdev
  exact gt36_region_bondi hsol
    (gt36_positiveRegion_relOpen hdev.2.2.2.2.2.1 hdev.2.2.1).1
    (gt36_positiveRegion_sections hdev) hv

/-- Graph node GT-36, derivative bridge to the original development
( and L.967–968): the positive-region frozen
radius derivatives agree with the original-domain derivatives everywhere
on the region. Thus the Bondi fields are exactly the source fields. -/
theorem gt36_positiveRegion_derivatives {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ) :
    let E := positiveBondiRegion D r
    ∀ p ∈ E, partialU E r p = partialU D r p ∧ partialV E r p = partialV D r p := by
  have hsol := hdev.2.2.2.2.2.1
  have hEU := (gt36_positiveRegion_relOpen hsol hdev.2.2.1).2
  have hsub : positiveBondiRegion D r ⊆ D := fun _ hp => hp.1
  dsimp only
  intro p hp
  have hd := hsol.2.2.2.1.differentiableOn
    (by exact_mod_cast (show k + 1 ≠ 0 by omega)) p hp.1
  exact ⟨Model2.partialU_subset hsub hEU hp hd, Model2.partialV_subset hsub hEU hp hd⟩

/-- Graph node GT-36, exact zero-radius boundary correspondence
: the centre maps onto, and not merely
into, the zero-radius part of the Bondi image. -/
theorem gt36_positiveRegion_centre_image {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ) :
    let E := positiveBondiRegion D r
    bondiMap r '' (E ∩ centerLine) = (bondiMap r '' E) ∩ {q : ℝ × ℝ | q.2 = 0} := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hc⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hp, (hdev.2.2.2.2.2.2.1 p hp.1).2.mpr hc⟩
  · rintro ⟨⟨p, hp, rfl⟩, hz⟩
    exact ⟨p, ⟨hp, (hdev.2.2.2.2.2.2.1 p hp.1).2.mp hz⟩, rfl⟩

/-- Graph node GT-36, metric and Hawking-mass relations on the precise
positive Bondi region. Negativity of
r_u is derived from landed GT-08 with the standing Lambda<0 assumption. -/
theorem gt36_positiveRegion_metric {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ) (hΛ : Λ < 0) :
    let E := positiveBondiRegion D r
    ∀ p ∈ E,
      (bondiGamma E Ω2 r p = 2 * Real.exp (bondiNu E Ω2 r p + bondiLambda E Ω2 r p)) ∧
      (bondiGammabar E r p = Real.exp (bondiNu E Ω2 r p - bondiLambda E Ω2 r p)) ∧
      hawkingMass Λ E Ω2 r p =
        1 - 2 * bondiGammabar E r p / bondiGamma E Ω2 r p - Λ * r p ^ 2 := by
  dsimp only
  intro p hp
  have he := gt36_positiveRegion_derivatives hdev p hp
  have hΩ := hdev.2.2.2.2.2.1.2.2.2.2.2.1 p hp.1
  have hg : 0 < bondiGamma (positiveBondiRegion D r) Ω2 r p := by
    unfold bondiGamma
    rw [he.2]
    exact div_pos hΩ hp.2
  have hb : 0 < bondiGammabar (positiveBondiRegion D r) r p := by
    unfold bondiGammabar
    rw [he.1]
    exact mul_pos_of_neg_of_neg (by norm_num) (BpMon4.gt08_duRadiusNegative hdev hΛ hp.1)
  exact ⟨(gt36_metric_relations hg hb).1, (gt36_metric_relations hg hb).2,
    gt36_mass_identity hΩ.ne' (by rw [he.2]; exact hp.2.ne')⟩

/-- Graph node GT-36, centre normalization on the positive region
: nu=0 iff gammabar=1 iff r_u=-1/2, with
all partials within the actual Bondi source region. -/
theorem gt36_positiveRegion_normalization {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ) {t : ℝ}
    (ht : (t, t) ∈ positiveBondiRegion D r) :
    let E := positiveBondiRegion D r
    (bondiNu E Ω2 r (t, t) = 0 ↔ bondiGammabar E r (t, t) = 1) ∧
    (bondiGammabar E r (t, t) = 1 ↔ partialU E r (t, t) = -1 / 2) := by
  have hh := gt36_nu_zero_iff (BPIds2.gt04_regularCentre_of_isDevelopment hdev) ht.1
  have he := gt36_positiveRegion_derivatives hdev (t, t) ht
  simpa only [bondiNu, bondiGamma, bondiGammabar, he.1, he.2] using hh

/-- Graph node GT-36, arbitrary subregions of the positive development region
: no convexity, connectedness, compactness or
relative openness of the chosen subregion is required. The ambient positive
region supplies the chart and all derivatives remain within the source domain. -/
theorem gt36_subregion_chart {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ)
    (hS : S ⊆ positiveBondiRegion D r) :
    let B := bondiMap r
    let Bi := Function.invFunOn B S
    BijOn B S (B '' S) ∧ LeftInvOn Bi B S ∧ RightInvOn Bi B (B '' S) ∧
    ContDiffOn ℝ (k + 1 : ℕ) B S ∧ ContDiffOn ℝ (k + 1 : ℕ) Bi (B '' S) ∧
    ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' S) ∧
    ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' S) ∧
    ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' S) := by
  classical
  let E := positiveBondiRegion D r
  let B := bondiMap r
  let g := Function.invFunOn B E
  let f := Function.invFunOn B S
  obtain ⟨hbij, hleft, _, hB, hg, hγ, hb, hφ⟩ := gt36_development_bondi hdev
  have hi : InjOn B S := hbij.injOn.mono hS
  have hf : LeftInvOn f B S := hi.leftInvOn_invFunOn
  have he : EqOn f g (B '' S) := by
    rintro q ⟨p, hp, rfl⟩
    exact (hf hp).trans (hleft (hS hp)).symm
  have hBS : B '' S ⊆ B '' E := image_mono hS
  have hBi : ContDiffOn ℝ (k + 1 : ℕ) f (B '' S) := (hg.mono hBS).congr he
  have hmap : MapsTo g (B '' E) E := (surjOn_image B E).mapsTo_invFunOn
  have hγe : EqOn (fun q => bondiGamma D Ω2 r (f q))
      (fun q => bondiGamma E Ω2 r (g q)) (B '' S) := by
    intro q hq
    dsimp only
    rw [he hq]
    unfold bondiGamma
    rw [(gt36_positiveRegion_derivatives hdev (g q) (hmap (hBS hq))).2]
  have hbe : EqOn (fun q => bondiGammabar D r (f q))
      (fun q => bondiGammabar E r (g q)) (B '' S) := by
    intro q hq
    dsimp only
    rw [he hq]
    unfold bondiGammabar
    rw [(gt36_positiveRegion_derivatives hdev (g q) (hmap (hBS hq))).1]
  exact ⟨⟨fun p hp => mem_image_of_mem B hp, hi, surjOn_image B S⟩, hf,
    (surjOn_image B S).rightInvOn_invFunOn, hB.mono hS, hBi,
    (hγ.mono hBS).congr hγe, (hb.mono hBS).congr hbe,
    (hφ.mono hBS).congr (fun q hq => congrArg φ (he hq))⟩

/-- Graph node GT-36, the regularity equivalence on the entire positive
region of a development. This is an equivalence
for arbitrary candidate lapse/scalar fields with the fixed source radius. -/
theorem gt36_positiveRegion_regularity_iff {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ A F : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ) :
    let E := positiveBondiRegion D r
    let B := bondiMap r
    let Bi := Function.invFunOn B E
    (ContDiffOn ℝ k A E ∧ ContDiffOn ℝ k F E) ↔
      (ContDiffOn ℝ k (fun q => bondiGamma E A r (Bi q)) (B '' E) ∧
       ContDiffOn ℝ k (fun q => bondiGammabar E r (Bi q)) (B '' E) ∧
       ContDiffOn ℝ k (fun q => F (Bi q)) (B '' E)) := by
  obtain ⟨hsol, hv⟩ := gt36_positiveRegion_solution hdev
  exact gt36_region_regularity_iff hsol.2.1
    (gt36_positiveRegion_relOpen hdev.2.2.2.2.2.1 hdev.2.2.1).1
    (gt36_positiveRegion_sections hdev) hsol.2.2.2.1 hv



/-- Graph node GT-36, topology of the one-sided inverse
: the Bondi inverse is continuous on the
whole image of a relatively open strip with a continuous lower edge and
interval vertical sections. This includes translated triangles and rectangles. The diagonal lower bound and finite upper edge handle the
one-sided boundary; interior points are trapped between nearby radial
levels. No compactness or inverse-continuity assumption is added. -/
theorem gt36_strip_inverse_continuous {I : Set ℝ} {lower : ℝ → ℝ} {top : ℝ} {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hlower : Continuous lower)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D = U ∩ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top})
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : DifferentiableOn ℝ r D) (hv : ∀ p ∈ D, 0 < partialV D r p) :
    ContinuousOn (Function.invFunOn (bondiMap r) D) (bondiMap r '' D) := by
  classical
  let B := bondiMap r
  let g := Function.invFunOn B D
  let T := B '' D
  obtain ⟨U, hU, hEq⟩ := hrel
  have hsub : D ⊆ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top} := by rw [hEq]; exact inter_subset_right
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
  have hlevels (w : ℝ) (hwU : (p.1, w) ∈ U) (hwlo : lower p.1 < w) (hwhi : w ≤ top) :
      (p.1, w) ∈ D ∧ (∀ᶠ y in l, ((g y).1, w) ∈ D) ∧
      Tendsto (fun y => r ((g y).1, w)) l (𝓝 (r (p.1, w))) := by
    have hwD : (p.1, w) ∈ D := by
      rw [hEq]
      exact ⟨hwU, hpT.1, hwlo.le, hwhi⟩
    have hpair : Tendsto (fun y => ((g y).1, w)) l (𝓝 (p.1, w)) :=
      hu.prodMk_nhds tendsto_const_nhds
    have hevU : ∀ᶠ y in l, ((g y).1, w) ∈ U := hpair.eventually (hU.mem_nhds hwU)
    have hevlo := (tendsto_order.mp (hlower.tendsto p.1 |>.comp hu)).2 w hwlo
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
      by_cases hcu : c < lower p.1
      · filter_upwards [hmem, (tendsto_order.mp (hlower.tendsto p.1 |>.comp hu)).1 c hcu] with y hy hcy
        exact hcy.trans_le (hsub (hmap hy)).2.1
      have hopen : {w : ℝ | (p.1, w) ∈ U} ∈ 𝓝 p.2 :=
        (hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hpU
      obtain ⟨a, b, hpab, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hopen
      obtain ⟨w, hwlo, hwp⟩ := exists_between (max_lt hpab.1 hc)
      have hwU : (p.1, w) ∈ U := habU ⟨(le_max_left a c).trans_lt hwlo, hwp.trans hpab.2⟩
      have hwc : c < w := (le_max_right a c).trans_lt hwlo
      have hwu : lower p.1 < w := (le_of_not_gt hcu).trans_lt hwc
      obtain ⟨hwD, hevmem, hlim⟩ := hlevels w hwU hwu (hwp.le.trans hpT.2.2)
      have hlt : r (p.1, w) < r p := hmono p.1 hwD hp hwp
      filter_upwards [hmem, hevmem, hlim.eventually_lt htarg hlt, hsnd] with y hy hyw hylt hys
      rw [← hys] at hylt
      have hwv : w < (g y).2 := (hmono (g y).1).lt_iff_lt hyw (hmap hy) |>.mp hylt
      exact hwc.trans hwv
    · intro c hc
      by_cases hpmax : p.2 = top
      · filter_upwards [hmem] with y hy
        exact (hsub (hmap hy)).2.2.trans_lt (by simpa only [← hpmax] using hc)
      have hpmaxlt : p.2 < top := lt_of_le_of_ne hpT.2.2 hpmax
      have hopen : {w : ℝ | (p.1, w) ∈ U} ∈ 𝓝 p.2 :=
        (hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hpU
      obtain ⟨a, b, hpab, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hopen
      obtain ⟨w, hpw, hwupper⟩ := exists_between (lt_min hpab.2 (lt_min hc hpmaxlt))
      have hwU : (p.1, w) ∈ U := habU ⟨hpab.1.trans hpw, hwupper.trans_le (min_le_left _ _)⟩
      have hwc : w < c := hwupper.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hwmax : w ≤ top := (hwupper.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
      obtain ⟨hwD, hevmem, hlim⟩ := hlevels w hwU (hpT.2.1.trans_lt hpw) hwmax
      have hlt : r p < r (p.1, w) := hmono p.1 hp hwD hpw
      filter_upwards [hmem, hevmem, htarg.eventually_lt hlim hlt, hsnd] with y hy hyw hylt hys
      rw [← hys] at hylt
      have hvw : (g y).2 < w := (hmono (g y).1).lt_iff_lt (hmap hy) hyw |>.mp hylt
      exact hvw.trans hwc
  exact hu.prodMk_nhds hvlim




open Set

/-- Graph node GT-36, full one-sided chart on a qualified region
: compactness is unnecessary for the
C^(k+1) Bondi map and inverse on the entire region. Relative openness
and interval sections specify the region's geometry explicitly. -/
theorem gt36_qualified_chart {I : Set ℝ} {lower : ℝ → ℝ} {top : ℝ} {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {k : ℕ}
    (hD : UniqueDiffOn ℝ D)
    (hlower : Continuous lower)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D = U ∩ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top})
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) r D)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    BijOn B D (B '' D) ∧ LeftInvOn Bi B D ∧ RightInvOn Bi B (B '' D) ∧
    ContDiffOn ℝ (k + 1 : ℕ) B D ∧ ContDiffOn ℝ (k + 1 : ℕ) Bi (B '' D) := by
  classical
  let B := bondiMap r
  let Bi := Function.invFunOn B D
  have hdr : DifferentiableOn ℝ r D := hr.differentiableOn
    (by exact_mod_cast (show k + 1 ≠ 0 by omega))
  have hB : ContDiffOn ℝ (k + 1 : ℕ) B D := contDiffOn_fst.prodMk hr
  have hinj : InjOn B D := gt36_injOn hsections hdr hv
  have hsurj : SurjOn B D (B '' D) := surjOn_image B D
  have hmap := hsurj.mapsTo_invFunOn
  have hright := hsurj.rightInvOn_invFunOn
  let e : (ℝ × ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun p =>
    if h : partialV D r p ≠ 0 then
      bondiDifferentialEquiv (partialU D r p) (partialV D r p) h
    else ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have he : ∀ p ∈ D, HasFDerivWithinAt B (e p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) D p := by
    intro p hp
    have hvne := (hv p hp).ne'
    dsimp [e]
    rw [dite_eq_left hvne]
    change HasFDerivWithinAt B (bondiDifferential (partialU D r p) (partialV D r p)) D p
    have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
      (hdr p hp).hasFDerivWithinAt
    change HasFDerivWithinAt B ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (fderivWithin ℝ r D p)) D p at hd
    rw [Calc.fderivWithin_eq_partials] at hd
    exact hd
  exact ⟨⟨fun x hx => mem_image_of_mem B hx, hinj, hsurj⟩,
    hinj.leftInvOn_invFunOn, hright, hB,
    gt36_inverse_contDiffOn hD hB e he (gt36_strip_inverse_continuous hlower hrel hsections hdr hv) hmap hright⟩

/-- Graph node GT-36, Bondi fields on the whole qualified region
: the frozen solution supplies classical
C^k Bondi fields on the full image of the C^(k+1) chart, up to its boundary. -/
theorem gt36_qualified_bondi {k : ℕ} {Λ top : ℝ} {I : Set ℝ} {lower : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hlower : Continuous lower)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D = U ∩ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top})
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    BijOn B D (B '' D) ∧ LeftInvOn Bi B D ∧ RightInvOn Bi B (B '' D) ∧
    ContDiffOn ℝ (k + 1 : ℕ) B D ∧ ContDiffOn ℝ (k + 1 : ℕ) Bi (B '' D) ∧
    ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' D) ∧
    ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' D) ∧
    ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' D) := by
  let B := bondiMap r
  let Bi := Function.invFunOn B D
  obtain ⟨hbij, hleft, hright, hB, hBi⟩ := gt36_qualified_chart hsol.2.1 hlower hrel hsections hsol.2.2.2.1 hv
  have hmap : MapsTo Bi (B '' D) D := (surjOn_image B D).mapsTo_invFunOn
  have hBik : ContDiffOn ℝ k Bi (B '' D) := hBi.of_le (by exact_mod_cast Nat.le_succ k)
  have hfields := gt36_forward_regularity hsol hv
  exact ⟨hbij, hleft, hright, hB, hBi, hfields.2.1.comp hBik hmap,
    hfields.2.2.1.comp hBik hmap, hfields.2.2.2.comp hBik hmap⟩



open Set Calc

/-- Graph node GT-36, regularity equivalence on the full qualified Bondi region
( and L.969). For a C^(k+1) radius with r_v>0,
classical C^k regularity of the double-null lapse and scalar is equivalent
to classical C^k regularity of gamma, gammabar and scalar in Bondi
coordinates, up to the closed boundary. The extra radius order is exactly
the chart order, and is shared by both sides of this equivalence. -/
theorem gt36_qualified_regularity_iff {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {k : ℕ} {I : Set ℝ} {lower : ℝ → ℝ} {top : ℝ}
    (hD : UniqueDiffOn ℝ D)
    (hlower : Continuous lower)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D = U ∩ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top})
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) r D)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    (ContDiffOn ℝ k Ω2 D ∧ ContDiffOn ℝ k φ D) ↔
      (ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' D) ∧
       ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' D) ∧
       ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' D)) := by
  let B := bondiMap r
  let Bi := Function.invFunOn B D
  obtain ⟨hbij, hleft, _, hB, hBi⟩ := gt36_qualified_chart hD hlower hrel hsections hr hv
  change LeftInvOn Bi B D at hleft
  have hmap : MapsTo Bi (B '' D) D := (surjOn_image B D).mapsTo_invFunOn
  have hBk : ContDiffOn ℝ k B D := hB.of_le (by exact_mod_cast Nat.le_succ k)
  have hBik : ContDiffOn ℝ k Bi (B '' D) := hBi.of_le (by exact_mod_cast Nat.le_succ k)
  have hrv : ContDiffOn ℝ k (partialV D r) D := contDiffOn_partialV hD hr
  have hru : ContDiffOn ℝ k (partialU D r) D := contDiffOn_partialU hD hr
  constructor
  · rintro ⟨hΩ, hφ⟩
    have hγ : ContDiffOn ℝ k (bondiGamma D Ω2 r) D :=
      hΩ.div hrv (fun p hp => (hv p hp).ne')
    have hb : ContDiffOn ℝ k (bondiGammabar D r) D := contDiffOn_const.mul hru
    exact ⟨hγ.comp hBik hmap, hb.comp hBik hmap, hφ.comp hBik hmap⟩
  · rintro ⟨hγ, _, hφ⟩
    have hγpull := hγ.comp hBk hbij.mapsTo
    have hφpull := hφ.comp hBk hbij.mapsTo
    refine ⟨(hγpull.mul hrv).congr ?_, hφpull.congr ?_⟩
    · intro p hp
      change Ω2 p = bondiGamma D Ω2 r (Bi (B p)) * partialV D r p
      rw [hleft hp]
      unfold bondiGamma
      rw [div_mul_cancel₀ _ (hv p hp).ne']
    · intro p hp
      change φ p = φ (Bi (B p))
      rw [hleft hp]



/-- Graph node GT-36 (GENERAL-THEORY L.958–960): any restriction
of an established qualified chart inherits its one-sided inverse and fields.
The field derivatives stay those of the original solution domain D, even
when S has empty interior or disconnected vertical sections. -/
theorem gt36_qualified_restriction {k : ℕ} {Λ top : ℝ} {I : Set ℝ} {lower : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hlower : Continuous lower)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top})
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hv : ∀ p ∈ D, 0 < partialV D r p) (hS : S ⊆ D) :
    let B := bondiMap r
    let Bi := Function.invFunOn B S
    BijOn B S (B '' S) ∧ LeftInvOn Bi B S ∧ RightInvOn Bi B (B '' S) ∧
    ContDiffOn ℝ (k+1 : ℕ) B S ∧ ContDiffOn ℝ (k+1 : ℕ) Bi (B '' S) ∧
    ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' S) ∧
    ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' S) ∧
    ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' S) := by
  classical
  let B := bondiMap r
  let g := Function.invFunOn B D
  let f := Function.invFunOn B S
  obtain ⟨hbij, hleft, _, hB, hg, hγ, hb, hφ⟩ := gt36_qualified_bondi hsol hlower hrel hsections hv
  have hi : InjOn B S := hbij.injOn.mono hS
  have hf : LeftInvOn f B S := hi.leftInvOn_invFunOn
  have he : EqOn f g (B '' S) := by
    rintro q ⟨p,hp,rfl⟩
    exact (hf hp).trans (hleft (hS hp)).symm
  have hBS : B '' S ⊆ B '' D := image_mono hS
  exact ⟨⟨fun p hp => mem_image_of_mem B hp, hi, surjOn_image B S⟩, hf,
    (surjOn_image B S).rightInvOn_invFunOn, hB.mono hS, (hg.mono hBS).congr he,
    (hγ.mono hBS).congr (fun q hq => congrArg (bondiGamma D Ω2 r) (he hq)),
    (hb.mono hBS).congr (fun q hq => congrArg (bondiGammabar D r) (he hq)),
    (hφ.mono hBS).congr (fun q hq => congrArg φ (he hq))⟩

/-- Graph node GT-36 (GENERAL-THEORY L.958–959): RC's exact
zero set gives equality of the centre image and the full zero-radius part
of the image, on any retained subset S. -/
theorem gt36_qualified_centre_image {D S : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hzero : ∀ p ∈ D, r p = 0 ↔ p ∈ centerLine) (hS : S ⊆ D) :
    bondiMap r '' (S ∩ centerLine) = (bondiMap r '' S) ∩ {q : ℝ × ℝ | q.2 = 0} := by
  ext q
  constructor
  · rintro ⟨p,⟨hp,hc⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hp, (hzero p (hS hp)).mpr hc⟩
  · rintro ⟨⟨p,hp,rfl⟩,hz⟩
    exact ⟨p,⟨hp,(hzero p (hS hp)).mp hz⟩,rfl⟩


/-- Graph node GT-36 (GENERAL-THEORY L.958): local one-sided
charts exist wherever the original outgoing radius derivative is positive.
A small relative open box supplies interval slices; no inverse, injectivity,
or global differentiability premise is added. -/
theorem gt36_local_bondi {k : ℕ} {Λ top : ℝ} {I : Set ℝ} {lower : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hlower : Continuous lower)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top})
    {p : ℝ × ℝ} (hp : p ∈ D) (hvp : 0 < partialV D r p) :
    ∃ E : Set (ℝ × ℝ), E ⊆ D ∧ E ∈ 𝓝[D] p ∧ p ∈ E ∧
      let B := bondiMap r
      let Bi := Function.invFunOn B E
      BijOn B E (B '' E) ∧ LeftInvOn Bi B E ∧ RightInvOn Bi B (B '' E) ∧
      ContDiffOn ℝ (k+1 : ℕ) B E ∧ ContDiffOn ℝ (k+1 : ℕ) Bi (B '' E) ∧
      ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' E) ∧
      ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' E) ∧
      ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' E) := by
  obtain ⟨U,hU,hEq⟩ := hrel
  obtain ⟨V,hV,heV⟩ := continuousOn_iff'.mp
    (contDiffOn_partialV hsol.2.1 hsol.2.2.2.1).continuousOn (Ioi 0) isOpen_Ioi
  have hpU : p ∈ U := by rw [hEq] at hp; exact hp.1
  have hpV : p ∈ V := ((Set.ext_iff.mp heV p).mp ⟨hvp,hp⟩).1
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ((hU.inter hV).mem_nhds ⟨hpU,hpV⟩)
  let O : Set (ℝ × ℝ) := {q | p.1-ε < q.1 ∧ q.1 < p.1+ε ∧ p.2-ε < q.2 ∧ q.2 < p.2+ε}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
  have hpO : p ∈ O := ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hOUV : O ⊆ U ∩ V := by
    intro q hq
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by linarith [hq.1],by linarith [hq.2.1]⟩,
      abs_lt.mpr ⟨by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩⟩
  let E := D ∩ O
  have hED : E ⊆ D := inter_subset_left
  have hEU : UniqueDiffOn ℝ E := hsol.2.1.inter hO
  have hEeq : E = O ∩ {q | q.1 ∈ I ∧ lower q.1 ≤ q.2 ∧ q.2 ≤ top} := by
    ext q
    constructor
    · intro hq
      exact ⟨hq.2,by have hh := hq.1; rw [hEq] at hh; exact hh.2⟩
    · intro hq
      exact ⟨by rw [hEq]; exact ⟨(hOUV hq.1).1,hq.2⟩,hq.1⟩
  have hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ E}).OrdConnected := by
    intro u
    constructor
    intro v hv w hw t ht
    change (u,t) ∈ E
    rw [hEeq] at hv hw ⊢
    exact ⟨⟨hv.1.1,hv.1.2.1,hv.1.2.2.1.trans_le ht.1,ht.2.trans_lt hw.1.2.2.2⟩,
      hv.2.1,hv.2.2.1.trans ht.1,ht.2.trans hw.2.2.2⟩
  have hvE : ∀ q ∈ E, 0 < partialV E r q := by
    intro q hq
    rw [Model2.partialV_subset hED hEU hq (hsol.2.2.2.1.differentiableOn
      (by exact_mod_cast (show k+1 ≠ 0 by omega)) q hq.1)]
    exact ((Set.ext_iff.mp heV q).mpr ⟨(hOUV hq.2).2,hq.1⟩).1
  have hs := Model2.isDoubleNullSolution_mono hsol hED hEU
  have hchart := gt36_qualified_bondi hs hlower ⟨O,hO,hEeq⟩ hsections hvE
  have heU : EqOn (partialU E r) (partialU D r) E := fun q hq =>
    Model2.partialU_subset hED hEU hq (hsol.2.2.2.1.differentiableOn (by simp) q hq.1)
  have heV' : EqOn (partialV E r) (partialV D r) E := fun q hq =>
    Model2.partialV_subset hED hEU hq (hsol.2.2.2.1.differentiableOn (by simp) q hq.1)
  have hmap : MapsTo (Function.invFunOn (bondiMap r) E) (bondiMap r '' E) E :=
    (surjOn_image (bondiMap r) E).mapsTo_invFunOn
  refine ⟨E,hED,inter_mem_nhdsWithin D (hO.mem_nhds hpO),⟨hp,hpO⟩,
    hchart.1,hchart.2.1,hchart.2.2.1,hchart.2.2.2.1,hchart.2.2.2.2.1,?_,?_,hchart.2.2.2.2.2.2.2⟩
  · exact hchart.2.2.2.2.2.1.congr (fun q hq => by dsimp [bondiGamma]; rw [heV' (hmap hq)])
  · exact hchart.2.2.2.2.2.2.1.congr (fun q hq => by dsimp [bondiGammabar]; rw [heU (hmap hq)])


/-- Graph node GT-36 (GENERAL-THEORY L.965): the centre gauge
normalization follows directly from zero radius, zero Hawking mass and r_v>0.
This also handles retained centre corners without assuming a diagonal segment. -/
theorem gt36_centre_gauge_of_mass {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ} {Λ : ℝ}
    {p : ℝ × ℝ} (hΩ : 0 < Ω2 p) (hv : 0 < partialV D r p)
    (hr : r p = 0) (hm : hawkingMass Λ D Ω2 r p = 0) :
    bondiGamma D Ω2 r p = 2 * bondiGammabar D r p ∧
    (bondiNu D Ω2 r p = 0 ↔ bondiGammabar D r p = 1) ∧
    (bondiGammabar D r p = 1 ↔ partialU D r p = -1/2) := by
  have hmass := hm
  unfold hawkingMass at hmass
  rw [hr] at hmass
  have hΩne := hΩ.ne'
  have he : Ω2 p = -4 * partialU D r p * partialV D r p := by
    field_simp [hΩne] at hmass
    nlinarith
  have hγ : bondiGamma D Ω2 r p = 2 * bondiGammabar D r p := by
    unfold bondiGamma bondiGammabar
    rw [he]
    field_simp
    ring
  have hb : 0 < bondiGammabar D r p := by
    have hg : 0 < bondiGamma D Ω2 r p := div_pos hΩ hv
    rw [hγ] at hg
    linarith
  have hnu : bondiNu D Ω2 r p = Real.log (bondiGammabar D r p) := by
    unfold bondiNu
    rw [hγ]
    ring_nf
  refine ⟨hγ,?_,?_⟩
  · rw [hnu]
    constructor
    · intro hz
      have hh := Real.exp_log hb
      rw [hz,Real.exp_zero] at hh
      exact hh.symm
    · intro ho; rw [ho,Real.log_one]
  · unfold bondiGammabar
    constructor <;> intro hh <;> linarith

/-- Graph node GT-36 (GENERAL-THEORY L.969): the regularity
 equivalence persists on arbitrary restrictions of an established chart.
All radius derivatives defining the Bondi fields remain on the ambient D;
no unique-derivative or openness premise is imposed on the chosen subset S. -/
theorem gt36_restricted_regularity_iff {D S : Set (ℝ × ℝ)} {A r F : ℝ × ℝ → ℝ}
    {k : ℕ} {I : Set ℝ} {lower : ℝ → ℝ} {top : ℝ}
    (hD : UniqueDiffOn ℝ D) (hlower : Continuous lower)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top})
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ (k+1 : ℕ) r D) (hv : ∀ p ∈ D, 0 < partialV D r p) (hS : S ⊆ D) :
    let B := bondiMap r
    let Bi := Function.invFunOn B S
    (ContDiffOn ℝ k A S ∧ ContDiffOn ℝ k F S) ↔
      (ContDiffOn ℝ k (fun q => bondiGamma D A r (Bi q)) (B '' S) ∧
       ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' S) ∧
       ContDiffOn ℝ k (fun q => F (Bi q)) (B '' S)) := by
  classical
  let B := bondiMap r
  let g := Function.invFunOn B D
  let f := Function.invFunOn B S
  obtain ⟨hbij,hleft,_,hB,hg⟩ := gt36_qualified_chart hD hlower hrel hsections hr hv
  have hi : InjOn B S := hbij.injOn.mono hS
  have hf : LeftInvOn f B S := hi.leftInvOn_invFunOn
  have he : EqOn f g (B '' S) := by
    rintro q ⟨p,hp,rfl⟩
    exact (hf hp).trans (hleft (hS hp)).symm
  have hBS : B '' S ⊆ B '' D := image_mono hS
  have hfk : ContDiffOn ℝ k f (B '' S) :=
    ((hg.mono hBS).congr he).of_le (by norm_cast; omega)
  have hBk : ContDiffOn ℝ k B S := (hB.mono hS).of_le (by norm_cast; omega)
  have hmap : MapsTo f (B '' S) S := (surjOn_image B S).mapsTo_invFunOn
  have hrv : ContDiffOn ℝ k (partialV D r) S := (contDiffOn_partialV hD hr).mono hS
  have hru : ContDiffOn ℝ k (partialU D r) S := (contDiffOn_partialU hD hr).mono hS
  constructor
  · rintro ⟨hA,hF⟩
    exact ⟨(hA.div hrv (fun p hp => (hv p (hS hp)).ne')).comp hfk hmap,
      (contDiffOn_const.mul hru).comp hfk hmap,hF.comp hfk hmap⟩
  · rintro ⟨hγ,_,hF⟩
    have hγpull := hγ.comp hBk (show MapsTo B S (B '' S) from fun p hp => mem_image_of_mem _ hp)
    have hFpull := hF.comp hBk (show MapsTo B S (B '' S) from fun p hp => mem_image_of_mem _ hp)
    refine ⟨(hγpull.mul hrv).congr ?_,hFpull.congr ?_⟩
    · intro p hp
      change A p = bondiGamma D A r (f (B p)) * partialV D r p
      rw [hf hp]
      unfold bondiGamma
      rw [div_mul_cancel₀ _ (hv p (hS hp)).ne']
    · intro p hp
      change F p = F (f (B p))
      rw [hf hp]


/-- Graph node GT-36 AS: explicit rectangle-domain chart and all three
Bondi fields, including every retained one-sided boundary. -/
theorem gt36_rectangle_bondi {k : ℕ} {Λ : ℝ} {u₀ u₁ v₀ v₁ : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    BijOn B D (B '' D) ∧ LeftInvOn Bi B D ∧ RightInvOn Bi B (B '' D) ∧
    ContDiffOn ℝ (k+1 : ℕ) B D ∧ ContDiffOn ℝ (k+1 : ℕ) Bi (B '' D) ∧
    ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' D) ∧
    ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' D) ∧
    ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' D) := by
  apply gt36_qualified_bondi (I := Icc u₀ u₁) (lower := fun _ => v₀) (top := v₁) hsol continuous_const
  · obtain ⟨U,hU,hE⟩ := hrel
    exact ⟨U,hU,by rw [hE]; rfl⟩
  · exact hsections
  · exact hv

/-- Graph node GT-36 AS: explicit triangle-domain chart and all three
Bondi fields, including every retained one-sided boundary. -/
theorem gt36_triangle_bondi {k : ℕ} {Λ : ℝ} {a b : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ (CentreExt.centreTriangle a b))
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    BijOn B D (B '' D) ∧ LeftInvOn Bi B D ∧ RightInvOn Bi B (B '' D) ∧
    ContDiffOn ℝ (k+1 : ℕ) B D ∧ ContDiffOn ℝ (k+1 : ℕ) Bi (B '' D) ∧
    ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' D) ∧
    ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' D) ∧
    ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' D) := by
  apply gt36_qualified_bondi (I := Ici a) (lower := id) (top := b) hsol continuous_id
  · obtain ⟨U,hU,hE⟩ := hrel
    exact ⟨U,hU,by rw [hE]; rfl⟩
  · exact hsections
  · exact hv

end CriticalCollapse.Gt36P.Chart
