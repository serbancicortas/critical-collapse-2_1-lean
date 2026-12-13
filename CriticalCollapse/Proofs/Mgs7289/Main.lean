module

public import CriticalCollapse.Proofs.Mgp282.ScalarIdentity
public import CriticalCollapse.Proofs.Mgp282.GeneratorCalculus
public import CriticalCollapse.Proofs.Mgp282.S7NForms
public import CriticalCollapse.Proofs.Mgp282.StepB
public import CriticalCollapse.Proofs.BpMon4.RadiusWave
public import CriticalCollapse.Proofs.Ext.SchwarzPeano

@[expose] public section

namespace CriticalCollapse.Mgs7289

open Set Filter Topology BondiS210 Mg155 Mgp282

/-!
# MG-S7-REG: Section 7 regularity up to closed radial and time boundaries

Completes `MG-S7-REG` (` /087/088`) on top of the proved partial results in `CriticalCollapse.Proofs.Mgp282`:
- proves that `[0, u_B(u₀)] × (0, r(u₀, v₀)] ⊆ Φ(P \ Γ)` for any `(u₀, v₀) ∈ P \ Γ`;
- extends the genuine within-section radial derivative of `nw` and `(N2)` from
  `interior U` to every point of `U = Φ(P \ Γ)`, including both closed time boundaries
  and the upper radial boundary;
- deduces `nw` is `C¹` in `r` on every radial section `{t | (q.1, t) ∈ U}`;
- assembles the complete `MG-S7-REG` root theorem `mgS7Reg`.
-/

/-- Graph node MG-S7-REG (MASS-GAP L354–357): the normalized Bondi time
starts at `u_B(0) = 0`. -/
lemma uB_zero (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) :
    uB D r 0 = 0 := by
  simp [uB]

/-- Graph node MG-S7-REG (MASS-GAP L354–357): on the diagonal interval of a
positive past set, `u_B` is strictly increasing and continuous. -/
lemma uB_strictMono_continuous {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) :
    let I : Set ℝ := {s : ℝ | (s, s) ∈ P}
    StrictMonoOn (uB D r) I ∧ ContinuousOn (uB D r) I := by
  dsimp only
  let I : Set ℝ := {s : ℝ | (s, s) ∈ P}
  have hI : ∀ s ∈ I, 0 ≤ s ∧ Icc 0 s ⊆ I := by
    intro s hs
    have hsT := h.2.1 (hP hs)
    refine ⟨hsT.1, fun t ht => ?_⟩
    exact hpast (s, s) hs (t, t) ⟨ht.1, le_rfl, ht.2.trans hsT.2.2⟩ ht.2 ht.2
  have hconv : Convex ℝ I := BondiGauge160.downclosed_convex hI
  have hg := (BondiGauge160.mgBondiGaugeOnPositivePastSet hΛ h hP hpast hv).1
  have hcont : ContinuousOn (uB D r) I := fun s hs => (hg s hs).1.continuousWithinAt
  have hmono : StrictMonoOn (uB D r) I := by
    apply strictMonoOn_of_deriv_pos hconv hcont
    intro s hs
    have hsI : s ∈ I := interior_subset hs
    have hd := (hg s hsI).1.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
    rw [hd.deriv]
    exact (hg s hsI).2.1
  exact ⟨hmono, hcont⟩

/-- Graph node MG-S7-REG (MASS-GAP L354–357): for any diagonal point
`(u₀, u₀) ∈ P`, `u_B` maps `[0, u₀]` onto `[0, u_B(u₀)]`. -/
lemma uB_image_Icc {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) {u₀ : ℝ} (hu₀ : (u₀, u₀) ∈ P) :
    uB D r '' Icc 0 u₀ = Icc 0 (uB D r u₀) := by
  have hu0 : 0 ≤ u₀ := (h.2.1 (hP hu₀)).1
  have hsub : Icc 0 u₀ ⊆ {s : ℝ | (s, s) ∈ P} := by
    intro t ht
    have hsT := h.2.1 (hP hu₀)
    exact hpast (u₀, u₀) hu₀ (t, t) ⟨ht.1, le_rfl, ht.2.trans hsT.2.2⟩ ht.2 ht.2
  obtain ⟨hmono, hcont⟩ := uB_strictMono_continuous hΛ h hP hpast hv
  have him := (hcont.mono hsub).image_Icc_of_monotoneOn hu0 (hmono.mono hsub).monotoneOn
  simpa only [uB_zero] using him

/-- Graph node MG-S7-REG (MASS-GAP L354–357): along a fixed incoming line `v = v₀`
inside a past set `P`, the area radius is nonincreasing in `u`. -/
lemma r_le_of_u_le {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    {u u₀ v₀ : ℝ} (hp : (u₀, v₀) ∈ P) (hu : u ∈ Icc 0 u₀) :
    r (u₀, v₀) ≤ r (u, v₀) := by
  have hpT := h.2.1 (hP hp)
  have hsD := h.2.2.2.2.2.1
  have hr1 : ContDiffOn ℝ 1 r D :=
    hsD.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega))
  have hrD : DifferentiableOn ℝ r D := hr1.differentiableOn (by norm_num)
  have hseg : MapsTo (fun t => (t, v₀)) (Icc u u₀) D := by
    intro t ht
    have htT : (t, v₀) ∈ domainOfDependence R :=
      ⟨hu.1.trans ht.1, ht.2.trans hpT.2.1, hpT.2.2⟩
    exact hP (hpast (u₀, v₀) hp (t, v₀) htT ht.2 le_rfl)
  have hcont : ContinuousOn (fun t => r (t, v₀)) (Icc u u₀) :=
    hrD.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hseg
  have hderiv : ∀ t ∈ Ioo u u₀,
      HasDerivAt (fun x => r (x, v₀)) (partialU D r (t, v₀)) t := by
    intro t ht
    have hd := (hrD (t, v₀) (hseg ⟨ht.1.le, ht.2.le⟩)).hasFDerivWithinAt
    have h1 := hd.comp_hasDerivWithinAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t v₀)).hasDerivWithinAt hseg
    have hsub := h1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert! hsub using 1
  have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u u₀) hcont
    (fun t ht => (hderiv t (by simpa using ht)).hasDerivWithinAt)
    (fun t ht => by
      have hm := hseg (interior_subset ht)
      exact (BpMon4.gt08_duRadiusNegative h hΛ hm).le)
  exact hant ⟨le_rfl, hu.2⟩ ⟨hu.2, le_rfl⟩ hu.2

/-- Graph node MG-S7-REG (MASS-GAP L354–357): every point `(u₀, v₀) ∈ P \ Γ`
places the full closed-time, half-open-radius rectangle `[0, u_B(u₀)] × (0, r(u₀, v₀)]`
inside the Bondi image `Φ(P \ Γ)`. -/
lemma past_rectangle_in_bondiImage {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) (hv : ∀ q ∈ P, 0 < partialV D r q) :
    Icc 0 (uB D r p.1) ×ˢ Ioc 0 (r p) ⊆ bondiImage D r (P \ centerLine) := by
  obtain ⟨u₀, v₀⟩ := p
  have hpT := h.2.1 (hP hp.1)
  have huv : u₀ < v₀ := lt_of_le_of_ne hpT.2.1 hp.2
  have hu₀diag : (u₀, u₀) ∈ P := diagonal_mem h hP hpast hp.1
  have hsD := h.2.2.2.2.2.1
  have hr1 : ContDiffOn ℝ 1 r D :=
    hsD.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega))
  have hrcont : ContinuousOn r D := hr1.continuousOn
  rintro ⟨uB₁, t⟩ ⟨huB₁, ht⟩
  have huBmem : uB₁ ∈ uB D r '' Icc 0 u₀ := by
    rw [uB_image_Icc hΛ h hP hpast hv hu₀diag]
    exact huB₁
  obtain ⟨u₁, hu₁, rfl⟩ := huBmem
  have hseg : MapsTo (fun v => (u₁, v)) (Icc u₁ v₀) D := by
    intro v hvI
    have hvT : (u₁, v) ∈ domainOfDependence R :=
      ⟨hu₁.1, hvI.1, hvI.2.trans hpT.2.2⟩
    exact hP (hpast (u₀, v₀) hp.1 (u₁, v) hvT hu₁.2 hvI.2)
  have hvc : ContinuousOn (fun v => r (u₁, v)) (Icc u₁ v₀) :=
    hrcont.comp (continuous_const.prodMk continuous_id).continuousOn hseg
  have hru₁ : r (u₁, u₁) = 0 :=
    (h.2.2.2.2.2.2.1 (u₁, u₁) (hseg ⟨le_rfl, hu₁.2.trans huv.le⟩)).2.mpr rfl
  have hrv₀ : r (u₀, v₀) ≤ r (u₁, v₀) := r_le_of_u_le hΛ h hP hpast hp.1 hu₁
  have hivt := intermediate_value_Icc (hu₁.2.trans huv.le) hvc
  have htmem : t ∈ Icc (r (u₁, u₁)) (r (u₁, v₀)) := ⟨hru₁.symm ▸ ht.1.le, ht.2.trans hrv₀⟩
  obtain ⟨v₁, hv₁, hrv₁⟩ := hivt htmem
  have hv₁ne : u₁ ≠ v₁ := by
    intro he
    rw [← he] at hrv₁
    dsimp only at hrv₁
    rw [hru₁] at hrv₁
    linarith [ht.1]
  have hv₁P : (u₁, v₁) ∈ P \ centerLine := by
    have hv₁T : (u₁, v₁) ∈ domainOfDependence R :=
      ⟨hu₁.1, hv₁.1, hv₁.2.trans hpT.2.2⟩
    exact ⟨hpast (u₀, v₀) hp.1 (u₁, v₁) hv₁T hu₁.2 hv₁.2, hv₁ne⟩
  exact ⟨(u₁, v₁), hv₁P, Prod.ext rfl hrv₁⟩

/-- Graph node MG-S7-REG (MASS-GAP L354–357): every point `(u_B, r)` of `Φ(P \ Γ)`
lies in a radial section `{t | (u_B, t) ∈ Φ(P \ Γ)}` which is an order-connected
interval containing `(0, r]`, hence has unique within-section derivatives. -/
lemma radialSection_ordConnected_uniqueDiffOn {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) {q : ℝ × ℝ}
    (hq : q ∈ bondiImage D r (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let J := {t : ℝ | (q.1, t) ∈ U}
    Ioc 0 q.2 ⊆ J ∧ J ⊆ Ioi 0 ∧ J.OrdConnected ∧ UniqueDiffOn ℝ J := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let J : Set ℝ := {t : ℝ | (q.1, t) ∈ U}
  have hrpos : ∀ y ∈ U, 0 < y.2 := by
    rintro _ ⟨p, hp, rfl⟩
    have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
    exact lt_of_le_of_ne hz.1 (fun he => hp.2 (hz.2.mp he.symm))
  have hsub : ∀ y ∈ U, y.1 = q.1 → Ioc 0 y.2 ⊆ J := by
    rintro _ ⟨p, hp, rfl⟩ hy
    have hrect := past_rectangle_in_bondiImage hΛ h hP hpast hp hv
    have hp1 : 0 ≤ uB D r p.1 := by
      rw [← uB_zero D r]
      have h0 : (0 : ℝ) ∈ {s : ℝ | (s, s) ∈ P} := by
        have hpT := h.2.1 (hP hp.1)
        exact hpast p hp.1 (0, 0) ⟨le_rfl, le_rfl, by linarith [hpT.1, hpT.2.1, hpT.2.2]⟩
          hpT.1 (hpT.1.trans hpT.2.1)
      have hpdiag := diagonal_mem h hP hpast hp.1
      have hm := (uB_strictMono_continuous hΛ h hP hpast hv).1.monotoneOn
      exact hm h0 hpdiag (h.2.1 (hP hp.1)).1
    intro t ht
    show (q.1, t) ∈ U
    rw [← hy]
    exact hrect ⟨⟨hp1, le_rfl⟩, ht⟩
  have hIoc : Ioc 0 q.2 ⊆ J := hsub q hq rfl
  have hpos : J ⊆ Ioi 0 := fun t ht => hrpos (q.1, t) ht
  have hord : J.OrdConnected := by
    refine ⟨fun t₁ ht₁ t₂ ht₂ t ht => ?_⟩
    have ht1 : 0 < t₁ := hpos ht₁
    exact hsub (q.1, t₂) ht₂ rfl ⟨lt_of_lt_of_le ht1 ht.1, ht.2⟩
  have hconv : Convex ℝ J := convex_iff_ordConnected.2 hord
  have hq0 : 0 < q.2 := hrpos q hq
  have hint : (interior J).Nonempty :=
    ⟨q.2 / 2, interior_maximal (Ioo_subset_Ioc_self.trans hIoc) isOpen_Ioo ⟨by linarith, by linarith⟩⟩
  exact ⟨hIoc, hpos, hord, uniqueDiffOn_convex hconv hint⟩

/-- Graph node MG-S7-REG (MASS-GAP L354–357): mean-value extension of a
continuous interior derivative to the right endpoint of a closed interval. -/
lemma hasDerivWithinAt_mvt_right {a b : ℝ} {g g' : ℝ → ℝ}
    (_hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hg' : ContinuousWithinAt g' (Icc a b) b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t) :
    HasDerivWithinAt g (g' b) (Icc a b) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp hg' (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x hx hxd => ?_⟩
  have hxb : x < b := lt_of_le_of_ne hx.1.2 hx.2
  have hsubIcc : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1.1 le_rfl
  have hsubIoo : Ioo x b ⊆ Ioo a b := Ioo_subset_Ioo hx.1.1 le_rfl
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hxb (hg.mono hsubIcc)
    (fun t ht => hd t (hsubIoo ht))
  have hcIcc : c ∈ Icc a b := hsubIcc ⟨hc.1.le, hc.2.le⟩
  have hcd : dist c b < δ := by
    rw [Real.dist_eq] at hxd ⊢
    rw [abs_of_neg (sub_neg.mpr hc.2)]
    rw [abs_of_neg (sub_neg.mpr hxb)] at hxd
    linarith [hc.1]
  have hdist : dist (g' c) (g' b) < ε / 2 := hδc hcIcc hcd
  have hslope' : slope g b x = g' c := by
    rw [slope_def_field, hslope]
    field_simp [sub_ne_zero.mpr hxb.ne, sub_ne_zero.mpr hxb.ne']
    ring
  rw [hslope']
  linarith

/-- Graph node MG-S7-REG (MASS-GAP L354–357): Schwarz–Peano on any closed
Bondi rectangle `[0, uB_hi] × [r_lo, r_hi] ⊆ U` gives the radial section
derivative of `∂_u w` up to all four closed edges of the rectangle. -/
lemma radial_time_section_schwarz_rect {U : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ}
    {uB_hi r_lo r_hi : ℝ} (huB : 0 < uB_hi) (_hrr : r_lo < r_hi)
    (hsub : Icc 0 uB_hi ×ˢ Icc r_lo r_hi ⊆ U)
    (hw : DifferentiableOn ℝ w U)
    (hwr : DifferentiableOn ℝ (partialV U w) U)
    (hwu : ContinuousOn (partialU U (partialV U w)) U) :
    ∀ q ∈ Icc 0 uB_hi ×ˢ Icc r_lo r_hi,
      HasDerivWithinAt (fun t => partialU U w (q.1, t))
        (partialU U (partialV U w) q) (Icc r_lo r_hi) q.2 := by
  let I : Set ℝ := Icc r_lo r_hi
  let J : Set ℝ := Icc 0 uB_hi
  have hJn : J.Nontrivial := ⟨0, ⟨le_rfl, huB.le⟩, uB_hi, ⟨huB.le, le_rfl⟩, huB.ne⟩
  have hfx : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun x => w (p.2, x))
      (partialV U w (p.2, p.1)) I p.1 := by
    intro p hp
    have hmap : MapsTo (fun x => (p.2, x)) I U := fun x hx => hsub ⟨hp.2, hx⟩
    have hd := (hw (p.2, p.1) (hsub ⟨hp.2, hp.1⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt p.1
      ((hasDerivAt_const p.1 p.2).prodMk (hasDerivAt_id p.1)).hasDerivWithinAt hmap
    convert! hd using 1
  have hfy : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun y => w (y, p.1))
      (partialU U w (p.2, p.1)) J p.2 := by
    intro p hp
    have hmap : MapsTo (fun y => (y, p.1)) J U := fun y hy => hsub ⟨hy, hp.1⟩
    have hd := (hw (p.2, p.1) (hsub ⟨hp.2, hp.1⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt p.2
      ((hasDerivAt_id p.2).prodMk (hasDerivAt_const p.2 p.1)).hasDerivWithinAt hmap
    convert! hd using 1
  have hfyx : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun y => partialV U w (y, p.1))
      (partialU U (partialV U w) (p.2, p.1)) J p.2 := by
    intro p hp
    have hmap : MapsTo (fun y => (y, p.1)) J U := fun y hy => hsub ⟨hy, hp.1⟩
    have hd := (hwr (p.2, p.1) (hsub ⟨hp.2, hp.1⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt p.2
      ((hasDerivAt_id p.2).prodMk (hasDerivAt_const p.2 p.1)).hasDerivWithinAt hmap
    convert! hd using 1
  have hc : ContinuousOn (fun p : ℝ × ℝ => partialU U (partialV U w) (p.2, p.1)) (I ×ˢ J) :=
    hwu.comp continuous_swap.continuousOn (fun p hp => hsub ⟨hp.2, hp.1⟩)
  have hsp := Ext.schwarzPeano_rect_on ordConnected_Icc ordConnected_Icc hJn
    (f := fun p : ℝ × ℝ => w p.swap)
    (fx := fun p : ℝ × ℝ => partialV U w p.swap)
    (fy := fun p : ℝ × ℝ => partialU U w p.swap)
    (fyx := fun p : ℝ × ℝ => partialU U (partialV U w) p.swap)
    hfx hfy hfyx hc
  intro q hq
  exact hsp (q.2, q.1) ⟨hq.2, hq.1⟩

/-- Graph node MG-S7-REG (MASS-GAP L354–357): at every point strictly below
the upper radial boundary of its Bondi radial section, `t ↦ ∂_u w(q.1, t)`
has a two-sided derivative equal to `∂_u ∂_r w`. -/
lemma radial_time_section_schwarz_of_lt {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine))
    {q : ℝ × ℝ} {r₁ : ℝ}
    (hq : q ∈ bondiImage D r (P \ centerLine))
    (hr₁ : (q.1, r₁) ∈ bondiImage D r (P \ centerLine)) (hqlt : q.2 < r₁) :
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    HasDerivAt (fun t => partialU U w (q.1, t)) (partialU U (partialV U w) q) q.2 := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  obtain ⟨_, _, _, _, hw, hwr, _, _, hwu, _, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hq0 : 0 < q.2 := by
    obtain ⟨p, hp, rfl⟩ := hq
    have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
    exact lt_of_le_of_ne hz.1 (fun he => hp.2 (hz.2.mp he.symm))
  obtain ⟨p₁, hp₁, hp₁eq⟩ := hr₁
  have hp₁u : uB D r p₁.1 = q.1 := congrArg Prod.fst hp₁eq
  have hp₁r : r p₁ = r₁ := congrArg Prod.snd hp₁eq
  have hp₁T := h.2.1 (hP hp₁.1)
  have hrect_from : ∀ p₂ ∈ P \ centerLine, 0 < p₂.1 → uB D r p₂.1 ≥ q.1 → q.2 < r p₂ →
      HasDerivAt (fun t => partialU U w (q.1, t)) (partialU U (partialV U w) q) q.2 := by
    intro p₂ hp₂ hp₂pos hqu hqr
    have huBpos : 0 < uB D r p₂.1 := by
      rw [← uB_zero D r]
      have h0 : (0 : ℝ) ∈ {s : ℝ | (s, s) ∈ P} := by
        have hp₂T := h.2.1 (hP hp₂.1)
        exact hpast p₂ hp₂.1 (0, 0) ⟨le_rfl, le_rfl, by linarith [hp₂T.1, hp₂T.2.1, hp₂T.2.2]⟩
          hp₂T.1 (hp₂T.1.trans hp₂T.2.1)
      have hp₂diag := diagonal_mem h hP hpast hp₂.1
      exact (uB_strictMono_continuous hΛ h hP hpast hv).1 h0 hp₂diag hp₂pos
    have hq1nn : 0 ≤ q.1 := by
      rw [← hp₁u, ← uB_zero D r]
      have h0 : (0 : ℝ) ∈ {s : ℝ | (s, s) ∈ P} :=
        hpast p₁ hp₁.1 (0, 0) ⟨le_rfl, le_rfl, by linarith [hp₁T.1, hp₁T.2.1, hp₁T.2.2]⟩
          hp₁T.1 (hp₁T.1.trans hp₁T.2.1)
      have hp₁diag := diagonal_mem h hP hpast hp₁.1
      exact (uB_strictMono_continuous hΛ h hP hpast hv).1.monotoneOn h0 hp₁diag hp₁T.1
    have hsub : Icc 0 (uB D r p₂.1) ×ˢ Icc (q.2 / 2) (r p₂) ⊆ U := by
      refine Subset.trans ?_ (past_rectangle_in_bondiImage hΛ h hP hpast hp₂ hv)
      exact prod_mono Subset.rfl (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
    have hd := radial_time_section_schwarz_rect huBpos (by linarith) hsub hw.1 hwr.1 hwu
      q ⟨⟨hq1nn, hqu⟩, ⟨by linarith, hqr.le⟩⟩
    exact hd.hasDerivAt (Icc_mem_nhds (by linarith) hqr)
  rcases hp₁T.1.eq_or_lt with hp₁0 | hp₁pos
  · have hq1zero : q.1 = 0 := by rw [← hp₁u, ← hp₁0, uB_zero]
    have hcl : p₁ ∈ closure (interior (P \ centerLine)) :=
      pastSet_subset_closure_interior (hP.trans h.2.1) hpast hSU hp₁
    have hsD := h.2.2.2.2.2.1
    have hr1 : ContDiffOn ℝ 1 r D :=
      hsD.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega))
    have hrcont : ContinuousOn r D := hr1.continuousOn
    obtain ⟨δ, hδ, hδr⟩ := Metric.continuousWithinAt_iff.mp (hrcont p₁ (hP hp₁.1))
      (r₁ - q.2) (sub_pos.mpr hqlt)
    obtain ⟨p₂, hp₂int, hp₂dist⟩ := Metric.mem_closure_iff.mp hcl δ hδ
    have hp₂ : p₂ ∈ P \ centerLine := interior_subset hp₂int
    have hp₂pos : 0 < p₂.1 := by
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₂ hp₂int
      have hm : (p₂.1 - ρ / 2, p₂.2) ∈ P \ centerLine := by
        apply interior_subset
        apply hball
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_self, abs_zero]
        rw [show p₂.1 - ρ / 2 - p₂.1 = -(ρ / 2) by ring, abs_neg, abs_of_pos (by positivity)]
        exact max_lt (by linarith) hρ
      have hmT := h.2.1 (hP hm.1)
      linarith [hmT.1]
    have hqr : q.2 < r p₂ := by
      have hdr := hδr (hP hp₂.1) (by rwa [dist_comm])
      rw [hp₁r, Real.dist_eq, abs_lt] at hdr
      linarith [hdr.1]
    have hqu : q.1 ≤ uB D r p₂.1 := by
      rw [hq1zero, ← uB_zero D r]
      have h0 : (0 : ℝ) ∈ {s : ℝ | (s, s) ∈ P} := by
        have hp₂T := h.2.1 (hP hp₂.1)
        exact hpast p₂ hp₂.1 (0, 0) ⟨le_rfl, le_rfl, by linarith [hp₂T.1, hp₂T.2.1, hp₂T.2.2]⟩
          hp₂T.1 (hp₂T.1.trans hp₂T.2.1)
      exact ((uB_strictMono_continuous hΛ h hP hpast hv).1 h0
        (diagonal_mem h hP hpast hp₂.1) hp₂pos).le
    exact hrect_from p₂ hp₂ hp₂pos hqu hqr
  · exact hrect_from p₁ hp₁ hp₁pos (by rw [hp₁u]) (by rw [hp₁r]; exact hqlt)

/-- Graph node MG-S7-REG (MASS-GAP L354–357): at every point of `Φ(P \ Γ)`,
including all closed time and radial boundary edges, `t ↦ ∂_u w(q.1, t)` has
the within-section derivative `∂_u ∂_r w`. -/
lemma radial_time_section_schwarz_full {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    ∀ q ∈ U, HasDerivWithinAt (fun t => partialU U w (q.1, t))
      (partialU U (partialV U w) q) {t : ℝ | (q.1, t) ∈ U} q.2 := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  obtain ⟨_, _, _, _, hw, hwr, _, _, hwu, _, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hs := h.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ (P \ centerLine) :=
    (hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)).mono (fun p hp => hP hp.1)
  have hφB2 : ContDiffOn ℝ 2 (bondiPullback D r (P \ centerLine) φ) U :=
    bondiPullback_contDiffOn (n := 2) hΛ h hP hpast hv (by have := hs.1; omega) hφ2
  have hw1 : ContDiffOn ℝ 1 w U := DoubleNull.contDiffOn_partialU (n := 1) hφB2 hu
  have hwu_cont : ContinuousOn (partialU U w) U :=
    (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hw1) hu).continuousOn
  intro q hq
  let J : Set ℝ := {t : ℝ | (q.1, t) ∈ U}
  by_cases hex : ∃ r₁ ∈ J, q.2 < r₁
  · obtain ⟨r₁, hr₁, hqlt⟩ := hex
    exact (radial_time_section_schwarz_of_lt hΛ h hf hP hpast hv hSU hq hr₁ hqlt).hasDerivWithinAt
  · push Not at hex
    obtain ⟨hIoc, _, _, _⟩ := radialSection_ordConnected_uniqueDiffOn hΛ h hP hpast hv hq
    have hq0 : 0 < q.2 := by
      obtain ⟨p, hp, rfl⟩ := hq
      have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
      exact lt_of_le_of_ne hz.1 (fun he => hp.2 (hz.2.mp he.symm))
    have hIccJ : Icc (q.2 / 2) q.2 ⊆ J := fun t ht => hIoc ⟨by linarith [ht.1], ht.2⟩
    have hnh : Icc (q.2 / 2) q.2 ∈ 𝓝[J] q.2 := by
      refine mem_nhdsWithin.2 ⟨Ioi (q.2 / 2), isOpen_Ioi, half_lt_self hq0, fun t ht => ?_⟩
      exact ⟨ht.1.le, hex t ht.2⟩
    obtain ⟨p, hp, hpeq⟩ := hq
    have hpu : uB D r p.1 = q.1 := congrArg Prod.fst hpeq
    have hpr : r p = q.2 := congrArg Prod.snd hpeq
    have hpT := h.2.1 (hP hp.1)
    rcases hpT.1.eq_or_lt with hp0 | hppos
    · have hmap : MapsTo (fun t => (q.1, t)) (Icc (q.2 / 2) q.2) U :=
        fun t ht => hIccJ ht
      have hgcont : ContinuousOn (fun t => partialU U w (q.1, t)) (Icc (q.2 / 2) q.2) :=
        hwu_cont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
      have hg'cont : ContinuousWithinAt (fun t => partialU U (partialV U w) (q.1, t))
          (Icc (q.2 / 2) q.2) q.2 := by
        have hq' : (q.1, q.2) ∈ U := ⟨p, hp, hpeq⟩
        exact (hwu (q.1, q.2) hq').comp (continuous_const.prodMk continuous_id).continuousWithinAt hmap
      have hIoo : ∀ t ∈ Ioo (q.2 / 2) q.2,
          HasDerivAt (fun s => partialU U w (q.1, s)) (partialU U (partialV U w) (q.1, t)) t := by
        intro t ht
        have htJ : t ∈ J := hIccJ ⟨ht.1.le, ht.2.le⟩
        exact radial_time_section_schwarz_of_lt hΛ h hf hP hpast hv hSU htJ
          (show (q.1, q.2) ∈ U from ⟨p, hp, hpeq⟩) ht.2
      exact (hasDerivWithinAt_mvt_right (by linarith) hgcont hg'cont hIoo).mono_of_mem_nhdsWithin hnh
    · have huBpos : 0 < q.1 := by
        rw [← hpu, ← uB_zero D r]
        have h0 : (0 : ℝ) ∈ {s : ℝ | (s, s) ∈ P} :=
          hpast p hp.1 (0, 0) ⟨le_rfl, le_rfl, by linarith [hpT.1, hpT.2.1, hpT.2.2]⟩
            hpT.1 (hpT.1.trans hpT.2.1)
        exact (uB_strictMono_continuous hΛ h hP hpast hv).1 h0
          (diagonal_mem h hP hpast hp.1) hppos
      have hsub : Icc 0 q.1 ×ˢ Icc (q.2 / 2) q.2 ⊆ U := by
        rw [← hpu, ← hpr]
        refine Subset.trans ?_ (past_rectangle_in_bondiImage hΛ h hP hpast hp hv)
        exact prod_mono Subset.rfl (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      have hd := radial_time_section_schwarz_rect huBpos (by linarith) hsub hw.1 hwr.1 hwu
        q ⟨⟨huBpos.le, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
      exact hd.mono_of_mem_nhdsWithin hnh

/-- Graph node MG-S7-REG (MASS-GAP L354–357, L477): on the full off-centre
Bondi image `Φ(P \ Γ)`, `nw` has its genuine within-section radial derivative,
satisfies `(N2)` pointwise, and is `C¹` in `r` on every radial section. -/
theorem mgS7Reg_n2_full {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    ∀ q ∈ U,
      HasDerivWithinAt (fun t => nullDerivative U gb w (q.1, t))
        (partialU U (partialV U w) q - partialV U gb q / 2 * partialV U w q -
          gb q / 2 * partialV U (partialV U w) q)
        {t : ℝ | (q.1, t) ∈ U} q.2 ∧
      (2 * derivWithin (fun t => nullDerivative U gb w (q.1, t))
          {t : ℝ | (q.1, t) ∈ U} q.2 +
        q.2⁻¹ * nullDerivative U gb w q - gb q / (2 * q.2) * partialV U w q =
        q.2⁻¹ * partialV U (fun p => sourceB U gb p * X p) q) ∧
      ContDiffOn ℝ 1 (fun t => nullDerivative U gb w (q.1, t)) {t : ℝ | (q.1, t) ∈ U} := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  obtain ⟨_, _, _, _, hw, hwr, _, _, hwu, hgb, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hg2 : ContDiffOn ℝ 2 gb U := (mgPsiRegStepA_geometry hΛ h hP hpast hv hSU).1
  have hgbr : ContinuousOn (partialV U gb) U :=
    (DoubleNull.contDiffOn_partialV (n := 1) hg2 hu).continuousOn
  have hdn : ∀ p ∈ U,
      HasDerivWithinAt (fun t => nullDerivative U gb w (p.1, t))
        (partialU U (partialV U w) p - partialV U gb p / 2 * partialV U w p -
          gb p / 2 * partialV U (partialV U w) p)
        {t : ℝ | (p.1, t) ∈ U} p.2 := by
    intro p hp
    let J : Set ℝ := {t : ℝ | (p.1, t) ∈ U}
    have hmap : MapsTo (fun t => (p.1, t)) J U := fun t ht => ht
    have hdu := radial_time_section_schwarz_full hΛ h hf hP hpast hv hSU p hp
    have hgr : HasDerivWithinAt (fun t => gb (p.1, t)) (partialV U gb p) J p.2 := by
      have hd := (hgb.1 p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt hmap
      convert! hd using 1
    have hwrr : HasDerivWithinAt (fun t => partialV U w (p.1, t))
        (partialV U (partialV U w) p) J p.2 := by
      have hd := (hwr.1 p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt hmap
      convert! hd using 1
    have hd := hdu.sub ((hgr.div_const 2).mul hwrr)
    convert! hd using 1
    ring
  intro q hq
  let J : Set ℝ := {t : ℝ | (q.1, t) ∈ U}
  obtain ⟨_, _, _, hJU⟩ := radialSection_ordConnected_uniqueDiffOn hΛ h hP hpast hv hq
  have hdq := hdn q hq
  refine ⟨hdq, ?_, ?_⟩
  · rw [hdq.derivWithin (hJU q.2 hq)]
    have hn := (mgS7Reg_b1w_n1 hΛ h hf hP hpast hv hSU q hq).2
    dsimp only [nullDerivative] at hn ⊢
    linarith only [hn]
  · have hmap : MapsTo (fun t => (q.1, t)) J U := fun t ht => ht
    have hder : ∀ t ∈ J, HasDerivWithinAt (fun s => nullDerivative U gb w (q.1, s))
        (partialU U (partialV U w) (q.1, t) -
          partialV U gb (q.1, t) / 2 * partialV U w (q.1, t) -
          gb (q.1, t) / 2 * partialV U (partialV U w) (q.1, t)) J t :=
      fun t ht => hdn (q.1, t) ht
    have hc : ContinuousOn (fun t => partialU U (partialV U w) (q.1, t) -
        partialV U gb (q.1, t) / 2 * partialV U w (q.1, t) -
        gb (q.1, t) / 2 * partialV U (partialV U w) (q.1, t)) J := by
      have h1 : ContinuousOn (fun p => partialU U (partialV U w) p -
          partialV U gb p / 2 * partialV U w p -
          gb p / 2 * partialV U (partialV U w) p) U :=
        ((hwu.sub ((hgbr.div_const 2).mul hw.2)).sub
          ((hg2.continuousOn.div_const 2).mul hwr.2)).congr
            (fun _ _ => by simp only [Pi.sub_apply, Pi.mul_apply]; rfl)
      exact h1.comp (continuous_const.prodMk continuous_id).continuousOn hmap
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin hJU]
    refine ⟨fun t ht => (hder t ht).differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 (hc.congr (fun t ht => (hder t ht).derivWithin (hJU t ht)))

/-- Graph node MG-S7-REG (MASS-GAP L354–357): along any `C¹` curve in `Φ(P \ Γ)`,
`∂_r ψ` and `∂_r w` are `C¹`, and along any incoming generator with tangent
`(1, -γ̄/2)` they satisfy the classical transport derivative formula. -/
theorem mgS7Reg_generator_jets {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let ps := scalarPsi X
    (∀ {I : Set ℝ} {χ : ℝ → ℝ × ℝ}, MapsTo χ I U → ContDiffOn ℝ 1 χ I →
      ContDiffOn ℝ 1 (fun s => partialV U ps (χ s)) I ∧
      ContDiffOn ℝ 1 (fun s => partialV U w (χ s)) I) ∧
    (∀ {I : Set ℝ} {χ : ℝ → ℝ × ℝ} {s : ℝ}, s ∈ I → MapsTo χ I U →
      HasDerivWithinAt χ (1, -(gb (χ s)) / 2) I s →
      HasDerivWithinAt (fun t => partialV U ps (χ t))
        (partialU U (partialV U ps) (χ s) -
          gb (χ s) / 2 * partialV U (partialV U ps) (χ s)) I s ∧
      HasDerivWithinAt (fun t => partialV U w (χ t))
        (partialU U (partialV U w) (χ s) -
          gb (χ s) / 2 * partialV U (partialV U w) (χ s)) I s) := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let ps := scalarPsi X
  obtain ⟨hpsr, hwr⟩ := mgS7Reg_scalarJet hΛ h hf hP hpast hv hSU
  refine ⟨?_, ?_⟩
  · intro I χ hmap hχ
    exact ⟨hpsr.comp hχ hmap, hwr.comp hχ hmap⟩
  · intro I χ s hs hmap hχ
    have hq := hmap hs
    exact ⟨incoming_generator_derivative (hpsr.differentiableOn (by norm_num) (χ s) hq) hχ hmap,
      incoming_generator_derivative (hwr.differentiableOn (by norm_num) (χ s) hq) hχ hmap⟩

/-- Graph node MG-S7-REG ( /087/088):
on the off-centre Bondi image `U = Φ(D⁺ \ Γ)` of any nondegenerate positive past
set `P = D⁺ ⊆ D` in the `MG-W3V` (`𝒞²` development of `C³` data) setting:
1. `MG-PSI0-ID` holds pointwise on `U`;
2. `(B1w)` and `(N1)` hold pointwise on `U`;
3. `(N2)` holds pointwise on `U` with the genuine within-section radial derivative of `nw`;
4. `∂_r ψ` and `∂_r w` are `C¹` on `U` and along every `C¹` incoming generator in `U`;
5. `nw` is `C¹` in `r` on every radial section `{t | (q.1, t) ∈ U}`. -/
theorem mgS7Reg {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let ps := scalarPsi X
    (∀ q ∈ U,
      ((partialU U (fun t => partialV U ps t ^ 2) q -
        gb q / 2 * partialV U (fun t => partialV U ps t ^ 2) q) +
        gb q / q.2 * partialV U ps q ^ 2 -
        3 * gb q / (8 * q.2 ^ 2) * partialV U (fun t => ps t ^ 2) q -
        2 * partialV U gb q * partialV U ps q ^ 2 +
        ps q * partialV U ps q * (partialV U gb q / q.2 - partialV U (partialV U gb) q) = 0) ∧
      (partialV U gb q / q.2 - partialV U (partialV U gb) q = -|Λ| * gam q * ps q ^ 2 / q.2)) ∧
    (∀ q ∈ U,
      (2 * partialU U (partialV U w) q + q.2⁻¹ * partialU U w q -
        q.2⁻¹ * partialV U (fun p => p.2 * gb p * partialV U w p) q =
        q.2⁻¹ * partialV U (fun p => sourceB U gb p * X p) q) ∧
      (2 * nullDerivative U gb (partialV U w) q + q.2⁻¹ * nullDerivative U gb w q -
        gb q / (2 * q.2) * partialV U w q - partialV U gb q * partialV U w q =
        q.2⁻¹ * partialV U (fun p => sourceB U gb p * X p) q)) ∧
    (∀ q ∈ U,
      HasDerivWithinAt (fun t => nullDerivative U gb w (q.1, t))
        (partialU U (partialV U w) q - partialV U gb q / 2 * partialV U w q -
          gb q / 2 * partialV U (partialV U w) q)
        {t : ℝ | (q.1, t) ∈ U} q.2 ∧
      (2 * derivWithin (fun t => nullDerivative U gb w (q.1, t))
          {t : ℝ | (q.1, t) ∈ U} q.2 +
        q.2⁻¹ * nullDerivative U gb w q - gb q / (2 * q.2) * partialV U w q =
        q.2⁻¹ * partialV U (fun p => sourceB U gb p * X p) q)) ∧
    ((ContDiffOn ℝ 1 (partialV U ps) U ∧ ContDiffOn ℝ 1 (partialV U w) U) ∧
      (∀ {I : Set ℝ} {χ : ℝ → ℝ × ℝ}, MapsTo χ I U → ContDiffOn ℝ 1 χ I →
        ContDiffOn ℝ 1 (fun s => partialV U ps (χ s)) I ∧
        ContDiffOn ℝ 1 (fun s => partialV U w (χ s)) I) ∧
      (∀ {I : Set ℝ} {χ : ℝ → ℝ × ℝ} {s : ℝ}, s ∈ I → MapsTo χ I U →
        HasDerivWithinAt χ (1, -(gb (χ s)) / 2) I s →
        HasDerivWithinAt (fun t => partialV U ps (χ t))
          (partialU U (partialV U ps) (χ s) -
            gb (χ s) / 2 * partialV U (partialV U ps) (χ s)) I s ∧
        HasDerivWithinAt (fun t => partialV U w (χ t))
          (partialU U (partialV U w) (χ s) -
            gb (χ s) / 2 * partialV U (partialV U w) (χ s)) I s)) ∧
    (∀ q ∈ U, ContDiffOn ℝ 1 (fun t => nullDerivative U gb w (q.1, t))
      {t : ℝ | (q.1, t) ∈ U}) := by
  dsimp only
  have hpsi := w2IdentityForPsi hΛ h hf hP hpast hv hSU
  have hb1 := mgS7Reg_b1w_n1 hΛ h hf hP hpast hv hSU
  have hn2 := mgS7Reg_n2_full hΛ h hf hP hpast hv hSU
  have hjet := mgS7Reg_scalarJet hΛ h hf hP hpast hv hSU
  have hgen := mgS7Reg_generator_jets hΛ h hf hP hpast hv hSU
  exact ⟨hpsi, hb1, fun q hq => ⟨(hn2 q hq).1, (hn2 q hq).2.1⟩,
    ⟨hjet, hgen.1, hgen.2⟩, fun q hq => (hn2 q hq).2.2⟩

end CriticalCollapse.Mgs7289
