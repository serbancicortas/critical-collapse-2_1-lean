module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import CriticalCollapse.Proofs.DoubleNull.GT02
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates
public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets

@[expose] public section

namespace CriticalCollapse.LocPos

open Set
open CentreExt

/-- Graph node LOCEX-POS: a coordinate slice of a
within-domain differentiable field has the corresponding frozen null partial. -/
theorem hasDerivWithinAt_sliceU {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ} (hf : DifferentiableWithinAt ℝ f D (u, v))
    (hmap : ∀ s ∈ I, (s, v) ∈ D) :
    HasDerivWithinAt (fun s => f (s, v)) (partialU D f (u, v)) I u := by
  have hp : HasDerivWithinAt (fun s : ℝ => ((s, v) : ℝ × ℝ)) (1, 0) I u :=
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u v)).hasDerivWithinAt
  simpa only [Function.comp_def, partialU] using hf.hasFDerivWithinAt.comp_hasDerivWithinAt u hp hmap

/-- Graph node LOCEX-POS: the outgoing slice derivative
agrees with the frozen within-domain outgoing partial. -/
theorem hasDerivWithinAt_sliceV {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ} (hf : DifferentiableWithinAt ℝ f D (u, v))
    (hmap : ∀ s ∈ I, (u, s) ∈ D) :
    HasDerivWithinAt (fun s => f (u, s)) (partialV D f (u, v)) I v := by
  have hp : HasDerivWithinAt (fun s : ℝ => ((u, s) : ℝ × ℝ)) (0, 1) I v :=
    ((hasDerivAt_const v u).prodMk (hasDerivAt_id v)).hasDerivWithinAt
  simpa only [Function.comp_def, partialV] using hf.hasFDerivWithinAt.comp_hasDerivWithinAt v hp hmap

/-- Graph node LOCEX-POS: the one-dimensional
mean-value bound, using derivatives only in the open interval. -/
theorem image_sub_le_of_hasDerivAt {f g : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Ioo a b, g x ≤ C) : f b - f a ≤ C * (b - a) := by
  apply Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b) hf
    (fun x hx => (hd x (by simpa only [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' : x ∈ Ioo a b := by simpa only [interior_Icc] using hx
      rw [(hd x hx').deriv]
      exact hg x hx') a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

/-- Graph node LOCEX-POS: the closed centre triangle
is compact, for arbitrary endpoints. -/
theorem isCompact_centreTriangle (a b : ℝ) : IsCompact (centreTriangle a b) := by
  have hc : IsClosed (centreTriangle a b) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc
  intro p hp
  exact ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩

/-- Graph node LOCEX-POS: differentiating the zero
centre radius gives the incoming centre bound in the variable-normalization case. -/
theorem locexPos_centrePartialU {a b a0 : ℝ} (hab : a < b)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (centreTriangle a b))
    (hz : ∀ s ∈ Icc a b, r (s, s) = 0)
    (hv : ∀ s ∈ Icc a b, a0 ≤ partialV (centreTriangle a b) r (s, s))
    {t : ℝ} (ht : t ∈ Icc a b) :
    partialU (centreTriangle a b) r (t, t) ≤ -a0 := by
  have hp : (t, t) ∈ centreTriangle a b := ⟨ht.1, le_rfl, ht.2⟩
  have hdiag : {s : ℝ | (s, s) ∈ centreTriangle a b} = Icc a b := by
    ext s; simp [centreTriangle]
  have hsum' := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    ((hr (t, t) hp).differentiableWithinAt (by norm_num))
    (fun s hs => hz s ⟨hs.1, hs.2.2⟩)
    (by rw [hdiag]; exact uniqueDiffOn_Icc hab t ht)
    (uniqueDiffOn_centreTriangle hab (t, t) hp) hp
  linarith [hv t ht]

/-- Graph node LOCEX-POS: an incoming derivative
bound on the narrower slices yields a radius lower bound on the closed strip. -/
theorem locexPos_radiusLowerOnStrip {a b d c : ℝ} {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (centreTriangle a b))
    (hz : ∀ s ∈ Icc a b, r (s, s) = 0)
    (hdu : ∀ q ∈ centreTriangle a b, q.2 - q.1 < d →
      partialU (centreTriangle a b) r q ≤ -c)
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle a b) (hpd : p.2 - p.1 ≤ d) :
    c * (p.2 - p.1) ≤ r p := by
  have hmap : ∀ s ∈ Icc p.1 p.2, (s, p.2) ∈ centreTriangle a b := by
    intro s hs
    exact ⟨hp.1.trans hs.1, hs.2, hp.2.2⟩
  have hf : ContinuousOn (fun s => r (s, p.2)) (Icc p.1 p.2) :=
    hr.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hmap
  have hd : ∀ s ∈ Ioo p.1 p.2,
      HasDerivAt (fun x => r (x, p.2)) (partialU (centreTriangle a b) r (s, p.2)) s := by
    intro s hs
    exact (hasDerivWithinAt_sliceU
      ((hr (s, p.2) (hmap s ⟨hs.1.le, hs.2.le⟩)).differentiableWithinAt (by norm_num))
      hmap).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hbound := image_sub_le_of_hasDerivAt hp.2.1 hf hd (C := -c) (by
    intro s hs
    exact hdu (s, p.2) (hmap s ⟨hs.1.le, hs.2.le⟩) (by dsimp; linarith [hs.1]))
  rw [hz p.2 ⟨hp.1.trans hp.2.1, hp.2.2⟩] at hbound
  have hpeta : (p.1, p.2) = p := Prod.mk.eta
  rw [hpeta] at hbound
  linarith

/-- Graph node LOCEX-POS: on any nonnegative-radius
strip, the radius equation makes the incoming partial at most its centre value. -/
theorem locexPos_partialUOnStrip {a b d a0 Λ : ℝ} (hab : a < b)
    {r Ω2 : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (centreTriangle a b))
    (hΛ : Λ ≤ 0) (hΩ : ∀ p ∈ centreTriangle a b, 0 ≤ Ω2 p)
    (hw : ∀ p ∈ centreTriangle a b,
      2 * partialU (centreTriangle a b) (partialV (centreTriangle a b) r) p = Λ * Ω2 p * r p)
    (hz : ∀ s ∈ Icc a b, r (s, s) = 0)
    (hv : ∀ s ∈ Icc a b, a0 ≤ partialV (centreTriangle a b) r (s, s))
    (hn : ∀ q ∈ centreTriangle a b, q.2 - q.1 ≤ d → 0 ≤ r q)
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle a b) (hpd : p.2 - p.1 ≤ d) :
    partialU (centreTriangle a b) r p ≤ -a0 := by
  have hD := uniqueDiffOn_centreTriangle hab
  have hru : ContDiffOn ℝ 1 (partialU (centreTriangle a b) r) (centreTriangle a b) :=
    DoubleNull.contDiffOn_partialU (n := 1) hr hD
  have hmap : ∀ s ∈ Icc p.1 p.2, (p.1, s) ∈ centreTriangle a b := by
    intro s hs
    exact ⟨hp.1, hs.1, hs.2.trans hp.2.2⟩
  have hf := hru.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmap
  have hd : ∀ s ∈ Ioo p.1 p.2,
      HasDerivAt (fun x => partialU (centreTriangle a b) r (p.1, x))
        (partialV (centreTriangle a b) (partialU (centreTriangle a b) r) (p.1, s)) s := by
    intro s hs
    exact (hasDerivWithinAt_sliceV
      ((hru (p.1, s) (hmap s ⟨hs.1.le, hs.2.le⟩)).differentiableWithinAt (by norm_num))
      hmap).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hbound := image_sub_le_of_hasDerivAt hp.2.1 hf hd (C := 0) (by
    intro s hs
    have hq := hmap s ⟨hs.1.le, hs.2.le⟩
    have hcomm := DoubleNull.partialU_partialV_comm hr hD hq
      (mem_closure_interior_centreTriangle hab hq)
    have hwr := hw (p.1, s) hq
    have hnq := hn (p.1, s) hq (by dsimp; linarith [hs.2])
    have hsign : Λ * Ω2 (p.1, s) * r (p.1, s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hΛ (hΩ _ hq)) hnq
    rw [hcomm] at hwr
    linarith)
  dsimp only [Function.comp_def, id_eq] at hbound
  have hc := locexPos_centrePartialU hab hr hz hv
    (show p.1 ∈ Icc a b from ⟨hp.1, hp.2.1.trans hp.2.2⟩)
  have hpeta : (p.1, p.2) = p := Prod.mk.eta
  rw [hpeta] at hbound
  linarith

/-- Graph node LOCEX-POS (POS′): on a nondegenerate
centre triangle, a positive lower bound for the centre outgoing partial forces the
incoming partial bound and radius bound, independently of the triangle width. -/
theorem locexPos_lowerBounds {a b a0 Λ : ℝ} (hab : a < b) (ha0 : 0 < a0)
    {r Ω2 : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (centreTriangle a b))
    (hΛ : Λ ≤ 0) (hΩ : ∀ p ∈ centreTriangle a b, 0 ≤ Ω2 p)
    (hw : ∀ p ∈ centreTriangle a b,
      2 * partialU (centreTriangle a b) (partialV (centreTriangle a b) r) p = Λ * Ω2 p * r p)
    (hz : ∀ s ∈ Icc a b, r (s, s) = 0)
    (hv : ∀ s ∈ Icc a b, a0 ≤ partialV (centreTriangle a b) r (s, s)) :
    ∀ p ∈ centreTriangle a b,
      partialU (centreTriangle a b) r p ≤ -a0 ∧ a0 * (p.2 - p.1) ≤ r p := by
  have hD := uniqueDiffOn_centreTriangle hab
  have hru : ContinuousOn (partialU (centreTriangle a b) r) (centreTriangle a b) :=
    (DoubleNull.contDiffOn_partialU (n := 1) hr hD).continuousOn
  let B := centreTriangle a b ∩ {p | -a0 / 2 ≤ partialU (centreTriangle a b) r p}
  have hBc : IsCompact B := by
    apply (isCompact_centreTriangle a b).of_isClosed_subset
      (hru.preimage_isClosed_of_isClosed (isCompact_centreTriangle a b).isClosed isClosed_Ici)
    exact inter_subset_left
  have hBempty : B = ∅ := by
    by_contra hne
    obtain ⟨q, hq, hmin⟩ := hBc.exists_isMinOn (nonempty_iff_ne_empty.mpr hne)
      ((continuous_snd.sub continuous_fst).continuousOn)
    have hsmall : ∀ z ∈ centreTriangle a b, z.2 - z.1 < q.2 - q.1 →
        partialU (centreTriangle a b) r z ≤ -(a0 / 2) := by
      intro z hz hzw
      have hnz : z ∉ B := by
        intro hzb
        exact (not_le_of_gt hzw) (hmin hzb)
      have hlt : partialU (centreTriangle a b) r z < -a0 / 2 := by
        by_contra hnlt
        exact hnz ⟨hz, le_of_not_gt hnlt⟩
      linarith
    have hn : ∀ z ∈ centreTriangle a b, z.2 - z.1 ≤ q.2 - q.1 → 0 ≤ r z := by
      intro z hzt hzw
      have hrl := locexPos_radiusLowerOnStrip hr hz hsmall hzt hzw
      have hprod : 0 ≤ a0 / 2 * (z.2 - z.1) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hzt.2.1)
      linarith
    have hu := locexPos_partialUOnStrip hab hr hΛ hΩ hw hz hv hn hq.1 le_rfl
    have hbad := hq.2
    dsimp at hbad
    linarith
  have hnegative : ∀ z ∈ centreTriangle a b,
      partialU (centreTriangle a b) r z ≤ -(a0 / 2) := by
    intro z hz
    have hnz : z ∉ B := by rw [hBempty]; exact notMem_empty z
    have hlt : partialU (centreTriangle a b) r z < -a0 / 2 := by
      by_contra hnlt
      exact hnz ⟨hz, le_of_not_gt hnlt⟩
    linarith
  have hn : ∀ z ∈ centreTriangle a b, z.2 - z.1 ≤ b - a → 0 ≤ r z := by
    intro z hzt hzw
    have hrl := locexPos_radiusLowerOnStrip hr hz (fun z hz _ => hnegative z hz) hzt hzw
    have hprod : 0 ≤ a0 / 2 * (z.2 - z.1) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hzt.2.1)
    linarith
  have hu : ∀ z ∈ centreTriangle a b, partialU (centreTriangle a b) r z ≤ -a0 := by
    intro z hzt
    exact locexPos_partialUOnStrip hab hr hΛ hΩ hw hz hv hn hzt (by linarith [hzt.1, hzt.2.2])
  intro p hp
  refine ⟨hu p hp, ?_⟩
  exact locexPos_radiusLowerOnStrip hr hz (fun z hz _ => hu z hz) hp
    (d := b - a) (by linarith [hp.1, hp.2.2])

/-- Graph node LOCEX-POS: positive centre
normalization excludes a degenerate nonempty triangle under within-domain derivatives. -/
theorem locexPos_triangle_nontrivial {a b a0 : ℝ} (ha0 : 0 < a0)
    {r : ℝ × ℝ → ℝ}
    (hv : ∀ s ∈ Icc a b, a0 ≤ partialV (centreTriangle a b) r (s, s))
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle a b) : a < b := by
  by_contra hnot
  have hab : a = b := by linarith [hp.1, hp.2.1, hp.2.2]
  have hset : centreTriangle a b = {(a, a)} := by
    ext q
    simp only [centreTriangle, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro hq
      ext <;> dsimp <;> linarith [hq.1, hq.2.1, hq.2.2]
    · rintro rfl
      exact ⟨le_rfl, le_rfl, hab.le⟩
  have hv' := hv a ⟨le_rfl, hab.le⟩
  have hzero : partialV (centreTriangle a b) r (a, a) = 0 := by
    rw [hset]
    unfold partialV
    rw [fderivWithin_zero_of_not_accPt (by rw [accPt_principal_iff_nhdsWithin]; simp)]
    rfl
  rw [hzero] at hv'
  linarith

/-- Graph node LOCEX-POS (review C1): nonnegative
radius and the wave equation also force the outgoing partial lower bound. -/
theorem locexPos_partialV_lowerBound {a b a0 Λ : ℝ} (hab : a < b)
    {r Ω2 : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (centreTriangle a b))
    (hΛ : Λ ≤ 0) (hΩ : ∀ p ∈ centreTriangle a b, 0 ≤ Ω2 p)
    (hw : ∀ p ∈ centreTriangle a b,
      2 * partialU (centreTriangle a b) (partialV (centreTriangle a b) r) p = Λ * Ω2 p * r p)
    (hv : ∀ s ∈ Icc a b, a0 ≤ partialV (centreTriangle a b) r (s, s))
    (hn : ∀ p ∈ centreTriangle a b, 0 ≤ r p)
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle a b) :
    a0 ≤ partialV (centreTriangle a b) r p := by
  have hD := uniqueDiffOn_centreTriangle hab
  have hrv : ContDiffOn ℝ 1 (partialV (centreTriangle a b) r) (centreTriangle a b) :=
    DoubleNull.contDiffOn_partialV (n := 1) hr hD
  have hmap : ∀ s ∈ Icc p.1 p.2, (s, p.2) ∈ centreTriangle a b := by
    intro s hs
    exact ⟨hp.1.trans hs.1, hs.2, hp.2.2⟩
  have hf := hrv.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hmap
  have hd : ∀ s ∈ Ioo p.1 p.2,
      HasDerivAt (fun x => partialV (centreTriangle a b) r (x, p.2))
        (partialU (centreTriangle a b) (partialV (centreTriangle a b) r) (s, p.2)) s := by
    intro s hs
    exact (hasDerivWithinAt_sliceU
      ((hrv (s, p.2) (hmap s ⟨hs.1.le, hs.2.le⟩)).differentiableWithinAt (by norm_num))
      hmap).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hbound := image_sub_le_of_hasDerivAt hp.2.1 hf hd (C := 0) (by
    intro s hs
    have hq := hmap s ⟨hs.1.le, hs.2.le⟩
    have hwr := hw (s, p.2) hq
    have hsign : Λ * Ω2 (s, p.2) * r (s, p.2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hΛ (hΩ _ hq)) (hn _ hq)
    linarith)
  dsimp only [Function.comp_def, id_eq] at hbound
  have hc := hv p.2 ⟨hp.1.trans hp.2.1, hp.2.2⟩
  change partialV (centreTriangle a b) r (p.2, p.2) -
    partialV (centreTriangle a b) r p ≤ 0 * (p.2 - p.1) at hbound
  linarith

/-- Graph node LOCEX-POS ( and review C1): a positive
centre outgoing lower bound gives both null derivative bounds, the radius lower
bound, strict positivity off the centre, and the radial derivative bound. -/
theorem locexPos_of_centreLowerBound {a b a0 Λ : ℝ} (ha0 : 0 < a0)
    {r Ω2 : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (centreTriangle a b))
    (hΛ : Λ ≤ 0) (_hΩc : ContinuousOn Ω2 (centreTriangle a b))
    (hΩ : ∀ p ∈ centreTriangle a b, 0 ≤ Ω2 p)
    (hw : ∀ p ∈ centreTriangle a b,
      2 * partialU (centreTriangle a b) (partialV (centreTriangle a b) r) p = Λ * Ω2 p * r p)
    (hz : ∀ s ∈ Icc a b, r (s, s) = 0)
    (hv : ∀ s ∈ Icc a b, a0 ≤ partialV (centreTriangle a b) r (s, s)) :
    ∀ p ∈ centreTriangle a b,
      partialU (centreTriangle a b) r p ≤ -a0 ∧
      a0 * (p.2 - p.1) ≤ r p ∧
      a0 ≤ partialV (centreTriangle a b) r p ∧
      2 * a0 ≤ partialV (centreTriangle a b) r p - partialU (centreTriangle a b) r p ∧
      (p.1 < p.2 → 0 < r p) := by
  intro p hp
  have hab := locexPos_triangle_nontrivial ha0 hv hp
  have hb := locexPos_lowerBounds hab ha0 hr hΛ hΩ hw hz hv
  have hn : ∀ q ∈ centreTriangle a b, 0 ≤ r q := by
    intro q hq
    exact (mul_nonneg ha0.le (sub_nonneg.mpr hq.2.1)).trans (hb q hq).2
  have hu := (hb p hp).1
  have hl := (hb p hp).2
  have hv' := locexPos_partialV_lowerBound hab hr hΛ hΩ hw hv hn hp
  refine ⟨hu, hl, hv', by linarith, ?_⟩
  intro hlt
  exact (mul_pos ha0 (sub_pos.mpr hlt)).trans_le hl

/-- Graph node LOCEX-POS (review C1): a C² radius
with centre outgoing derivative one half and nonpositive cosmological constant
has the stated uniform bounds on the entire closed triangle. -/
theorem locexPos {a b Λ : ℝ} {r Ω2 : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (centreTriangle a b)) (hΛ : Λ ≤ 0)
    (hΩc : ContinuousOn Ω2 (centreTriangle a b))
    (hΩ : ∀ p ∈ centreTriangle a b, 0 ≤ Ω2 p)
    (hw : ∀ p ∈ centreTriangle a b,
      2 * partialU (centreTriangle a b) (partialV (centreTriangle a b) r) p = Λ * Ω2 p * r p)
    (hz : ∀ s ∈ Icc a b, r (s, s) = 0)
    (hv : ∀ s ∈ Icc a b, partialV (centreTriangle a b) r (s, s) = 1 / 2) :
    ∀ p ∈ centreTriangle a b,
      partialU (centreTriangle a b) r p ≤ -1 / 2 ∧
      (p.2 - p.1) / 2 ≤ r p ∧
      1 / 2 ≤ partialV (centreTriangle a b) r p ∧
      1 ≤ DoubleNull.partialRho (centreTriangle a b) r p ∧
      (p.1 < p.2 → 0 < r p) := by
  have hh := locexPos_of_centreLowerBound (a0 := 1 / 2) (by norm_num)
    hr hΛ hΩc hΩ hw hz (fun s hs => (hv s hs).ge)
  intro p hp
  rcases hh p hp with ⟨hu, hl, hv', hρ, hpos⟩
  refine ⟨by linarith, by linarith, hv', ?_, hpos⟩
  unfold DoubleNull.partialRho
  linarith

/-- Graph node LOCEX-POS, POS′ ( and review C1):
for continuous centre normalization α(s) ≥ a₀ > 0, the full bounds hold with
one half replaced by a₀ and radial bound 2a₀, with no width restriction. -/
theorem locexPos_variable {a b a0 Λ : ℝ} {r Ω2 : ℝ × ℝ → ℝ} {α : ℝ → ℝ}
    (ha0 : 0 < a0) (_hα : ContinuousOn α (Icc a b))
    (hα0 : ∀ s ∈ Icc a b, a0 ≤ α s)
    (hr : ContDiffOn ℝ 2 r (centreTriangle a b)) (hΛ : Λ ≤ 0)
    (hΩc : ContinuousOn Ω2 (centreTriangle a b))
    (hΩ : ∀ p ∈ centreTriangle a b, 0 ≤ Ω2 p)
    (hw : ∀ p ∈ centreTriangle a b,
      2 * partialU (centreTriangle a b) (partialV (centreTriangle a b) r) p = Λ * Ω2 p * r p)
    (hz : ∀ s ∈ Icc a b, r (s, s) = 0)
    (hv : ∀ s ∈ Icc a b, partialV (centreTriangle a b) r (s, s) = α s) :
    ∀ p ∈ centreTriangle a b,
      partialU (centreTriangle a b) r p ≤ -a0 ∧
      2 * a0 * ((p.2 - p.1) / 2) ≤ r p ∧
      a0 ≤ partialV (centreTriangle a b) r p ∧
      2 * a0 ≤ DoubleNull.partialRho (centreTriangle a b) r p ∧
      (p.1 < p.2 → 0 < r p) := by
  have hh := locexPos_of_centreLowerBound ha0 hr hΛ hΩc hΩ hw hz
    (fun s hs => by rw [hv s hs]; exact hα0 s hs)
  intro p hp
  rcases hh p hp with ⟨hu, hl, hv', hρ, hpos⟩
  refine ⟨hu, ?_, hv', hρ, hpos⟩
  nlinarith

end CriticalCollapse.LocPos
