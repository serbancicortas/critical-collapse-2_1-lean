module

public import CriticalCollapse.Proofs.RiEps.BondiRadialChart

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2): the Bondi image has
unique within-domain derivatives whenever the source does and r_v is
nonzero. This includes closed boundary and centre points. -/
theorem bondiImage_uniqueDiffOn {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : DifferentiableOn ℝ r D)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) :
    UniqueDiffOn ℝ (Gt36.bondiMap r '' D) := by
  classical
  let e : (ℝ × ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun p =>
    if h : partialV D r p ≠ 0 then
      Gt36.bondiDifferentialEquiv (partialU D r p) (partialV D r p) h
    else ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have he : ∀ p ∈ D, HasFDerivWithinAt (Gt36.bondiMap r)
      (e p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) D p := by
    intro p hp
    dsimp [e]
    rw [dite_eq_left (hv p hp)]
    change HasFDerivWithinAt (Gt36.bondiMap r)
      (Gt36.bondiDifferential (partialU D r p) (partialV D r p)) D p
    have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
      (hr p hp).hasFDerivWithinAt
    change HasFDerivWithinAt (Gt36.bondiMap r) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (fderivWithin ℝ r D p)) D p at hd
    rw [Calc.fderivWithin_eq_partials] at hd
    exact hd
  exact hD.image he (fun p _ => (e p).surjective.denseRange)

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2): BCL on the actual
compact two-dimensional Bondi image, including exact cubic conversion,
its numerical bound and its weighted bound. The inverse and transported
field regularity are constructed from the source. -/
theorem bcl_on_compactBondiImage {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcompact : IsCompact D)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (hP : ∀ p ∈ D, 1/4 ≤ partialV D r p) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let F := fun q => f (Function.invFunOn chart D q)
    ContDiffOn ℝ 3 F B ∧ ∀ p ∈ D,
      let P := partialV D r p
      let h := partialV D (partialV D r) p
      let j := partialV D (partialV D (partialV D r)) p
      let a := partialV D f p
      let b := partialV D (partialV D f) p
      let d := partialV D (partialV D (partialV D f)) p
      F (chart p) = f p ∧
      partialV B F (chart p) = a/P ∧
      partialV B (partialV B F) (chart p) = b/P^2-h*a/P^3 ∧
      partialV B (partialV B (partialV B F)) (chart p) =
        d/P^3-3*h*b/P^4-j*a/P^4+3*h^2*a/P^5 ∧
      |partialV B F (chart p)| ≤ 4*|a| ∧
      |partialV B (partialV B F) (chart p)| ≤ 16*|b|+64*|h| *|a| ∧
      |partialV B (partialV B (partialV B F)) (chart p)| ≤
        64*|d|+768*|h| *|b|+256*|j| *|a|+3072*|h|^2*|a| ∧
      (∀ R M w V : ℝ, 0 < V → 0 ≤ R → 0 ≤ M → 0 ≤ w →
        |h| ≤ R/V → |j| ≤ R/V^2 →
        |a| ≤ M*w/V → |b| ≤ M*w/V^2 → |d| ≤ M*w/V^3 →
        |partialV B F (chart p)| ≤ 4*M*w/V ∧
        |partialV B (partialV B F) (chart p)| ≤ (16+64*R)*M*w/V^2 ∧
        |partialV B (partialV B (partialV B F)) (chart p)| ≤
          (64+1024*R+3072*R^2)*M*w/V^3) := by
  intro chart B F
  have hv : ∀ p ∈ D, 0 < partialV D r p := fun p hp => by linarith only [hP p hp]
  have hc := Gt36.gt36_compact_chart hD hcompact hsections hr hv
  have hi := hc.1.injOn
  have hB := bondiImage_uniqueDiffOn hD (hr.differentiableOn (by norm_num))
    (fun p hp => (hv p hp).ne')
  have hmap := (surjOn_image chart D).mapsTo_invFunOn
  have hF : ContDiffOn ℝ 3 F B := hf.comp hc.2.2.2.2 hmap
  have heq : EqOn (fun q => F (chart q)) f D :=
    fun q hq => congrArg f (hi.leftInvOn_invFunOn hq)
  refine ⟨hF,?_⟩
  intro p hp P h j a b d
  have e1 := (Gt36.gt36_conversion_identities hD hp
    (hr.differentiableOn (by norm_num) p hp)
    (hF.differentiableOn (by norm_num) _ (mem_image_of_mem chart hp)) (hv p hp).ne').1
  rw [partialV_congr heq hp] at e1
  have e2 := bondiRadial_second_pullback hD hB (hr.of_le (by norm_num))
    (hf.of_le (by norm_num)) (hF.of_le (by norm_num)) heq (fun p hp => (hv p hp).ne') hp
  have e3 := bondiRadial_third_pullback hD hB hr hf hF heq (fun p hp => (hv p hp).ne') hp
  refine ⟨heq hp,e1,e2,e3,?_,?_,?_,?_⟩
  · rw [e1]; exact (bcl_algebra (a := a) (b := b) (d := d) (h := h) (j := j) (hP p hp)).1
  · rw [e2]; exact (bcl_algebra (a := a) (b := b) (d := d) (h := h) (j := j) (hP p hp)).2.1
  · rw [e3]; exact (bcl_algebra (a := a) (b := b) (d := d) (h := h) (j := j) (hP p hp)).2.2
  · intro R M w V hV hR hM hw hh hj ha hb hd
    rw [e1,e2,e3]
    exact bcl_weighted_algebra (hP p hp) hV hR hM hw hh hj ha hb hd

/-- Graph nodes RIE-BC3/RIE-BCU (RIEPS-CLOSE §5.2;
 §4): all three actual radial/one-n conversions.
The null field and its C2 regularity are constructed from the inverse
chart; no null-to-coordinate identity is assumed. -/
theorem bondi_oneN_on_compactImage {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcompact : IsCompact D)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (hP : ∀ p ∈ D, 0 < partialV D r p) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    let F := fun q => f (inv q)
    let bar := fun q => -2*partialU D r (inv q)
    let N := fun q => BondiConv2.bondiN B (bar q) F q
    ContDiffOn ℝ 2 N B ∧ ∀ p ∈ D,
      N (chart p) = partialU D f p ∧
      partialV B N (chart p) = partialV D (partialU D f) p/partialV D r p ∧
      partialV B (partialV B N) (chart p) =
        partialV D (partialV D (partialU D f)) p/(partialV D r p)^2-
        partialV D (partialV D r) p*partialV D (partialU D f) p/(partialV D r p)^3 := by
  intro chart B inv F bar N
  have hc := Gt36.gt36_compact_chart hD hcompact hsections hr hP
  have hB := bondiImage_uniqueDiffOn hD (hr.differentiableOn (by norm_num))
    (fun p hp => (hP p hp).ne')
  have hmap : MapsTo inv B D := (surjOn_image chart D).mapsTo_invFunOn
  have hF : ContDiffOn ℝ 3 F B := hf.comp hc.2.2.2.2 hmap
  have hbar : ContDiffOn ℝ 2 bar B :=
    (contDiffOn_const.mul (contDiffOn_partialU (n := 2) hr hD)).comp
      (hc.2.2.2.2.of_le (by norm_num)) hmap
  have hN : ContDiffOn ℝ 2 N B :=
    (contDiffOn_partialU (n := 2) hF hB).sub
      ((contDiffOn_const.mul hbar).mul (contDiffOn_partialV (n := 2) hF hB))
  have heq : EqOn (fun q => N (chart q)) (partialU D f) D := by
    intro q hq
    have hval : bar (chart q) = -2*partialU D r q :=
      congrArg (fun p => -2*partialU D r p) (hc.1.injOn.leftInvOn_invFunOn hq)
    dsimp only [N]
    rw [hval]
    exact (bondiField_first_of_chart hD hc.1.injOn hq
      (hr.differentiableOn (by norm_num) q hq) (hP q hq).ne'
      (hF.differentiableOn (by norm_num) _ (mem_image_of_mem chart hq))).2.2
  refine ⟨hN,?_⟩
  intro p hp
  have H := (Gt36.gt36_conversion_identities hD hp
    (hr.differentiableOn (by norm_num) p hp)
    (hN.differentiableOn (by norm_num) _ (mem_image_of_mem chart hp)) (hP p hp).ne').1
  rw [partialV_congr heq hp] at H
  exact ⟨heq hp,H,bondiRadial_second_pullback hD hB (hr.of_le (by norm_num))
    (contDiffOn_partialU (n := 2) hf hD) hN heq (fun p hp => (hP p hp).ne') hp⟩

end CriticalCollapse.RiEps
