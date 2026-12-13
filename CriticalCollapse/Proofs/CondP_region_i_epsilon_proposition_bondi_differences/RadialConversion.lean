module

public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.Gt36.BondiInverse
public import CriticalCollapse.Proofs.Cont180.DnAlgebra2

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2, BCL): the three numerical
radial conversion bounds with the source constants 4,16,64,768,256,3072. -/
private theorem bcl_algebra {p h j a b d : ℝ} (hp : 1/4 ≤ p) :
    |a / p| ≤ 4 * |a| ∧
    |b / p^2 - h*a / p^3| ≤ 16*|b| + 64*|h| *|a| ∧
    |d / p^3 - 3*h*b / p^4 - j*a / p^4 + 3*h^2*a / p^5| ≤
      64*|d| + 768*|h| *|b| + 256*|j| *|a| + 3072*|h|^2*|a| := by
  have hp0 : 0 < p := by linarith
  have hi : p⁻¹ ≤ 4 := by
    have hh := (inv_le_inv₀ hp0 (by norm_num : (0 : ℝ) < 1/4)).2 hp
    norm_num at hh
    exact hh
  have hi0 : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
  have hpow (k : ℕ) : p⁻¹^k ≤ (4 : ℝ)^k := pow_le_pow_left₀ hi0 hi k
  have term (x : ℝ) (k : ℕ) : |x / p^k| ≤ |x| * (4 : ℝ)^k := by
    rw [abs_div, abs_pow, abs_of_pos hp0, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (hpow k) (abs_nonneg x)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_one, mul_comm] using term a 1
  · calc
      _ ≤ |b / p^2| + |h*a / p^3| := abs_sub _ _
      _ ≤ |b| * 4^2 + |h*a| * 4^3 := add_le_add (term b 2) (term (h*a) 3)
      _ = _ := by rw [abs_mul]; ring
  · have hh := abs_sub (d/p^3) (3*h*b/p^4)
    have hj := abs_sub (d/p^3 - 3*h*b/p^4) (j*a/p^4)
    have hd := abs_add_le (d/p^3 - 3*h*b/p^4 - j*a/p^4) (3*h^2*a/p^5)
    have hall : |d/p^3 - 3*h*b/p^4 - j*a/p^4 + 3*h^2*a/p^5| ≤
        |d/p^3| + |3*h*b/p^4| + |j*a/p^4| + |3*h^2*a/p^5| := by linarith
    calc
      _ ≤ |d/p^3| + |3*h*b/p^4| + |j*a/p^4| + |3*h^2*a/p^5| := hall
      _ ≤ |d| *4^3 + |3*h*b| *4^4 + |j*a| *4^4 + |3*h^2*a| *4^5 :=
        add_le_add (add_le_add (add_le_add (term d 3) (term (3*h*b) 4))
          (term (j*a) 4)) (term (3*h^2*a) 5)
      _ = _ := by simp only [abs_mul, abs_pow]; norm_num; ring

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2): second radial conversion
for frozen spacetime derivatives on the actual Bondi image. This is the
chain rule at every point, including the source boundary. -/
private theorem bondiRadial_second_pullback {D : Set (ℝ × ℝ)} {r f F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hB : UniqueDiffOn ℝ (Gt36.bondiMap r '' D))
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hF : ContDiffOn ℝ 2 F (Gt36.bondiMap r '' D))
    (heq : EqOn (fun q => F (Gt36.bondiMap r q)) f D)
    (hP : ∀ q ∈ D, partialV D r q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (Gt36.bondiMap r '' D) (partialV (Gt36.bondiMap r '' D) F) (Gt36.bondiMap r p) =
      partialV D (partialV D f) p/(partialV D r p)^2-
      partialV D (partialV D r) p*partialV D f p/(partialV D r p)^3 := by
  let B := Gt36.bondiMap r '' D
  have e1 : EqOn (fun q => partialV B F (Gt36.bondiMap r q))
      (fun q => partialV D f q/partialV D r q) D := by
    intro q hq
    have H := (Gt36.gt36_conversion_identities hD hq
      (hr.differentiableOn (by norm_num) q hq)
      (hF.differentiableOn (by norm_num) _ (mem_image_of_mem _ hq)) (hP q hq)).1
    rwa [partialV_congr heq hq] at H
  have hFr : ContDiffOn ℝ 1 (partialV B F) B := contDiffOn_partialV hF hB
  have H := (Gt36.gt36_chain_rule hD hp
    (hr.differentiableOn (by norm_num) p hp)
    (hFr.differentiableOn (by norm_num) _ (mem_image_of_mem _ hp))).2
  rw [partialV_congr e1 hp, Cont180.partialV_div' (hD p hp) (hP p hp)
    (differentiableWithinAt_partialV hf hD hp)
    (differentiableWithinAt_partialV hr hD hp)] at H
  have hPn := hP p hp
  dsimp only [B] at H
  field_simp
  field_simp at H
  nlinarith only [H]

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2): third radial conversion
uses finite C3 fields and radius, and genuine within-domain derivatives
on both coordinate images. -/
private theorem bondiRadial_third_pullback {D : Set (ℝ × ℝ)} {r f F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hB : UniqueDiffOn ℝ (Gt36.bondiMap r '' D))
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (hF : ContDiffOn ℝ 3 F (Gt36.bondiMap r '' D))
    (heq : EqOn (fun q => F (Gt36.bondiMap r q)) f D)
    (hP : ∀ q ∈ D, partialV D r q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (Gt36.bondiMap r '' D)
      (partialV (Gt36.bondiMap r '' D) (partialV (Gt36.bondiMap r '' D) F)) (Gt36.bondiMap r p) =
      partialV D (partialV D (partialV D f)) p/(partialV D r p)^3-
      3*partialV D (partialV D r) p*partialV D (partialV D f) p/(partialV D r p)^4-
      partialV D (partialV D (partialV D r)) p*partialV D f p/(partialV D r p)^4+
      3*(partialV D (partialV D r) p)^2*partialV D f p/(partialV D r p)^5 := by
  let B := Gt36.bondiMap r '' D
  let P := partialV D r
  let a := partialV D f
  let h := partialV D P
  let b := partialV D a
  have e2 : EqOn (fun q => partialV B (partialV B F) (Gt36.bondiMap r q))
      (fun q => b q/(P q)^2-h q*a q/(P q)^3) D := by
    intro q hq
    exact bondiRadial_second_pullback hD hB (hr.of_le (by norm_num))
      (hf.of_le (by norm_num)) (hF.of_le (by norm_num)) heq hP hq
  have hF1 : ContDiffOn ℝ 2 (partialV B F) B := contDiffOn_partialV hF hB
  have hF2 : ContDiffOn ℝ 1 (partialV B (partialV B F)) B := contDiffOn_partialV hF1 hB
  have dP := differentiableWithinAt_partialV (hr.of_le (by norm_num)) hD hp
  have da := differentiableWithinAt_partialV (hf.of_le (by norm_num)) hD hp
  have dh := differentiableWithinAt_partialV (contDiffOn_partialV hr hD) hD hp
  have db := differentiableWithinAt_partialV (contDiffOn_partialV hf hD) hD hp
  have hPn : P p ≠ 0 := hP p hp
  have hp2 := partialV_eq_of_hasFDerivWithinAt (dP.hasFDerivWithinAt.pow 2) (hD p hp)
  have hp3 := partialV_eq_of_hasFDerivWithinAt (dP.hasFDerivWithinAt.pow 3) (hD p hp)
  simp only [smul_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,pow_one,
    Nat.reduceSub] at hp2 hp3
  change partialV D (fun q => (P q)^2) p = 2*P p*h p at hp2
  change partialV D (fun q => (P q)^3) p = 3*(P p)^2*h p at hp3
  have d1 : DifferentiableWithinAt ℝ (fun q => b q/(P q)^2) D p :=
    Cont180.dwa_div db (dP.pow 2) (pow_ne_zero 2 hPn)
  have d2 : DifferentiableWithinAt ℝ (fun q => h q*a q/(P q)^3) D p :=
    Cont180.dwa_div (dh.mul da) (dP.pow 3) (pow_ne_zero 3 hPn)
  have H := (Gt36.gt36_chain_rule hD hp (hr.differentiableOn (by norm_num) p hp)
    (hF2.differentiableOn (by norm_num) _ (mem_image_of_mem _ hp))).2
  rw [partialV_congr e2 hp,
    partialV_sub (hD p hp) d1 d2,
    Cont180.partialV_div' (f := b) (g := fun q => (P q)^2)
      (hD p hp) (pow_ne_zero 2 hPn) db (dP.pow 2),
    Cont180.partialV_div' (f := fun q => h q*a q) (g := fun q => (P q)^3)
      (hD p hp) (pow_ne_zero 3 hPn) (dh.mul da) (dP.pow 3),
    partialV_mul (hD p hp) dh da,hp2,hp3] at H
  dsimp only [B,P,a,h,b] at H hPn ⊢
  field_simp
  field_simp at H
  nlinarith only [H]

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

/-- Radial conversion on a Bondi image with a regular inverse. -/
theorem bcl_on_bondiImage {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D)
    (hi : InjOn (Gt36.bondiMap r) D)
    (hinv : ContDiffOn ℝ 3 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D))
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
        64*|d|+768*|h| *|b|+256*|j| *|a|+3072*|h|^2*|a| := by
  intro chart B F
  have hv : ∀ p ∈ D, 0 < partialV D r p := fun p hp => by linarith only [hP p hp]
  have hB := bondiImage_uniqueDiffOn hD (hr.differentiableOn (by norm_num))
    (fun p hp => (hv p hp).ne')
  have hmap := (surjOn_image chart D).mapsTo_invFunOn
  have hF : ContDiffOn ℝ 3 F B := hf.comp hinv hmap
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
  refine ⟨heq hp,e1,e2,e3,?_,?_,?_⟩
  · rw [e1]; exact (bcl_algebra (a := a) (b := b) (d := d) (h := h) (j := j) (hP p hp)).1
  · rw [e2]; exact (bcl_algebra (a := a) (b := b) (d := d) (h := h) (j := j) (hP p hp)).2.1
  · rw [e3]; exact (bcl_algebra (a := a) (b := b) (d := d) (h := h) (j := j) (hP p hp)).2.2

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
        64*|d|+768*|h| *|b|+256*|j| *|a|+3072*|h|^2*|a| := by
  have hv : ∀ p ∈ D, 0 < partialV D r p := fun p hp => by linarith only [hP p hp]
  have hc := Gt36.gt36_compact_chart hD hcompact hsections hr hv
  exact bcl_on_bondiImage hD hc.1.injOn hc.2.2.2.2 hr hf hP

/-- The one-null conversions on a Bondi image with a regular inverse. -/
theorem bondi_oneN_on_image {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D)
    (hi : InjOn (Gt36.bondiMap r) D)
    (hinv : ContDiffOn ℝ 3 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D))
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
  have hB := bondiImage_uniqueDiffOn hD (hr.differentiableOn (by norm_num))
    (fun p hp => (hP p hp).ne')
  have hmap : MapsTo inv B D := (surjOn_image chart D).mapsTo_invFunOn
  have hF : ContDiffOn ℝ 3 F B := hf.comp hinv hmap
  have hbar : ContDiffOn ℝ 2 bar B :=
    (contDiffOn_const.mul (contDiffOn_partialU (n := 2) hr hD)).comp
      (hinv.of_le (by norm_num)) hmap
  have hN : ContDiffOn ℝ 2 N B :=
    (contDiffOn_partialU (n := 2) hF hB).sub
      ((contDiffOn_const.mul hbar).mul (contDiffOn_partialV (n := 2) hF hB))
  have heq : EqOn (fun q => N (chart q)) (partialU D f) D := by
    intro q hq
    have hval : bar (chart q) = -2*partialU D r q :=
      congrArg (fun p => -2*partialU D r p) (hi.leftInvOn_invFunOn hq)
    have hconversion := BondiConv2.bondiNConversion_of_inputs hD hq
      (hr.differentiableOn (by norm_num) q hq)
      (hF.differentiableOn (by norm_num) _ (mem_image_of_mem chart hq)) hval
    exact hconversion.trans (partialU_congr
      (fun x hx => congrArg f (hi.leftInvOn_invFunOn hx)) hq)
  refine ⟨hN,?_⟩
  intro p hp
  have H := (Gt36.gt36_conversion_identities hD hp
    (hr.differentiableOn (by norm_num) p hp)
    (hN.differentiableOn (by norm_num) _ (mem_image_of_mem chart hp)) (hP p hp).ne').1
  rw [partialV_congr heq hp] at H
  exact ⟨heq hp,H,bondiRadial_second_pullback hD hB (hr.of_le (by norm_num))
    (contDiffOn_partialU (n := 2) hf hD) hN heq (fun p hp => (hP p hp).ne') hp⟩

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
  have hc := Gt36.gt36_compact_chart hD hcompact hsections hr hP
  exact bondi_oneN_on_image hD hc.1.injOn hc.2.2.2.2 hr hf hP

end CriticalCollapse.Cond
