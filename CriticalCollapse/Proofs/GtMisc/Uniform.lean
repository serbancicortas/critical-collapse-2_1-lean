module

public import CriticalCollapse.Proofs.GtMisc.FirstOrder

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set DoubleNull

/--: the explicit final bound from geometric,
scalar and edge first-order bounds; independent of the solution and the point. -/
noncomputable def closingConstant (Λ U V G P A₀ Aᵤ Aᵥ Aφ : ℝ) : ℝ :=
  let B := P^2 + |Λ| / 2*G
  let W₁ := Aᵤ+Aᵥ+(U+V)*B
  let W₀ := A₀+U*W₁
  let R₂ := W₁*G+G*P^2
  let P₀ := Aφ+U*P
  1+G+P+W₀+W₁+Real.exp W₀+R₂+P₀

/-- Graph node GT-22#first-order-bounds:
parameter-uniform final transport closure with the explicit constant, recording
all allowed boundary dependence. These intermediate bounds are derived for
actual developments by the geometric and scalar estimates. -/
theorem gt22_boundsFromParameters {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ G P A₀ Aᵤ Aᵥ Aφ : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hG : 0 < G) (hP : 0 < P) (hA₀ : 0 < A₀) (hAᵤ : 0 < Aᵤ)
    (hAᵥ : 0 < Aᵥ) (hAφ : 0 < Aφ)
    (hgeom : ∀ p ∈ S, r p ≤ G ∧ |partialU D r p| ≤ G ∧ |partialV D r p| ≤ G ∧ Ω2 p ≤ G)
    (hscalar : ∀ p ∈ S, |partialU D φ p| + |partialV D φ p| ≤ P)
    (hA₀b : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |Real.log (Ω2 p)| ≤ A₀)
    (hAᵤb : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |partialU D (fun q => Real.log (Ω2 q)) p| ≤ Aᵤ)
    (hAᵥb : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |partialV D (fun q => Real.log (Ω2 q)) p| ≤ Aᵥ)
    (hAφb : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |φ p| ≤ Aφ) :
    FirstOrderBound D S (closingConstant Λ (u₂-u₁) (v₂-v₁) G P A₀ Aᵤ Aᵥ Aφ) Ω2 r φ := by
  have hs := hdev.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hs.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le hk2
  have hω2 : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) D :=
    (hs.2.2.1.of_le hk2).log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hφU : ∀ p ∈ S, |partialU D φ p| ≤ P := by
    intro p hp
    have he := hscalar p hp
    linarith [abs_nonneg (partialV D φ p)]
  have hφV : ∀ p ∈ S, |partialV D φ p| ≤ P := by
    intro p hp
    have he := hscalar p hp
    linarith [abs_nonneg (partialU D φ p)]
  let B := P^2 + |Λ| / 2*G
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hωmix : ∀ p ∈ S, |partialU D (partialV D (fun q => Real.log (Ω2 q))) p| ≤ B := by
    intro p hp
    have hpD := (H.subset hp).2
    have he := (hs.2.2.2.2.2.2 p hpD).2.2.1
    have hid : partialU D (partialV D (fun q => Real.log (Ω2 q))) p=
        -(partialU D φ p*partialV D φ p)+Λ/2*Ω2 p := by linarith only [he]
    rw [hid]
    calc _ ≤ |partialU D φ p| * |partialV D φ p| + (|Λ| / 2)*Ω2 p := by
          have ht := abs_add_le (-(partialU D φ p*partialV D φ p)) (Λ/2*Ω2 p)
          simpa only [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (hs.2.2.2.2.2.1 p hpD)] using ht
      _ ≤ P*P+(|Λ| / 2)*G :=
        add_le_add (mul_le_mul (hφU p hp) (hφV p hp) (abs_nonneg _) hP.le)
          (mul_le_mul_of_nonneg_left (hgeom p hp).2.2.2 (by positivity))
      _ = B := by dsimp [B]; ring
  let W₁ := Aᵤ+Aᵥ+((u₂-u₁)+(v₂-v₁))*B
  have hu0 : 0 ≤ u₂-u₁ := sub_nonneg.mpr hu
  have hv0 : 0 ≤ v₂-v₁ := sub_nonneg.mpr hv
  have hW₁ : 0 < W₁ := by dsimp [W₁]; positivity
  have hωUb : ∀ p ∈ S, |partialU D (fun q => Real.log (Ω2 q)) p| ≤ W₁ := by
    intro p hp
    have hpR := (H.subset hp).1
    have hh := gt22_partialU_bound hdev H hω2 hB hωmix hp
    have he := hAᵤb (p.1,v₁) (Or.inr ⟨hpR.1,rfl⟩)
    dsimp only [W₁]
    nlinarith [mul_nonneg hu0 hB]
  have hωVb : ∀ p ∈ S, |partialV D (fun q => Real.log (Ω2 q)) p| ≤ W₁ := by
    intro p hp
    have hpR := (H.subset hp).1
    have hh := gt22_partialV_bound hdev H hω2 hB hωmix hp
    have he := hAᵥb (u₁,p.2) (Or.inl ⟨rfl,hpR.2⟩)
    dsimp only [W₁]
    nlinarith [mul_nonneg hv0 hB]
  let W₀ := A₀+(u₂-u₁)*W₁
  have hW₀ : 0 < W₀ := by dsimp [W₀]; positivity
  have hωb : ∀ p ∈ S, |Real.log (Ω2 p)| ≤ W₀ := by
    intro p hp
    have hpR := (H.subset hp).1
    exact (gt22_value_bound hdev H (hω2.of_le (by norm_num)) hW₁.le hωUb hp).trans
      (add_le_add (hA₀b _ (Or.inl ⟨rfl,hpR.2⟩)) le_rfl)
  have hΩinv : ∀ p ∈ S, (Ω2 p)⁻¹ ≤ Real.exp W₀ := by
    intro p hp
    have hpos := hs.2.2.2.2.2.1 p (H.subset hp).2
    have he : (Ω2 p)⁻¹=Real.exp (-Real.log (Ω2 p)) := by rw [Real.exp_neg,Real.exp_log hpos]
    rw [he]
    apply Real.exp_le_exp.mpr
    exact (neg_le_abs _).trans (hωb p hp)
  let R₂ := W₁*G+G*P^2
  have hR₂ : 0 ≤ R₂ := by dsimp [R₂]; positivity
  have hrr : ∀ p ∈ S,
      |partialU D (partialU D r) p| ≤ R₂ ∧ |partialV D (partialV D r) p| ≤ R₂ := by
    intro p hp
    have hpD := (H.subset hp).2
    obtain ⟨hU,hV⟩ := gt22_pureRadius_equations hs hpD
    have hrabs : |r p| ≤ G := by
      rw [abs_of_nonneg (hdev.2.2.2.2.2.2.1 p hpD).1]
      exact (hgeom p hp).1
    constructor
    · rw [hU]
      calc _ ≤ |partialU D (fun q => Real.log (Ω2 q)) p| * |partialU D r p| + |r p| * |partialU D φ p|^2 := by
            have ht := abs_sub
              (partialU D (fun q => Real.log (Ω2 q)) p*partialU D r p) (r p*partialU D φ p^2)
            rw [abs_mul,abs_mul,abs_pow] at ht
            exact ht
        _ ≤ W₁*G+G*P^2 :=
          add_le_add (mul_le_mul (hωUb p hp) (hgeom p hp).2.1 (abs_nonneg _) hW₁.le)
            (mul_le_mul hrabs (pow_le_pow_left₀ (abs_nonneg _) (hφU p hp) 2) (sq_nonneg _) hG.le)
    · rw [hV]
      calc _ ≤ |partialV D (fun q => Real.log (Ω2 q)) p| * |partialV D r p| + |r p| * |partialV D φ p|^2 := by
            have ht := abs_sub
              (partialV D (fun q => Real.log (Ω2 q)) p*partialV D r p) (r p*partialV D φ p^2)
            rw [abs_mul,abs_mul,abs_pow] at ht
            exact ht
        _ ≤ W₁*G+G*P^2 :=
          add_le_add (mul_le_mul (hωVb p hp) (hgeom p hp).2.2.1 (abs_nonneg _) hW₁.le)
            (mul_le_mul hrabs (pow_le_pow_left₀ (abs_nonneg _) (hφV p hp) 2) (sq_nonneg _) hG.le)
  let P₀ := Aφ+(u₂-u₁)*P
  have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
  have hφb : ∀ p ∈ S, |φ p| ≤ P₀ := by
    intro p hp
    have hpR := (H.subset hp).1
    exact (gt22_value_bound hdev H (hφ2.of_le (by norm_num)) hP.le hφU hp).trans
      (add_le_add (hAφb _ (Or.inl ⟨rfl,hpR.2⟩)) le_rfl)
  let C := 1+G+P+W₀+W₁+Real.exp W₀+R₂+P₀
  have hCG : G ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  have hCP : P ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  have hCW₀ : W₀ ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  have hCW₁ : W₁ ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  have hCE : Real.exp W₀ ≤ C := by dsimp [C]; linarith
  have hCR₂ : R₂ ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  have hCP₀ : P₀ ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  change FirstOrderBound D S C Ω2 r φ
  exact ⟨fun p hp => ((hgeom p hp).1).trans hCG,
    fun p hp => ((hgeom p hp).2.1).trans hCG,
    fun p hp => ((hgeom p hp).2.2.1).trans hCG,
    fun p hp => ((hgeom p hp).2.2.2).trans hCG,
    fun p hp => (hΩinv p hp).trans hCE,fun p hp => (hscalar p hp).trans hCP,
    fun p hp => (hωb p hp).trans hCW₀,fun p hp => (hωUb p hp).trans hCW₁,
    fun p hp => (hωVb p hp).trans hCW₁,fun p hp => (hrr p hp).1.trans hCR₂,
    fun p hp => (hrr p hp).2.trans hCR₂,fun p hp => (hφb p hp).trans hCP₀⟩

/--: a numerical envelope for boundary
field/first-jet sups and the positive gap -sup_edges(du r). The gap is a signed
boundary derivative supremum, and is derived from GT-08 and compactness below. -/
structure EdgeControl (D : Set (ℝ × ℝ)) (u₁ u₂ v₁ v₂ E c : ℝ)
    (Ω2 r φ : ℝ × ℝ → ℝ) : Prop where
  radius : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |r q| ≤ E
  incomingRadius : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |partialU D r q| ≤ E
  outgoingRadius : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |partialV D r q| ≤ E
  lapse : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, Ω2 q ≤ E
  scalar : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |φ q| ≤ E
  incomingScalar : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |partialU D φ q| ≤ E
  outgoingScalar : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |partialV D φ q| ≤ E
  logLapse : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |Real.log (Ω2 q)| ≤ E
  incomingLogLapse : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |partialU D (fun p => Real.log (Ω2 p)) q| ≤ E
  outgoingLogLapse : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |partialV D (fun p => Real.log (Ω2 p)) q| ≤ E
  incomingGap : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, partialU D r q ≤ -c

/--: explicit geometric Gronwall bound
from |Lambda|, rectangle lengths and the boundary sup parameters E,c. -/
noncomputable def edgeGeometryConstant (Λ U V E c : ℝ) : ℝ :=
  let K := E/c
  let Ddu := E*Real.exp ((|Λ| / 2*E*K)*V)
  let O := K*Ddu
  let B := |Λ| / 2*O*E
  let Ddv := E+U*B
  1+E+Ddu+O+Ddv

/-- Graph node GT-22#first-order-bounds:
the geometric bound is uniform for fixed numerical boundary controls, independent
of all interior norms, the data, development and point. -/
theorem gt22_geometry_uniform {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ E c : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (_hv : v₁ ≤ v₂)
    (hE : 0 < E) (hc : 0 < c) (HE : EdgeControl D u₁ u₂ v₁ v₂ E c Ω2 r φ) :
    let G := edgeGeometryConstant Λ (u₂-u₁) (v₂-v₁) E c
    0 < G ∧ ∀ p ∈ S, r p ≤ G ∧ |partialU D r p| ≤ G ∧ |partialV D r p| ≤ G ∧ Ω2 p ≤ G := by
  let K := E/c
  have hK : 0 < K := div_pos hE hc
  let Ddu := E*Real.exp ((|Λ| / 2*E*K)*(v₂-v₁))
  have hDdu : 0 < Ddu := by dsimp [Ddu]; positivity
  let O := K*Ddu
  have hO : 0 < O := mul_pos hK hDdu
  let B := |Λ| / 2*O*E
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let Ddv := E+(u₂-u₁)*B
  have hDdv : 0 < Ddv := by dsimp [Ddv]; positivity
  let G := 1+E+Ddu+O+Ddv
  have hG : 0 < G := by dsimp [G]; positivity
  have hr : ∀ p ∈ S, r p ≤ E := by
    intro p hp
    have hpR := (H.subset hp).1
    exact (gt22_firstOrderAB hdev hΛ H hp).1.trans
      ((le_abs_self _).trans (HE.radius _ (Or.inl ⟨rfl,hpR.2⟩)))
  have hratio : ∀ p ∈ S, Ω2 p ≤ K*(-partialU D r p) := by
    intro p hp
    have hpR := (H.subset hp).1
    have hseg := fun t ht => (H.subset (gt22_segmentU H hp t ht)).2
    have hl : (u₁,p.2) ∈ dataEdges u₁ u₂ v₁ v₂ := Or.inl ⟨rfl,hpR.2⟩
    have hleft : Ω2 (u₁,p.2)/(-partialU D r (u₁,p.2)) ≤ K := by
      have hgap := HE.incomingGap _ hl
      exact div_le_div₀ hE.le (HE.lapse _ hl) hc (by linarith)
    exact (gt22_lapse_le_leftRatio hdev hΛ hpR.1.1 hseg).trans
      (mul_le_mul_of_nonneg_right hleft (neg_pos.mpr (BpMon4.gt08_duRadiusNegative hdev hΛ (H.subset hp).2)).le)
  have hdu : ∀ p ∈ S, |partialU D r p| ≤ Ddu :=
    gt22_incomingBound_of_ratio hdev hΛ H hE.le hE.le hK.le
      (fun q hq => HE.incomingRadius q (Or.inr hq)) hr hratio
  have hΩ : ∀ p ∈ S, Ω2 p ≤ O := by
    intro p hp
    exact (hratio p hp).trans (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hdu p hp)) hK.le)
  have hs := hdev.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    have hk := hs.1; norm_cast at hk ⊢; omega)
  have hmix : ∀ p ∈ S, |partialU D (partialV D r) p| ≤ B := by
    intro p hp
    have hpD := (H.subset hp).2
    rw [(BpMon4.gt08_radiusMixedEquation hdev hΛ hpD).1,abs_div,abs_mul,abs_mul,
      abs_of_pos (hs.2.2.2.2.2.1 p hpD),abs_of_nonneg (hdev.2.2.2.2.2.2.1 p hpD).1]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hΩ p hp) (abs_nonneg Λ))
      (hr p hp) (hdev.2.2.2.2.2.2.1 p hpD).1 (mul_nonneg (abs_nonneg Λ) hO.le)
    dsimp only [B]
    nlinarith only [hm]
  have hdv : ∀ p ∈ S, |partialV D r p| ≤ Ddv := by
    intro p hp
    have hpR := (H.subset hp).1
    exact (gt22_partialV_bound hdev H hr2 hB hmix hp).trans
      (add_le_add (HE.outgoingRadius _ (Or.inl ⟨rfl,hpR.2⟩)) le_rfl)
  change 0 < G ∧ _
  refine ⟨hG,?_⟩
  intro p hp
  have a := hr p hp
  have b := hdu p hp
  have d := hdv p hp
  have e := hΩ p hp
  have hall : r p ≤ G ∧ |partialU D r p| ≤ G ∧ |partialV D r p| ≤ G ∧ Ω2 p ≤ G := by
    dsimp only [G]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  exact hall

/--: the explicit first scalar bound from
geometric and edge controls; this is the two-dimensional Gronwall constant. -/
noncomputable def edgeScalarConstant (Λ r₀ U V E c : ℝ) : ℝ :=
  4*E*Real.exp (4*(edgeGeometryConstant Λ U V E c/(2*r₀))*(U+V))

/--: a constant depending only on |Lambda|,
r₀, the two lengths, and the two numerical boundary-sup controls. -/
noncomputable def firstOrderConstant (Λ r₀ U V E c : ℝ) : ℝ :=
  closingConstant Λ U V (edgeGeometryConstant Λ U V E c)
    (edgeScalarConstant Λ r₀ U V E c) E E E E

/-- Graph node GT-22#first-order-bounds:
the explicit numerical bound is positive on the source parameter ranges. -/
theorem gt22_firstOrderConstant_pos {Λ r₀ U V E c : ℝ}
    (_hr₀ : 0 < r₀) (hU : 0 ≤ U) (hV : 0 ≤ V) (hE : 0 < E) (hc : 0 < c) :
    0 < firstOrderConstant Λ r₀ U V E c := by
  unfold firstOrderConstant closingConstant edgeScalarConstant edgeGeometryConstant
  dsimp only
  positivity

/-- Graph node GT-22#first-order-bounds:
the explicit constant depends on Lambda only through its absolute value. -/
theorem gt22_firstOrderConstant_abs (Λ r₀ U V E c : ℝ) :
    firstOrderConstant Λ r₀ U V E c=firstOrderConstant |Λ| r₀ U V E c := by
  simp only [firstOrderConstant,closingConstant,edgeScalarConstant,edgeGeometryConstant,abs_abs]

/-- Graph node GT-22#first-order-bounds,
constant-scope theorem: after fixing numerical boundary controls E,c, the same
explicit constant works for every solution and every point with those controls.
The controls concern only the source data edges; c=-sup_edges(du r) is derived. -/
theorem gt22_firstOrder_uniform {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ r₀ E c : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p)
    (hE : 0 < E) (hc : 0 < c) (HE : EdgeControl D u₁ u₂ v₁ v₂ E c Ω2 r φ) :
    FirstOrderBound D S (firstOrderConstant Λ r₀ (u₂-u₁) (v₂-v₁) E c) Ω2 r φ := by
  obtain ⟨hG,hgeom⟩ := gt22_geometry_uniform hdev hΛ H hu hv hE hc HE
  let G := edgeGeometryConstant Λ (u₂-u₁) (v₂-v₁) E c
  let P := edgeScalarConstant Λ r₀ (u₂-u₁) (v₂-v₁) E c
  have hP : 0 < P := by dsimp [P,edgeScalarConstant]; positivity
  have hF := gt22_scalarMixed_bound hdev (fun p hp => (H.subset hp).2) hr₀ hG.le hr
    (fun p hp => (hgeom p hp).2.1) (fun p hp => (hgeom p hp).2.2.1)
  have hscalar : ∀ p ∈ S, |partialU D φ p| + |partialV D φ p| ≤ P :=
    gt22_scalarGradient_of_mixedBound hdev H hE.le (by positivity : 0 ≤ G/(2*r₀))
      HE.incomingScalar HE.outgoingScalar hF
  exact gt22_boundsFromParameters hdev H hu hv hG hP hE hE hE hE
    hgeom hscalar HE.logLapse HE.incomingLogLapse HE.outgoingLogLapse HE.scalar

/-- Graph node GT-22#first-order-bounds:
the numerical boundary controls exist for every actual development, and the
incoming gap is exactly minus the signed maximum of du r on the compact edges.
No extra boundary nondegeneracy hypothesis is required. -/
theorem gt22_edgeControl_exists {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (_hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    ∃ E > 0, ∃ c > 0, (-c) ∈ (partialU D r) '' dataEdges u₁ u₂ v₁ v₂ ∧
      EdgeControl D u₁ u₂ v₁ v₂ E c Ω2 r φ := by
  have hs := hdev.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hs.1
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    have hk := hs.1; norm_cast at hk ⊢; omega)
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le hk2
  have hω2 : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) D :=
    (hs.2.2.1.of_le hk2).log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hru := (contDiffOn_partialU (n := 1) hr2 hs.2.1).continuousOn
  have hrv := (contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn
  have hpu := (contDiffOn_partialU (n := 1) hφ2 hs.2.1).continuousOn
  have hpv := (contDiffOn_partialV (n := 1) hφ2 hs.2.1).continuousOn
  have hwu := (contDiffOn_partialU (n := 1) hω2 hs.2.1).continuousOn
  have hwv := (contDiffOn_partialV (n := 1) hω2 hs.2.1).continuousOn
  let f := fun p => max |r p| (max |partialU D r p| (max |partialV D r p|
    (max |Ω2 p| (max |φ p| (max |partialU D φ p| (max |partialV D φ p|
      (max |Real.log (Ω2 p)| (max |partialU D (fun q => Real.log (Ω2 q)) p|
        |partialV D (fun q => Real.log (Ω2 q)) p|))))))))
  have hfc : ContinuousOn f D :=
    hr2.continuousOn.abs.sup (hru.abs.sup (hrv.abs.sup (hs.2.2.1.continuousOn.abs.sup
      (hφ2.continuousOn.abs.sup (hpu.abs.sup (hpv.abs.sup (hω2.continuousOn.abs.sup
        (hwu.abs.sup hwv.abs))))))))
  obtain ⟨E,hE,hEb⟩ := gt22_edgeBound H hfc
  have hparts : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
      |r p| ≤ E ∧ |partialU D r p| ≤ E ∧ |partialV D r p| ≤ E ∧ |Ω2 p| ≤ E ∧
      |φ p| ≤ E ∧ |partialU D φ p| ≤ E ∧ |partialV D φ p| ≤ E ∧
      |Real.log (Ω2 p)| ≤ E ∧ |partialU D (fun q => Real.log (Ω2 q)) p| ≤ E ∧
      |partialV D (fun q => Real.log (Ω2 q)) p| ≤ E := by
    intro p hp
    have he : f p ≤ E := (le_abs_self _).trans (hEb p hp)
    simpa only [f,max_le_iff] using he
  have hcomp : IsCompact (dataEdges u₁ u₂ v₁ v₂) :=
    (isCompact_singleton.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_singleton)
  have hne : (dataEdges u₁ u₂ v₁ v₂).Nonempty := ⟨(u₁,v₁),Or.inl ⟨rfl,le_rfl,hv⟩⟩
  have hsub : dataEdges u₁ u₂ v₁ v₂ ⊆ D := by
    intro p hp
    rcases hp with hp | hp
    · exact (H.subset (H.left hp)).2
    · exact (H.subset (H.bottom hp)).2
  obtain ⟨a,ha,hamax⟩ := hcomp.exists_isMaxOn hne (hru.mono hsub)
  let c := -partialU D r a
  have hc : 0 < c := neg_pos.mpr (BpMon4.gt08_duRadiusNegative hdev hΛ (hsub ha))
  have hgap : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂, partialU D r p ≤ -c := by
    intro p hp
    have he := hamax hp
    change partialU D r p ≤ partialU D r a at he
    simpa only [c,neg_neg] using he
  refine ⟨E,hE,c,hc,⟨a,ha,by dsimp [c]; ring⟩,?_⟩
  exact ⟨fun p hp => (hparts p hp).1,fun p hp => (hparts p hp).2.1,
    fun p hp => (hparts p hp).2.2.1,
    fun p hp => (le_abs_self _).trans (hparts p hp).2.2.2.1,
    fun p hp => (hparts p hp).2.2.2.2.1,fun p hp => (hparts p hp).2.2.2.2.2.1,
    fun p hp => (hparts p hp).2.2.2.2.2.2.1,
    fun p hp => (hparts p hp).2.2.2.2.2.2.2.1,
    fun p hp => (hparts p hp).2.2.2.2.2.2.2.2.1,
    fun p hp => (hparts p hp).2.2.2.2.2.2.2.2.2,hgap⟩

/-- Graph node GT-22#first-order-bounds:
for the actual node hypotheses, the full estimate holds with the explicit
constant formed solely from |Lambda|, r₀, lengths and the derived edge controls.
Together with gt22_firstOrder_uniform this certifies the source constant scope. -/
theorem gt22_firstOrder_constantScope {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ r₀ : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p) :
    ∃ E > 0, ∃ c > 0, EdgeControl D u₁ u₂ v₁ v₂ E c Ω2 r φ ∧
      0 < firstOrderConstant Λ r₀ (u₂-u₁) (v₂-v₁) E c ∧
      FirstOrderBound D S (firstOrderConstant Λ r₀ (u₂-u₁) (v₂-v₁) E c) Ω2 r φ := by
  obtain ⟨E,hE,c,hc,_hmax,HE⟩ := gt22_edgeControl_exists hdev hΛ H hu hv
  exact ⟨E,hE,c,hc,HE,gt22_firstOrderConstant_pos hr₀ (sub_nonneg.mpr hu)
    (sub_nonneg.mpr hv) hE hc,gt22_firstOrder_uniform hdev hΛ H hu hv hr₀ hr hE hc HE⟩

end CriticalCollapse.GtMisc
