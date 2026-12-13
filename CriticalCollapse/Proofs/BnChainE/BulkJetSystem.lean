module

public import CriticalCollapse.Proofs.BnChainE.BulkNonlinearity
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set

/-- The vector-valued within-domain directional derivative used for
X, U and V in. For scalar fields and the
two coordinate vectors this is the frozen partialU or partialV. -/
noncomputable def bndPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (ℝ × ℝ)) (v : ℝ × ℝ) (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderivWithin ℝ f D p v

/-- The source field X=(r,omega,phi), with omega=log Omega²,
. -/
noncomputable def bndField (Ω r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r p, Real.log (Ω p), φ p)

/-- The actual order-two jet W=(X,X_u,X_xi,X_uu,X_xixi),
, using within-domain derivatives throughout. -/
noncomputable def bndJet (D : Set (ℝ × ℝ)) (X : ℝ × ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (X p, bndPartial D (1,0) X p, bndPartial D (0,1) X p,
    bndPartial D (1,0) (bndPartial D (1,0) X) p,
    bndPartial D (0,1) (bndPartial D (0,1) X) p)

/-- Graph node BND-BULK, regularity of the source directional jets
. -/
theorem bndBulk_partial_regular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → E} {n : ℕ} (v : ℝ × ℝ)
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ (n+1 : ℕ) f D) :
    ContDiffOn ℝ n (bndPartial D v f) D := by
  exact (hf.fderivWithin hD (m := n) (by push_cast; exact le_rfl)).clm_apply contDiffOn_const

/-- Graph node BND-BULK, product calculus for X,U,V
. -/
theorem bndBulk_partial_pair
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → E} {g : ℝ × ℝ → F}
    {p : ℝ × ℝ} (v : ℝ × ℝ) (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p) :
    bndPartial D v (fun p => (f p,g p)) p =
      (bndPartial D v f p,bndPartial D v g p) := by
  simp only [bndPartial,hf.fderivWithin_prodMk hg hD,ContinuousLinearMap.prod_apply]

/-- Graph node BND-BULK, Schwarz for the actual vector jets
. Interior density supplies the
one-sided boundary identity; no ambient extension is assumed. -/
theorem bndBulk_partial_comm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → E}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) (v w : ℝ × ℝ) :
    bndPartial D v (bndPartial D w f) p = bndPartial D w (bndPartial D v f) p := by
  have hd := (hf.fderivWithin hD (m := 1) (by norm_num)).differentiableOn one_ne_zero p hp
  have he (e : ℝ × ℝ) : fderivWithin ℝ (bndPartial D e f) D p =
      (ContinuousLinearMap.apply ℝ E e).comp (fderivWithin ℝ (fderivWithin ℝ f D) D p) := by
    exact (((ContinuousLinearMap.apply ℝ E e).hasFDerivAt).comp_hasFDerivWithinAt p
      hd.hasFDerivWithinAt).fderivWithin (hD p hp)
  change fderivWithin ℝ (bndPartial D w f) D p v =
    fderivWithin ℝ (bndPartial D v f) D p w
  rw [he,he]
  exact (hf p hp).isSymmSndFDerivWithinAt (by simp) hD (hcl hp) hp v w

/-- Graph node BND-BULK, the actual three wave equations
, derived from the frozen solution.
The divided equation is used only on the positive-radius bulk. -/
theorem bndBulk_field_wave {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hr : ∀ p ∈ D, 0 < r p) :
    ContDiffOn ℝ 3 (bndField Ω r φ) D ∧
      ∀ p ∈ D,
        bndPartial D (1,0) (bndPartial D (0,1) (bndField Ω r φ)) p =
          bndWaveF Λ (bndField Ω r φ p,
            bndPartial D (1,0) (bndField Ω r φ) p,
            bndPartial D (0,1) (bndField Ω r φ) p) := by
  have hD := hs.2.1
  have cr : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have cw : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have cf := hs.2.2.2.2.1
  have hparts (v : ℝ × ℝ) : EqOn (bndPartial D v (bndField Ω r φ))
      (fun p => (bndPartial D v r p,bndPartial D v (fun q => Real.log (Ω q)) p,
        bndPartial D v φ p)) D := by
    intro p hp
    exact (bndBulk_partial_pair v (hD p hp) (cr.differentiableOn (by norm_num) p hp)
      ((cw.prodMk cf).differentiableOn (by norm_num) p hp)).trans
        (congrArg (fun z => (bndPartial D v r p,z))
          (bndBulk_partial_pair v (hD p hp) (cw.differentiableOn (by norm_num) p hp)
            (cf.differentiableOn (by norm_num) p hp)))
  refine ⟨cr.prodMk (cw.prodMk cf),?_⟩
  intro p hp
  have hd : bndPartial D (1,0) (bndPartial D (0,1) (bndField Ω r φ)) p =
      (partialU D (partialV D r) p,
        partialU D (partialV D (fun q => Real.log (Ω q))) p,
        partialU D (partialV D φ) p) := by
    change fderivWithin ℝ (bndPartial D (0,1) (bndField Ω r φ)) D p (1,0) = _
    rw [fderivWithin_congr (hparts (0,1)) (hparts (0,1) hp)]
    have dr := (bndBulk_partial_regular (0,1) hD cr).differentiableOn (by norm_num) p hp
    have dw := (bndBulk_partial_regular (0,1) hD cw).differentiableOn (by norm_num) p hp
    have df := (bndBulk_partial_regular (0,1) hD cf).differentiableOn (by norm_num) p hp
    rw [dr.fderivWithin_prodMk (dw.prodMk df) (hD p hp),
      dw.fderivWithin_prodMk df (hD p hp)]
    rfl
  rw [hd,hparts (1,0) hp,hparts (0,1) hp]
  have he := hs.2.2.2.2.2.2 p hp
  simp only [bndWaveF,bndField,Real.exp_log (hs.2.2.2.2.2.1 p hp)]
  apply Prod.ext
  · change partialU D (partialV D r) p = _
    linarith [he.2.1]
  · apply Prod.ext
    · change partialU D (partialV D (fun q => Real.log (Ω q))) p =
        -partialU D φ p*partialV D φ p+(Λ/2)*Ω p
      linarith [he.2.2.1]
    · change partialU D (partialV D φ) p =
        -(partialU D r p*partialV D φ p+partialV D r p*partialU D φ p)/(2*r p)
      apply (eq_div_iff (mul_ne_zero (by norm_num) (hr p hp).ne')).mpr
      linarith [he.1]

/-- Graph node BND-BULK, differentiated wave system
. C3, Schwarz and the chain rule
derive both order-two systems on the closed domain. In particular,
the third derivatives in GU and GV are conclusions, not inputs. -/
theorem bndBulk_wave_system {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hX : ContDiffOn ℝ 3 X D) (hr : ∀ p ∈ D, 0 < (X p).1)
    (hWave : ∀ p ∈ D,
      bndPartial D (1,0) (bndPartial D (0,1) X) p =
        bndWaveF Λ (X p,bndPartial D (1,0) X p,bndPartial D (0,1) X p)) :
    ∀ p ∈ D,
      bndPartial D (0,1)
        (fun q => (bndPartial D (1,0) X q,
          bndPartial D (1,0) (bndPartial D (1,0) X) q)) p =
          bndBulkGU Λ (bndJet D X p) ∧
      bndPartial D (1,0)
        (fun q => (bndPartial D (0,1) X q,
          bndPartial D (0,1) (bndPartial D (0,1) X) q)) p =
          bndBulkGV Λ (bndJet D X p) := by
  let pu := bndPartial D (1,0) X
  let pv := bndPartial D (0,1) X
  let H := fun p => (X p,pu p,pv p)
  have hpu : ContDiffOn ℝ 2 pu D := bndBulk_partial_regular (1,0) hD hX
  have hpv : ContDiffOn ℝ 2 pv D := bndBulk_partial_regular (0,1) hD hX
  have hpuu : ContDiffOn ℝ 1 (bndPartial D (1,0) pu) D :=
    bndBulk_partial_regular (1,0) hD hpu
  have hpvv : ContDiffOn ℝ 1 (bndPartial D (0,1) pv) D :=
    bndBulk_partial_regular (0,1) hD hpv
  have hH : ContDiffOn ℝ 2 H D := (hX.of_le (by norm_num)).prodMk (hpu.prodMk hpv)
  have hcomm : EqOn (bndPartial D (0,1) pu) (bndPartial D (1,0) pv) D :=
    fun p hp => bndBulk_partial_comm hD hcl (hX.of_le (by norm_num)) hp (0,1) (1,0)
  have hw : EqOn (bndPartial D (1,0) pv) (fun p => bndWaveF Λ (H p)) D := hWave
  have hwu : EqOn (bndPartial D (0,1) pu) (fun p => bndWaveF Λ (H p)) D :=
    hcomm.trans hw
  have chain (v : ℝ × ℝ) (p : ℝ × ℝ) (hp : p ∈ D) :
      bndPartial D v (fun q => bndWaveF Λ (H q)) p =
        fderiv ℝ (bndWaveF Λ) (H p)
          (bndPartial D v X p,bndPartial D v pu p,bndPartial D v pv p) := by
    have hF : DifferentiableAt ℝ (bndWaveF Λ) (H p) :=
      ((bndBulk_wave_smooth Λ).differentiableOn (by simp) (H p) (hr p hp)).differentiableAt
        ((isOpen_lt continuous_const (continuous_fst.fst)).mem_nhds (hr p hp))
    have hc := (hF.hasFDerivAt.comp_hasFDerivWithinAt p
      (hH.differentiableOn (by norm_num) p hp).hasFDerivWithinAt).fderivWithin (hD p hp)
    simp only [Function.comp_def] at hc
    change (fderivWithin ℝ (fun q => bndWaveF Λ (H q)) D p) v = _
    rw [hc]
    change fderiv ℝ (bndWaveF Λ) (H p) (bndPartial D v H p) = _
    congr 1
    exact (bndBulk_partial_pair v (hD p hp) (hX.differentiableOn (by norm_num) p hp)
      ((hpu.prodMk hpv).differentiableOn (by norm_num) p hp)).trans
        (congrArg (fun z => (bndPartial D v X p,z))
          (bndBulk_partial_pair v (hD p hp) (hpu.differentiableOn (by norm_num) p hp)
            (hpv.differentiableOn (by norm_num) p hp)))
  intro p hp
  constructor
  · change bndPartial D (0,1) (fun q => (pu q,bndPartial D (1,0) pu q)) p = _
    rw [bndBulk_partial_pair (0,1) (hD p hp) (hpu.differentiableOn (by norm_num) p hp)
      (hpuu.differentiableOn (by norm_num) p hp)]
    apply Prod.ext
    · exact hwu hp
    · change bndPartial D (0,1) (bndPartial D (1,0) pu) p = _
      rw [bndBulk_partial_comm hD hcl hpu hp (0,1) (1,0)]
      change fderivWithin ℝ (bndPartial D (0,1) pu) D p (1,0) = _
      rw [fderivWithin_congr hwu (hwu hp)]
      change bndPartial D (1,0) (fun q => bndWaveF Λ (H q)) p = _
      rw [chain (1,0) p hp,hw hp]
      rfl
  · change bndPartial D (1,0) (fun q => (pv q,bndPartial D (0,1) pv q)) p = _
    rw [bndBulk_partial_pair (1,0) (hD p hp) (hpv.differentiableOn (by norm_num) p hp)
      (hpvv.differentiableOn (by norm_num) p hp)]
    apply Prod.ext
    · exact hw hp
    · change bndPartial D (1,0) (bndPartial D (0,1) pv) p = _
      rw [bndBulk_partial_comm hD hcl hpv hp (1,0) (0,1)]
      change fderivWithin ℝ (bndPartial D (1,0) pv) D p (0,1) = _
      rw [fderivWithin_congr hw (hw hp)]
      change bndPartial D (0,1) (fun q => bndWaveF Λ (H q)) p = _
      rw [chain (0,1) p hp,hwu hp]
      rfl

/-- Graph node BND-BULK, frozen-solution order-two system
. Both commuted systems follow
from the actual five frozen equations, with C3 regularity only. -/
theorem bndBulk_solution_system {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) (hr : ∀ p ∈ D, 0 < r p) :
    ∀ p ∈ D,
      bndPartial D (0,1)
        (fun q => (bndPartial D (1,0) (bndField Ω r φ) q,
          bndPartial D (1,0) (bndPartial D (1,0) (bndField Ω r φ)) q)) p =
          bndBulkGU Λ (bndJet D (bndField Ω r φ) p) ∧
      bndPartial D (1,0)
        (fun q => (bndPartial D (0,1) (bndField Ω r φ) q,
          bndPartial D (0,1) (bndPartial D (0,1) (bndField Ω r φ)) q)) p =
          bndBulkGV Λ (bndJet D (bndField Ω r φ) p) := by
  obtain ⟨hX,hw⟩ := bndBulk_field_wave hs hr
  exact bndBulk_wave_system hs.2.1 hcl hX hr hw

end CriticalCollapse.BnChainE
