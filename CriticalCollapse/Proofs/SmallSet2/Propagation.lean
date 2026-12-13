module

public import CriticalCollapse.Proofs.Goursat.GT17
public import CriticalCollapse.Proofs.Gt05b.TriangleWave
public import CriticalCollapse.Proofs.Loc4D3.WordCalculus

@[expose] public section
namespace CriticalCollapse.SmallSet2
open Set CentreExt Loc4 Loc4b Goursat

/-- :
the tuple of the three reduced unknowns at a null-coordinate point. -/
def reducedValues (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ))
    (p : ℝ × ℝ) : ℝ × ℝ × ℝ := (X.1 p,X.2.1 p,X.2.2 p)

/-- :
the three first null partials, all within the indicated domain. -/
noncomputable def reducedFirst (D : Set (ℝ × ℝ)) (radial : Bool)
    (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if radial then (partialU D X.1 p,partialU D X.2.1 p,partialU D X.2.2 p)
  else (partialV D X.1 p,partialV D X.2.1 p,partialV D X.2.2 p)

/--;:
minimal C² reduced-wave carrier for the GT-17 propagation step. It contains
only regularity, positive radius off the centre, the three reduced equations,
and the domain's unique differentiability; no constraint or global extension. -/
structure ReducedWaveOn (Λ : ℝ) (D : Set (ℝ × ℝ))
    (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) : Prop where
  udiff : UniqueDiffOn ℝ D
  radiusRegular : ContDiffOn ℝ 2 X.1 D
  lapseRegular : ContDiffOn ℝ 2 X.2.1 D
  scalarRegular : ContDiffOn ℝ 2 X.2.2 D
  radiusPositive : ∀ p ∈ D, p.1 < p.2 → 0 < X.1 p
  wave : ∀ p ∈ D, p.1 < p.2 →
    (partialU D (partialV D X.1) p,partialU D (partialV D X.2.1) p,
      partialU D (partialV D X.2.2) p) =
        waveF Λ (reducedValues X p) (reducedFirst D true X p) (reducedFirst D false X p)

/-- Graph node GT-CT-14#uniqueness (L.380): restrictions to a smaller
uniquely differentiable domain preserve the actual first and mixed partials. -/
theorem gtCt14Uniqueness_restrictPartials {D E : Set (ℝ × ℝ)} (hsub : E ⊆ D)
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ E) :
    partialU E f p=partialU D f p ∧ partialV E f p=partialV D f p ∧
      partialU E (partialV E f) p=partialU D (partialV D f) p := by
  have hfd := hf.differentiableOn two_ne_zero
  have hVf : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_dirD hD hf
  have hU : EqOn (partialU E f) (partialU D f) E := fun q hq =>
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0))
      (fderivWithin_subset hsub (hE q hq) (hfd q (hsub hq)))
  have hV : EqOn (partialV E f) (partialV D f) E := fun q hq =>
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
      (fderivWithin_subset hsub (hE q hq) (hfd q (hsub hq)))
  refine ⟨hU hp,hV hp,?_⟩
  rw [partialU_congr hV hp]
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0))
    (fderivWithin_subset hsub (hE p hp) (hVf.differentiableOn one_ne_zero p (hsub hp)))

/-- Graph node GT-CT-14#uniqueness (L.380): restricting a reduced solution
to a characteristic rectangle adds no analytic assumption. -/
theorem ReducedWaveOn.restrict {Λ : ℝ} {D E : Set (ℝ × ℝ)}
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (h : ReducedWaveOn Λ D X) (hsub : E ⊆ D) (hE : UniqueDiffOn ℝ E) :
    ReducedWaveOn Λ E X := by
  refine ⟨hE,h.radiusRegular.mono hsub,h.lapseRegular.mono hsub,h.scalarRegular.mono hsub,
    fun p hp hlt => h.radiusPositive p (hsub hp) hlt,?_⟩
  intro p hp hlt
  obtain ⟨hrU,hrV,hrUV⟩ := gtCt14Uniqueness_restrictPartials hsub h.udiff hE h.radiusRegular hp
  obtain ⟨hwU,hwV,hwUV⟩ := gtCt14Uniqueness_restrictPartials hsub h.udiff hE h.lapseRegular hp
  obtain ⟨hfU,hfV,hfUV⟩ := gtCt14Uniqueness_restrictPartials hsub h.udiff hE h.scalarRegular hp
  simp only [reducedFirst,ite_true,hrU,hrV,hrUV,hwU,hwV,hwUV,hfU,hfV,hfUV]
  exact h.wave p (hsub hp) hlt

/-- Graph node GT-CT-14#uniqueness (L.380): a C² reduced solution on an
off-centre rectangle supplies exactly the landed GT-17 C¹ wave carrier. -/
theorem ReducedWaveOn.toC1Wave {Λ u₀ u₁ v₀ v₁ : ℝ}
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (h : ReducedWaveOn Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) X)
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hstrict : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, p.1 < p.2) :
    IsC1WaveSolution Λ u₀ u₁ v₀ v₁ (reducedValues X)
      (reducedFirst (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) true X)
      (reducedFirst (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) false X) := by
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := c2_slice_facts hu hv h.radiusRegular h.udiff
  obtain ⟨w1,w2,w3,w4,w5,w6⟩ := c2_slice_facts hu hv h.lapseRegular h.udiff
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := c2_slice_facts hu hv h.scalarRegular h.udiff
  refine ⟨r1.prodMk (w1.prodMk f1),r2.prodMk (w2.prodMk f2),r3.prodMk (w3.prodMk f3),
    fun p hp => (r4 p hp).prodMk ((w4 p hp).prodMk (f4 p hp)),
    fun p hp => (r5 p hp).prodMk ((w5 p hp).prodMk (f5 p hp)),?_⟩
  intro p hp
  exact ((r6 p hp).prodMk ((w6 p hp).prodMk (f6 p hp))).congr_deriv
    (h.wave p hp (hstrict p hp))

/-- Graph node GT-CT-14#uniqueness (L.380): GT-17 applies on any closed
nondegenerate characteristic rectangle lying strictly off the centre. The
positive lower bound is derived from compactness for both solutions. -/
theorem gtCt14Uniqueness_rectangle {Λ u₀ u₁ v₀ v₁ : ℝ}
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : ReducedWaveOn Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) X)
    (hY : ReducedWaveOn Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Y)
    (hstrict : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, p.1 < p.2)
    (hL : ∀ v ∈ uIcc v₀ v₁, reducedValues X (u₀,v)=reducedValues Y (u₀,v))
    (hB : ∀ u ∈ uIcc u₀ u₁, reducedValues X (u,v₀)=reducedValues Y (u,v₀)) :
    EqOn (reducedValues X) (reducedValues Y) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  by_cases hu : u₀=u₁
  · intro p hp
    have hpu : p.1=u₀ := by simpa only [hu,uIcc_self,mem_singleton_iff] using hp.1
    have ep : p=(u₀,p.2) := Prod.ext hpu rfl
    exact ep ▸ hL p.2 hp.2
  by_cases hv : v₀=v₁
  · intro p hp
    have hpv : p.2=v₀ := by simpa only [hv,uIcc_self,mem_singleton_iff] using hp.2
    have ep : p=(p.1,v₀) := Prod.ext rfl hpv
    exact ep ▸ hB p.1 hp.1
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  have hQ : IsCompact Q := isCompact_uIcc.prod isCompact_uIcc
  have hne : Q.Nonempty := ⟨(u₀,v₀),left_mem_uIcc,left_mem_uIcc⟩
  obtain ⟨p,hp,hmin⟩ := hQ.exists_isMinOn hne
    (hX.radiusRegular.continuousOn.inf hY.radiusRegular.continuousOn)
  let r₀ := min (X.1 p) (Y.1 p)
  have hr₀ : 0 < r₀ := lt_min (hX.radiusPositive p hp (hstrict p hp))
    (hY.radiusPositive p hp (hstrict p hp))
  have hbound : ∀ q ∈ Q, r₀ ≤ X.1 q ∧ r₀ ≤ Y.1 q := by
    intro q hq
    have hm := hmin hq
    exact ⟨hm.trans (min_le_left _ _),hm.trans (min_le_right _ _)⟩
  exact gt17_uniqueness hr₀ (hX.toC1Wave hu hv hstrict) (hY.toC1Wave hu hv hstrict)
    (fun q hq => (hbound q hq).1) (fun q hq => (hbound q hq).2) hL hB

/-- Graph node GT-CT-14#uniqueness (L.380), propagation intermediate:
agreement on one positive-width centre strip propagates to the whole closed
triangle by finitely many GT-17 rectangles. The local strip agreement is the
remaining input of this intermediate, not a hypothesis of the target node. -/
theorem gtCt14Uniqueness_propagateStrip {Λ a b s : ℝ} (hs : 0 < s)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : ReducedWaveOn Λ (centreTriangle a b) X)
    (hY : ReducedWaveOn Λ (centreTriangle a b) Y)
    (hstrip : ∀ p ∈ centreTriangle a b, p.2-p.1 ≤ s → reducedValues X p=reducedValues Y p) :
    EqOn (reducedValues X) (reducedValues Y) (centreTriangle a b) := by
  have hind : ∀ n : ℕ, ∀ p ∈ centreTriangle a b,
      p.2-p.1 ≤ (3/2:ℝ)^n*s → reducedValues X p=reducedValues Y p := by
    intro n
    induction n with
    | zero => simpa only [pow_zero,one_mul] using hstrip
    | succ n ih =>
      intro p hp hgap
      let R := (3/2:ℝ)^n*s
      have hR : 0 < R := by dsimp only [R]; positivity
      by_cases hsmall : p.2-p.1 ≤ R
      · exact ih p hp hsmall
      let u₀ := p.1+R/2
      let v₀ := p.2-R/2
      let Q := uIcc u₀ p.1 ×ˢ uIcc v₀ p.2
      have hu : p.1 < u₀ := by dsimp only [u₀]; linarith
      have hv : v₀ < p.2 := by dsimp only [v₀]; linarith
      have hmid : u₀ < v₀ := by dsimp only [u₀,v₀]; linarith
      have hgap' : p.2-p.1 ≤ (3/2)*R := by
        dsimp only [R]
        rw [pow_succ] at hgap
        nlinarith [hgap]
      have hQsub : Q ⊆ centreTriangle a b := by
        intro q hq
        change q.1 ∈ uIcc u₀ p.1 ∧ q.2 ∈ uIcc v₀ p.2 at hq
        rw [uIcc_of_ge hu.le,uIcc_of_le hv.le] at hq
        exact ⟨hp.1.trans hq.1.1,by linarith [hq.1.2,hq.2.1],hq.2.2.trans hp.2.2⟩
      have hstrict : ∀ q ∈ Q, q.1 < q.2 := by
        intro q hq
        change q.1 ∈ uIcc u₀ p.1 ∧ q.2 ∈ uIcc v₀ p.2 at hq
        rw [uIcc_of_ge hu.le,uIcc_of_le hv.le] at hq
        linarith [hq.1.2,hq.2.1]
      have hU : UniqueDiffOn ℝ Q :=
        (uniqueDiffOn_uIcc_of_ne hu.ne').prod (uniqueDiffOn_uIcc_of_ne hv.ne)
      have he := gtCt14Uniqueness_rectangle (hX.restrict hQsub hU) (hY.restrict hQsub hU)
        hstrict (fun v hv' => by
          have hq : (u₀,v) ∈ Q := ⟨left_mem_uIcc,hv'⟩
          apply ih (u₀,v) (hQsub hq)
          rw [uIcc_of_le hv.le] at hv'
          dsimp only [u₀]
          linarith [hv'.2]) (fun u hu' => by
          have hq : (u,v₀) ∈ Q := ⟨hu',left_mem_uIcc⟩
          apply ih (u,v₀) (hQsub hq)
          rw [uIcc_of_ge hu.le] at hu'
          dsimp only [v₀]
          linarith [hu'.1])
      exact he (show p ∈ Q from ⟨right_mem_uIcc,right_mem_uIcc⟩)
  intro p hp
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((p.2-p.1)/s) (by norm_num : (1:ℝ) < 3/2)
  exact hind n p hp ((div_lt_iff₀ hs).mp hn).le


/--, coordinate convention L.85–90:
a radial-time field expressed in double-null coordinates. -/
noncomputable def toNullField (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := f ∘ rhoTMap

/--, coordinate convention L.85–90:
all three radial-time unknowns expressed in double-null coordinates. -/
noncomputable def toNullFields (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (toNullField X.1,toNullField X.2.1,toNullField X.2.2)

/-- Graph node GT-CT-14#uniqueness (L.380): the two closed triangles
are exactly related by the source coordinate change. -/
theorem gtCt14Uniqueness_nullDomain (t₀ δ : ℝ) :
    rhoTDomain (centreTriangle t₀ (t₀+δ))=deltaJ t₀ δ := by
  rw [Gt05b.gt05_rhoTDomain_centreTriangle]
  congr 1
  ring

/-- Graph node GT-CT-14#uniqueness (L.380): the coordinate change maps
the full closed null triangle to the full closed radial-time triangle. -/
theorem gtCt14Uniqueness_nullMaps {t₀ δ : ℝ} :
    MapsTo rhoTMap (centreTriangle t₀ (t₀+δ)) (deltaJ t₀ δ) := by
  intro p hp
  rw [← gtCt14Uniqueness_nullDomain]
  change rhoTInv (rhoTMap p) ∈ centreTriangle t₀ (t₀+δ)
  simpa only [rhoTInv_rhoTMap] using hp

/-- Graph node GT-CT-14#uniqueness (L.380): finite regularity transfers
to null coordinates using only regularity on the original domain. -/
theorem gtCt14Uniqueness_nullRegular {t₀ δ : ℝ} {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (deltaJ t₀ δ)) :
    ContDiffOn ℝ n (toNullField f) (centreTriangle t₀ (t₀+δ)) := by
  have hm : ContDiff ℝ n rhoTMap := by unfold rhoTMap; fun_prop
  exact hf.comp hm.contDiffOn gtCt14Uniqueness_nullMaps

/-- Graph node GT-CT-14#uniqueness (L.380): the actual frozen null first
partials are the source's linear combinations of radial-time partials. -/
theorem gtCt14Uniqueness_nullFirst {t₀ δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ)) {p : ℝ × ℝ}
    (hp : p ∈ centreTriangle t₀ (t₀+δ)) :
    partialU (centreTriangle t₀ (t₀+δ)) (toNullField f) p =
      (partialV (deltaJ t₀ δ) f (rhoTMap p)-partialU (deltaJ t₀ δ) f (rhoTMap p))/2 ∧
    partialV (centreTriangle t₀ (t₀+δ)) (toNullField f) p =
      (partialV (deltaJ t₀ δ) f (rhoTMap p)+partialU (deltaJ t₀ δ) f (rhoTMap p))/2 := by
  let D := deltaJ t₀ δ
  let T := centreTriangle t₀ (t₀+δ)
  have hu : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle (by linarith)
  have he : (rhoTMapLinear : ℝ × ℝ → ℝ × ℝ)=rhoTMap := by
    funext q
    ext <;> simp [rhoTMapLinear,rhoTMap,smul_eq_mul] <;> ring
  have hm : HasFDerivAt rhoTMap rhoTMapLinear p := by
    rw [← he]
    exact rhoTMapLinear.hasFDerivAt
  have hd := (hf.differentiableOn one_ne_zero (rhoTMap p)
    (gtCt14Uniqueness_nullMaps hp)).hasFDerivWithinAt.comp p hm.hasFDerivWithinAt
      gtCt14Uniqueness_nullMaps
  have hd' : fderivWithin ℝ (toNullField f) T p =
      (fderivWithin ℝ f D (rhoTMap p)).comp rhoTMapLinear := hd.fderivWithin (hu p hp)
  constructor
  · change fderivWithin ℝ (toNullField f) T p (1,0) = _
    rw [hd',ContinuousLinearMap.comp_apply]
    rw [show rhoTMapLinear (1,0)=(-1/2,1/2) by norm_num [rhoTMapLinear],clm_apply_pair]
    dsimp only [partialU,partialV,D]
    ring
  · change fderivWithin ℝ (toNullField f) T p (0,1) = _
    rw [hd',ContinuousLinearMap.comp_apply]
    rw [show rhoTMapLinear (0,1)=(1/2,1/2) by norm_num [rhoTMapLinear],clm_apply_pair]
    dsimp only [partialU,partialV,D]
    ring

/-- Graph node GT-CT-14#uniqueness (L.380): the actual mixed null
partial is minus one quarter of the radial-time wave operator on the whole
closed triangle, including characteristic edges. -/
theorem gtCt14Uniqueness_nullMixed {t₀ δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (deltaJ t₀ δ)) {p : ℝ × ℝ}
    (hp : p ∈ centreTriangle t₀ (t₀+δ)) :
    partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) f) (rhoTMap p)-
      partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) f) (rhoTMap p) =
      -4*partialU (centreTriangle t₀ (t₀+δ))
        (partialV (centreTriangle t₀ (t₀+δ)) (toNullField f)) p := by
  have hu := uniqueDiffOn_centreTriangle (show t₀ < t₀+δ by linarith)
  have hnull := gtCt14Uniqueness_nullRegular hf
  have hp' : rhoTMap p ∈ rhoTDomain (centreTriangle t₀ (t₀+δ)) := by
    change rhoTInv (rhoTMap p) ∈ centreTriangle t₀ (t₀+δ)
    simpa only [rhoTInv_rhoTMap] using hp
  have he := waveOp_pullbackRhoT hu hnull hp'
    (by rw [rhoTInv_rhoTMap]; exact mem_closure_interior_centreTriangle (by linarith) hp)
  have hback : pullbackRhoT (toNullField f)=f := by
    funext q
    simp only [pullbackRhoT,toNullField,Function.comp_apply,rhoTMap_rhoTInv]
  simpa only [hback,gtCt14Uniqueness_nullDomain,rhoTInv_rhoTMap] using he

/-- Graph node GT-CT-14#uniqueness (L.380): a member of the source's
landed classUJ supplies the minimal reduced null-wave carrier, with parameter
-|Lambda|. Thus no constraints or extra regularity enter the GT-17 bridge. -/
theorem gtCt14Uniqueness_toReduced {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ReducedWaveOn (-|Λ|) (centreTriangle t₀ (t₀+δ)) (toNullFields X) := by
  rcases hX with ⟨hr,hω,hφ,hrpos,hφeq,hreq,hωeq,_hc⟩
  have hr2 : ContDiffOn ℝ 2 X.1 (deltaJ t₀ δ) := hr.of_le (by norm_num)
  refine ⟨uniqueDiffOn_centreTriangle (by linarith),gtCt14Uniqueness_nullRegular hr2,
    gtCt14Uniqueness_nullRegular hω,gtCt14Uniqueness_nullRegular hφ,?_,?_⟩
  · intro p hp hlt
    exact hrpos (rhoTMap p) ⟨gtCt14Uniqueness_nullMaps hp,
      by change (rhoTMap p).1 ≠ 0; dsimp only [rhoTMap]; linarith⟩
  · intro p hp hlt
    let q := rhoTMap p
    have hq := gtCt14Uniqueness_nullMaps hp
    have hq' : q ∈ deltaJ t₀ δ \ centreGamma :=
      ⟨hq,by change q.1 ≠ 0; dsimp only [q,rhoTMap]; linarith⟩
    have hRp : X.1 q ≠ 0 := (hrpos q hq').ne'
    obtain ⟨hrU,hrV⟩ := gtCt14Uniqueness_nullFirst hδ (hr.of_le (by norm_num)) hp
    obtain ⟨hfU,hfV⟩ := gtCt14Uniqueness_nullFirst hδ (hφ.of_le (by norm_num)) hp
    have hrW := gtCt14Uniqueness_nullMixed hδ hr2 hp
    have hwW := gtCt14Uniqueness_nullMixed hδ hω hp
    have hfW := gtCt14Uniqueness_nullMixed hδ hφ hp
    have her := hreq q hq
    have hew := hωeq q hq
    have hef := hφeq q hq'
    dsimp only [q] at her hew hef hRp
    apply Prod.ext
    · change partialU _ (partialV _ (toNullField X.1)) p =
        -|Λ|/2*Real.exp (X.2.1 (rhoTMap p))*X.1 (rhoTMap p)
      linear_combination (hrW-her)/4
    · apply Prod.ext
      · change partialU _ (partialV _ (toNullField X.2.1)) p =
          -(partialU _ (toNullField X.2.2) p * partialV _ (toNullField X.2.2) p)+
            -|Λ|/2*Real.exp (X.2.1 (rhoTMap p))
        rw [hfU,hfV]
        linear_combination (hwW-hew)/4
      · change partialU _ (partialV _ (toNullField X.2.2)) p =
          -(partialU _ (toNullField X.1) p*partialV _ (toNullField X.2.2) p+
            partialV _ (toNullField X.1) p*partialU _ (toNullField X.2.2) p)/
              (2*X.1 (rhoTMap p))
        rw [hrU,hrV,hfU,hfV]
        field_simp [hRp] at hef ⊢
        nlinarith [congrArg (fun z => z*X.1 (rhoTMap p)) hfW]

/-- Graph node GT-CT-14#uniqueness (L.380), source-carrier propagation
intermediate: once local agreement on any positive centre strip is proved,
GT-17 gives equality everywhere for the original classUJ solutions. -/
theorem gtCt14Uniqueness_of_strip {Λ t₀ δ s : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hs : 0 < s)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ)
    (hstrip : ∀ p ∈ deltaJ t₀ δ, p.1 ≤ s → reducedValues X p=reducedValues Y p) :
    EqOn (reducedValues X) (reducedValues Y) (deltaJ t₀ δ) := by
  have hnX := gtCt14Uniqueness_toReduced hδ hX
  have hnY := gtCt14Uniqueness_toReduced hδ hY
  have he := gtCt14Uniqueness_propagateStrip (s := 2*s) (by positivity) hnX hnY
    (fun p hp hgap => hstrip (rhoTMap p) (gtCt14Uniqueness_nullMaps hp)
      (by dsimp only [rhoTMap]; linarith))
  intro q hq
  have hp : rhoTInv q ∈ centreTriangle t₀ (t₀+δ) := by
    change q ∈ rhoTDomain (centreTriangle t₀ (t₀+δ))
    simpa only [gtCt14Uniqueness_nullDomain] using hq
  simpa only [reducedValues,toNullFields,toNullField,Function.comp_apply,rhoTMap_rhoTInv] using he hp


/-- Graph node GT-CT-14#uniqueness (L.377–378): pure second partials
also commute with restriction to a closed subtriangle, at its vertices too. -/
theorem gtCt14Uniqueness_restrictSecond {D E : Set (ℝ × ℝ)} (hsub : E ⊆ D)
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ E) :
    partialU E (partialU E f) p=partialU D (partialU D f) p ∧
      partialV E (partialV E f) p=partialV D (partialV D f) p := by
  have hU : EqOn (partialU E f) (partialU D f) E :=
    fun q hq => (gtCt14Uniqueness_restrictPartials hsub hD hE hf hq).1
  have hV : EqOn (partialV E f) (partialV D f) E :=
    fun q hq => (gtCt14Uniqueness_restrictPartials hsub hD hE hf hq).2.1
  have hdU : ContDiffOn ℝ 1 (partialU D f) D := contDiffOn_dirD hD hf
  have hdV : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_dirD hD hf
  constructor
  · rw [partialU_congr hU hp]
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0))
      (fderivWithin_subset hsub (hE p hp) (hdU.differentiableOn one_ne_zero p (hsub hp)))
  · rw [partialV_congr hV hp]
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
      (fderivWithin_subset hsub (hE p hp) (hdV.differentiableOn one_ne_zero p (hsub hp)))

/-- Graph node GT-CT-14#uniqueness (L.377–378): restricting an arbitrary
solution to any positive-width closed subtriangle preserves exactly classUJ,
with the same centre datum restricted to its new interval. -/
theorem gtCt14Uniqueness_restrictClass {Λ t₀ δ a η : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hsub : deltaJ a η ⊆ deltaJ t₀ δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) : X ∈ classUJ Λ F a η := by
  rcases hX with ⟨hr,hw,hf,hrpos,hfeq,hreq,hweq,hc⟩
  have hD := uniqueDiffOn_deltaJ t₀ hδ
  have hE := uniqueDiffOn_deltaJ a hη
  have hr2 : ContDiffOn ℝ 2 X.1 (deltaJ t₀ δ) := hr.of_le (by norm_num)
  refine ⟨hr.mono hsub,hw.mono hsub,hf.mono hsub,
    fun p hp => hrpos p ⟨hsub hp.1,hp.2⟩,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hrU,hrV,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hr2 hp.1
    obtain ⟨hfU,hfV,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hf hp.1
    obtain ⟨hfUU,hfVV⟩ := gtCt14Uniqueness_restrictSecond hsub hD hE hf hp.1
    rw [hrU,hrV,hfU,hfV,hfUU,hfVV]
    exact hfeq p ⟨hsub hp.1,hp.2⟩
  · intro p hp
    obtain ⟨hrUU,hrVV⟩ := gtCt14Uniqueness_restrictSecond hsub hD hE hr2 hp
    rw [hrUU,hrVV]
    exact hreq p (hsub hp)
  · intro p hp
    obtain ⟨hfU,hfV,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hf hp
    obtain ⟨hwUU,hwVV⟩ := gtCt14Uniqueness_restrictSecond hsub hD hE hw hp
    rw [hfU,hfV,hwUU,hwVV]
    exact hweq p (hsub hp)
  · intro p hp
    obtain ⟨hrU,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hr2 hp.1
    obtain ⟨hwU,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hw hp.1
    obtain ⟨hfU,_⟩ := gtCt14Uniqueness_restrictPartials hsub hD hE hf hp.1
    rw [hrU,hwU,hfU]
    exact hc p ⟨hsub hp.1,hp.2⟩

/-- Graph node GT-CT-14#uniqueness (L.375–378): every landed exact-order
seminorm on a positive-width subtriangle is bounded by the original one.
This makes the common metric bound uniform over all translated subtriangles. -/
theorem gtCt14Uniqueness_restrictNorm {t₀ δ a η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hsub : deltaJ a η ⊆ deltaJ t₀ δ) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (deltaJ t₀ δ)) :
    _root_.CriticalCollapse.Inv.fieldOrderNorm n (deltaJ a η) f ≤
      _root_.CriticalCollapse.Inv.fieldOrderNorm n (deltaJ t₀ δ) f := by
  apply Loc4D2.fieldOrderNorm_le_of_pointwise
  · exact _root_.CriticalCollapse.Inv.fieldOrderNorm_nonneg _ _ _
  · intro d p hp
    have he := iteratedFDerivWithin_subset hsub (uniqueDiffOn_deltaJ a hη)
      (uniqueDiffOn_deltaJ t₀ hδ) hf hp
    have hev := congrArg (fun L => L (fun i => _root_.CriticalCollapse.Inv.coordDir (d i))) he
    change |(_root_.CriticalCollapse.Inv.fieldPartial n (deltaJ a η) f p d)| ≤ _
    rw [show _root_.CriticalCollapse.Inv.fieldPartial n (deltaJ a η) f p d =
      _root_.CriticalCollapse.Inv.fieldPartial n (deltaJ t₀ δ) f p d from hev]
    exact Loc4D3.abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ)
      (uniqueDiffOn_deltaJ t₀ hδ) hf (hsub hp) d

/-- Graph node GT-CT-14#uniqueness (L.378): the translated subtriangles
of any fixed admissible width cover the entire strip rho≤s/2. -/
theorem gtCt14Uniqueness_stripCover {t₀ δ s : ℝ} (_hs : 0 < s) (hsδ : s ≤ δ)
    {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) (hρ : p.1 ≤ s/2) :
    ∃ a : ℝ, deltaJ a s ⊆ deltaJ t₀ δ ∧ p ∈ deltaJ a s := by
  let a := max t₀ (p.2+p.1-s)
  have ha0 : t₀ ≤ a := le_max_left _ _
  have ha1 : p.2+p.1-s ≤ a := le_max_right _ _
  have ha2 : a ≤ p.2-p.1 := max_le (by linarith [hp.2.2.1]) (by linarith)
  have ha3 : a+s ≤ t₀+δ := by
    dsimp only [a]
    rw [← max_add_add_right]
    exact max_le (by linarith) (by linarith [hp.2.2.2])
  refine ⟨a,?_,hp.1,hρ,by linarith,by linarith⟩
  intro q hq
  exact ⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩

end CriticalCollapse.SmallSet2
