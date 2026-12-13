module

public import CriticalCollapse.Proofs.BnChainA.MarchingDomains
public import CriticalCollapse.Proofs.BnChainA.MarchingStrip

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Goursat GtCore148

/-- Graph node BNC09-Rp-LOC#marching, one actual positive-width
induction step. From the old frozen solution and
its edge bounds, GT-10 constructs the new strip. Both source overlaps
are identified by GT-17; all top jets and equations on U_{k+1} follow
by closed-domain pasting. The width is the literal fixed aStarGT10.
This is an analytic step; the source family supplies the edge bounds. -/
theorem bnc09RpLoc_march_advance {Λ c H ρ D x : ℝ}
    (hρ : 0 < ρ) (hρH : ρ < H) (hD : 0 ≤ D) (hx : 0 < x) (hxH : x < H) :
    let a := aStarGT10 |Λ| (ρ/16) H D
    let s := max (x-a/2) 0
    let e := min (s+a) H
    ∀ X : ℝ × ℝ → ℝ × ℝ × ℝ,
    IsDoubleNullSolution 3 Λ (bncMarchDomain c H ρ x)
      (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) →
    (∀ p ∈ bncMarchDomain c H ρ x, (p.2-p.1)/4 ≤ (X p).1) →
    (∀ u ∈ Icc (c-e) (c-s),
      ‖derivWithin (fun t => X (t,c+ρ/2)) (Icc (c-e) (c-s)) u‖ ≤ D) →
    (∀ v ∈ Icc (c+ρ/2) (c+H), ‖X (c-s,v)‖ ≤ D ∧
      ‖derivWithin (fun t => X (c-s,t)) (Icc (c+ρ/2) (c+H)) v‖ ≤ D) →
    ∃ Z : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsDoubleNullSolution 3 Λ (bncMarchDomain c H ρ e)
        (fun p => Real.exp (Z p).2.1) (fun p => (Z p).1) (fun p => (Z p).2.2) ∧
      EqOn Z X (bncMarchDomain c H ρ x) ∧
      (∀ p ∈ bncMarchStrip c H ρ s e, ρ/16 ≤ (Z p).1) ∧
      min (x+a/2) H ≤ e ∧ x < e := by
  classical
  intro a s e X hX hr hdB hdL
  have hH : 0 < H := hρ.trans hρH
  have ha : 0 < a := aStarGT10_pos (abs_nonneg _) (by positivity) hH.le hD
  have hs : 0 ≤ s := le_max_right _ _
  have hsx : s < x := max_lt (by linarith) hx
  have hsH : s < H := hsx.trans hxH
  have hxe : x < e := lt_min (by linarith [le_max_left (x-a/2) 0]) hxH
  have heH : e ≤ H := min_le_right _ _
  have hse : s < e := hsx.trans hxe
  let U := bncMarchDomain c H ρ x
  let W := bncMarchStrip c H ρ s e
  let XB := fun u => X (u,c+ρ/2)
  let XL := fun v => X (c-s,v)
  have subB : Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+ρ) ⊆ U := by
    intro p hp
    exact Or.inl ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1],hp.2.2⟩⟩
  have subL : Icc (c-x) (c-s) ×ˢ Icc (c+ρ/2) (c+H) ⊆ U := by
    intro p hp
    exact Or.inr ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,⟨by linarith [hp.2.1],hp.2.2⟩⟩
  have hmB : MapsTo (fun u => (u,c+ρ/2)) (Icc (c-e) (c-s)) U := by
    intro u hu
    exact subB ⟨hu,le_rfl,by linarith⟩
  have hmL : MapsTo (fun v => (c-s,v)) (Icc (c+ρ/2) (c+H)) U := by
    intro v hv
    exact subL ⟨⟨by linarith,le_rfl⟩,hv⟩
  have cr : ContDiffOn ℝ 4 (fun p => (X p).1) U := hX.2.2.2.1
  have cw : ContDiffOn ℝ 3 (fun p => (X p).2.1) U := by
    have hh := hX.2.2.1.log (fun p _ => (Real.exp_pos (X p).2.1).ne')
    have he : (fun p => Real.log (Real.exp (X p).2.1))=(fun p => (X p).2.1) :=
      funext (fun _ => Real.log_exp _)
    rwa [he] at hh
  have cp : ContDiffOn ℝ 3 (fun p => (X p).2.2) U := hX.2.2.2.2.1
  have cx : ContDiffOn ℝ 3 X U := by
    simpa only [Prod.eta] using (cr.of_le (by norm_num)).prodMk (cw.prodMk cp)
  have cB : ContDiffOn ℝ 3 XB (Icc (c-e) (c-s)) := cx.comp (by fun_prop) hmB
  have cL : ContDiffOn ℝ 3 XL (Icc (c+ρ/2) (c+H)) := cx.comp (by fun_prop) hmL
  have rB : ContDiffOn ℝ 4 (fun u => (XB u).1) (Icc (c-e) (c-s)) :=
    cr.comp (by fun_prop) hmB
  have rL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc (c+ρ/2) (c+H)) :=
    cr.comp (by fun_prop) hmL
  have rayB : ∀ u ∈ Icc (c-e) (c-s), edgeRay (Icc (c-e) (c-s)) XB u=0 := by
    have hu : c-s ≠ c-e := by linarith
    have hv : c+ρ/2 ≠ c+ρ := by linarith
    have he := bnc09RpLoc_trace_constraints hu hv
      (Model2.isDoubleNullSolution_mono hX
        (by simpa only [uIcc_of_ge (by linarith : c-e ≤ c-s),
          uIcc_of_le (by linarith : c+ρ/2 ≤ c+ρ)] using subB)
        ((Goursat.uniqueDiffOn_uIcc_of_ne hu).prod (Goursat.uniqueDiffOn_uIcc_of_ne hv)))
    simpa only [uIcc_of_ge (by linarith : c-e ≤ c-s)] using he.1
  have rayL : ∀ v ∈ Icc (c+ρ/2) (c+H), edgeRay (Icc (c+ρ/2) (c+H)) XL v=0 := by
    have hu : c-s ≠ c-x := by linarith
    have hv : c+ρ/2 ≠ c+H := by linarith
    have he := bnc09RpLoc_trace_constraints hu hv
      (Model2.isDoubleNullSolution_mono hX
        (by simpa only [uIcc_of_ge (by linarith : c-x ≤ c-s),
          uIcc_of_le (by linarith : c+ρ/2 ≤ c+H)] using subL)
        ((Goursat.uniqueDiffOn_uIcc_of_ne hu).prod (Goursat.uniqueDiffOn_uIcc_of_ne hv)))
    simpa only [uIcc_of_le (by linarith : c+ρ/2 ≤ c+H)] using he.2
  obtain ⟨Y,hY,hrY,edgeL,edgeB,_⟩ := bnc09RpLoc_new_strip hρ hρH hD hs hsH XB XL rfl
    (by
      intro v hv
      have hh := hr _ (hmL hv)
      change (v-(c-s))/4 ≤ (XL v).1 at hh
      linarith [hv.1]) cB cL rB rL hdB hdL rayB rayL
  change IsDoubleNullSolution 3 Λ W _ _ _ at hY
  change ∀ p ∈ W, ρ/16 ≤ (Y p).1 at hrY
  have compare {l v : ℝ} (hlu : l < c-s) (hvv : c+ρ/2 < v)
      (hsubU : Icc l (c-s) ×ˢ Icc (c+ρ/2) v ⊆ U)
      (hsubW : Icc l (c-s) ×ˢ Icc (c+ρ/2) v ⊆ W) :
      EqOn X Y (Icc l (c-s) ×ˢ Icc (c+ρ/2) v) := by
    have hu : c-s ≠ l := ne_of_gt hlu
    have hv : c+ρ/2 ≠ v := ne_of_lt hvv
    have eU : uIcc (c-s) l=Icc l (c-s) := uIcc_of_ge hlu.le
    have eV : uIcc (c+ρ/2) v=Icc (c+ρ/2) v := uIcc_of_le hvv.le
    have he := bnc09RpLoc_overlap_agreement (by positivity : 0<ρ/16) hu hv hX hY
      (by simpa only [eU,eV] using hsubU) (by simpa only [eU,eV] using hsubW)
      (by
        intro p hp
        have hp' : p ∈ Icc l (c-s) ×ˢ Icc (c+ρ/2) v := by simpa only [eU,eV] using hp
        have hb := hr p (hsubU hp')
        linarith [hp'.1.2,hp'.2.1])
      (by intro p hp; exact hrY p (hsubW (by simpa only [eU,eV] using hp)))
      (by
        intro z hz
        have hp : (c-s,z) ∈ W := hsubW ⟨⟨hlu.le,le_rfl⟩,by simpa only [eV] using hz⟩
        have he := edgeL z hp.2
        exact ⟨(congrArg Prod.fst he).symm,
          (congrArg (fun t => t.2.1) he).symm,(congrArg (fun t => t.2.2) he).symm⟩)
      (by
        intro z hz
        have hp : (z,c+ρ/2) ∈ W := hsubW ⟨by simpa only [eU] using hz,le_rfl,hvv.le⟩
        have he := edgeB z hp.1
        exact ⟨(congrArg Prod.fst he).symm,
          (congrArg (fun t => t.2.1) he).symm,(congrArg (fun t => t.2.2) he).symm⟩)
    intro p hp
    have hh := he p (by simpa only [eU,eV] using hp)
    exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)
  have eqB := compare (by linarith : c-e<c-s) (by linarith : c+ρ/2<c+ρ) subB
    (by intro p hp; exact ⟨hp.1,⟨hp.2.1,by linarith [hp.2.2]⟩⟩)
  have eqL := compare (by linarith : c-x<c-s) (by linarith : c+ρ/2<c+H) subL
    (by intro p hp; exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,hp.2⟩)
  have eqI : EqOn X Y (U ∩ W) := by
    rw [show U ∩ W = _ from bnc09RpLoc_march_overlap hρ hρH hs hsx hxe.le heH]
    intro p hp
    exact hp.elim (fun h => eqB h) (fun h => eqL h)
  have closedU : IsClosed U := (isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)
  have closedW : IsClosed W := isClosed_Icc.prod isClosed_Icc
  obtain ⟨hZ,_,eq₁,eq₂⟩ := bnc09RpLoc_glue_overlapping_solutions closedU closedW
    (bnc09RpLoc_march_overlap_uniqueDiff hρ hρH hs hsx hxe.le heH) hX hY
    (fun p hp => ⟨congrArg Prod.fst (eqI hp),
      congrArg (fun t => t.2.1) (eqI hp),congrArg (fun t => t.2.2) (eqI hp)⟩)
  let Z := fun p =>
    ((if p ∈ U then (X p).1 else (Y p).1),
     (if p ∈ U then (X p).2.1 else (Y p).2.1),
     (if p ∈ U then (X p).2.2 else (Y p).2.2))
  refine ⟨Z,?_,?_,?_,Bnc293.bnc09RpLoc_march_step _ _ _,hxe⟩
  · rw [← bnc09RpLoc_march_domain_union hρ hρH.le hs hsx.le hxe.le heH]
    exact hZ
  · intro p hp
    exact Prod.ext (eq₁.1 hp) (Prod.ext (eq₁.2.1 hp) (eq₁.2.2 hp))
  · intro p hp
    rw [show (Z p).1=(Y p).1 from eq₂.1 hp]
    exact hrY p hp

end CriticalCollapse.BnChainA
