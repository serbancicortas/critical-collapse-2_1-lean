module

public import CriticalCollapse.Proofs.Goursat.GT17
public import CriticalCollapse.Proofs.P66ExtB.IncomingRadialChart
public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.P66ExtB.RadialChart
public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB

open Set Geom

/-- Graph node BNASM-CINEXT (BNASM-CLOSE §5.2): the exterior solution
agrees with a retained solution on their common exterior rectangle once
their two characteristic traces agree. Compactness supplies the radius
lower bound needed by GT-17. -/
theorem exterior_eq_of_characteristic_traces
    {Λ a b W : ℝ} {D : Set (ℝ × ℝ)}
    {ΩE rE φE Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hW : 0 < W)
    (hsub : exteriorRectangle a b W ⊆ D)
    (hExt : IsDoubleNullSolution 3 Λ (exteriorRectangle a b W) ΩE rE φE)
    (hFull : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hExtPos : ∀ p ∈ exteriorRectangle a b W, 0 < rE p)
    (hFullPos : ∀ p ∈ exteriorRectangle a b W, 0 < r p)
    (hData : ∀ p ∈ dataR a b 0 W, ΩE p = Ω p ∧ rE p = r p ∧ φE p = φ p) :
    ∀ p ∈ exteriorRectangle a b W, ΩE p = Ω p ∧ rE p = r p ∧ φE p = φ p := by
  let Q := exteriorRectangle a b W
  have hQU : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW)
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hnQ : Q.Nonempty := ⟨(a,0), ⟨le_rfl,hab.le⟩, ⟨le_rfl,hW.le⟩⟩
  have hFullQ := Model2.isDoubleNullSolution_mono hFull hsub hQU
  obtain ⟨pE,hpE,hminE⟩ := hQ.exists_isMinOn hnQ hExt.2.2.2.1.continuousOn
  obtain ⟨p,hp,hmin⟩ := hQ.exists_isMinOn hnQ hFullQ.2.2.2.1.continuousOn
  have hQeq : uIcc b a ×ˢ uIcc 0 W = Q := by
    rw [uIcc_comm b a, uIcc_of_le hab.le, uIcc_of_le hW.le]
    rfl
  change ∀ p ∈ Q, ΩE p = Ω p ∧ rE p = r p ∧ φE p = φ p
  rw [← hQeq]
  refine Goursat.gt17_uniqueness_doubleNull (k := 3) (Λ := Λ)
    (lt_min (hExtPos pE hpE) (hFullPos p hp)) ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hQeq]
  · rwa [hQeq]
  · rw [hQeq]
    exact fun x hx => (min_le_left _ _).trans (hminE hx)
  · rw [hQeq]
    exact fun x hx => (min_le_right _ _).trans (hmin hx)
  · rw [uIcc_of_le hW.le]
    exact fun v hv => hData (b,v) (Or.inl ⟨by simp,hv⟩)
  · rw [uIcc_comm b a, uIcc_of_le hab.le]
    exact fun u hu => hData (u,0) (Or.inr ⟨hu,by simp⟩)

/-- Graph node BNASM-CINEXT (BNASM-CLOSE §5.2): after identifying the
exterior fields, the restricted and full initial-cone Bondi scalars have
equal one-sided jets at every radius in the exterior image. -/
theorem exterior_bondi_jets_of_characteristic_traces
    {Λ a b W l h : ℝ} {D : Set (ℝ × ℝ)}
    {ΩE rE φE Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hW : 0 < W)
    (hsub : exteriorRectangle a b W ⊆ D)
    (hExt : IsDoubleNullSolution 3 Λ (exteriorRectangle a b W) ΩE rE φE)
    (hFull : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hExtPos : ∀ p ∈ exteriorRectangle a b W, 0 < rE p)
    (hFullPos : ∀ p ∈ exteriorRectangle a b W, 0 < r p)
    (hData : ∀ p ∈ dataR a b 0 W, ΩE p = Ω p ∧ rE p = r p ∧ φE p = φ p)
    (hSlice : BondiConv2.fixedUSlice D a = Icc l h)
    (hSlope : ∀ v ∈ Icc l h, 0 < partialV D r (a,v)) :
    let Q := exteriorRectangle a b W
    let I := Icc (0:ℝ) W
    (fun v => rE (a,v)) '' I = (fun v => r (a,v)) '' I ∧
    ∀ ρ ∈ (fun v => rE (a,v)) '' I, ∀ j ≤ 3,
      iteratedDerivWithin j (bondiScalar Q rE φE a)
        (BondiConv2.fixedUSlice (Gt36.bondiMap rE '' Q) a) ρ =
      iteratedDerivWithin j (bondiScalar D r φ a)
        (BondiConv2.fixedUSlice (Gt36.bondiMap r '' D) a) ρ := by
  intro Q I
  let R := fun v => r (a,v)
  let RE := fun v => rE (a,v)
  let f := bondiScalar D r φ a
  have hQline (v : ℝ) (hv : v ∈ I) : (a,v) ∈ Q := ⟨⟨le_rfl,hab.le⟩,hv⟩
  have hIQ : BondiConv2.fixedUSlice Q a = I := by
    ext v
    exact ⟨fun hv => hv.2, hQline v⟩
  have hmap : MapsTo (fun v => (a,v)) (Icc l h) D := by
    intro v hv
    exact show v ∈ BondiConv2.fixedUSlice D a by rwa [hSlice]
  have hI : I ⊆ Icc l h := by
    intro v hv
    rw [← hSlice]
    exact hsub (hQline v hv)
  have hl := (hI (left_mem_Icc.mpr hW.le)).1
  have hh := (hI (right_mem_Icc.mpr hW.le)).2
  have hlh : l < h := hl.trans_lt (hW.trans_le hh)
  have hR : ContDiffOn ℝ 4 R (Icc l h) :=
    hFull.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hR' (v : ℝ) (hv : v ∈ Icc l h) : 0 < derivWithin R (Icc l h) v := by
    have hUnique : UniqueDiffWithinAt ℝ (BondiConv2.fixedUSlice D a) v := by
      rw [hSlice]
      exact uniqueDiffOn_Icc hlh v hv
    have hDiff := hFull.2.2.2.1.differentiableOn (by norm_num) (a,v) (hmap hv)
    have heq := BondiConv2.derivWithin_fixedUSlice_eq_partialV hUnique hDiff
    rw [hSlice] at heq
    rw [show derivWithin R (Icc l h) v = partialV D r (a,v) from heq]
    exact hSlope v hv
  obtain ⟨hends,himage,hV,hleft,_,hVreg⟩ := radialChart_interval hlh hR hR'
  have hφ := hFull.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hf : ContDiffOn ℝ 3 f (Icc (R l) (R h)) := by
    change ContDiffOn ℝ 3 (fun ρ => φ (a,Function.invFunOn R (BondiConv2.fixedUSlice D a) ρ)) _
    rw [hSlice]
    exact hφ.comp (hVreg.of_le (by norm_num)) hV
  have hEq := exterior_eq_of_characteristic_traces hab hW hsub hExt hFull
    hExtPos hFullPos hData
  have hRad : EqOn RE R I := fun v hv => (hEq _ (hQline v hv)).2.1
  have hIm : RE '' I = R '' I := hRad.image_eq
  have hMono : StrictMonoOn R (Icc l h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l h) hR.continuousOn
    intro v hv
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv)]
    exact hR' v (interior_subset hv)
  have hLocEnds := hMono (hI (left_mem_Icc.mpr hW.le)) (hI (right_mem_Icc.mpr hW.le)) hW
  have hLocImage : RE '' I = Icc (R 0) (R W) := hIm.trans <|
    (hR.continuousOn.mono hI).image_Icc_of_monotoneOn hW.le (hMono.monotoneOn.mono hI)
  have hLocSub : Icc (R 0) (R W) ⊆ Icc (R l) (R h) := by
    rw [← hLocImage,hIm,← himage]
    exact image_mono hI
  have hTrace : EqOn (f ∘ RE) (fun v => φE (a,v)) I := by
    intro v hv
    change bondiScalar D r φ a (RE v) = φE (a,v)
    rw [hRad hv,bondiScalar,hSlice,show Function.invFunOn R (Icc l h) (R v) = v from hleft (hI hv)]
    exact (hEq _ (hQline v hv)).2.2.symm
  refine ⟨hIm,?_⟩
  intro ρ hρ j hj
  simp only [fixedUSlice_bondiImage,hIQ,hSlice]
  change iteratedDerivWithin j _ (RE '' I) ρ =
    iteratedDerivWithin j f (R '' Icc l h) ρ
  rw [hLocImage,himage]
  change iteratedDerivWithin j (fun ρ =>
    φE (a,Function.invFunOn RE (BondiConv2.fixedUSlice Q a) ρ)) _ ρ = _
  rw [hIQ]
  exact incomingRadialJet_from_trace hends hLocEnds hLocImage hLocSub
    (hf.of_le (by exact_mod_cast hj)) hTrace ρ hρ

/-- Graph node BNASM-CINEXT (BNASM-CLOSE §5.2), with characteristic
data from the attained zero edge and prescribed outgoing cone. The
outgoing Raychaudhuri equation identifies its lapse from the radius and
scalar traces and the corner lapse inherited from the zero edge. -/
theorem exterior_bondi_jets_of_attained_data
    {Λ a b W l h : ℝ} {D : Set (ℝ × ℝ)}
    {ΩE rE φE Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hW : 0 < W)
    (hsub : exteriorRectangle a b W ⊆ D)
    (hExt : IsDoubleNullSolution 3 Λ (exteriorRectangle a b W) ΩE rE φE)
    (hFull : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hExtPos : ∀ p ∈ exteriorRectangle a b W, 0 < rE p)
    (hFullPos : ∀ p ∈ exteriorRectangle a b W, 0 < r p)
    (hZero : ∀ u ∈ Icc a b, ΩE (u,0) = Ω (u,0) ∧ rE (u,0) = r (u,0) ∧ φE (u,0) = φ (u,0))
    (hOut : ∀ v ∈ Icc 0 W, rE (b,v) = r (b,v) ∧ φE (b,v) = φ (b,v))
    (hOutSlope : ∀ v ∈ Icc 0 W, 0 < partialV D r (b,v))
    (hSlice : BondiConv2.fixedUSlice D a = Icc l h)
    (hSlope : ∀ v ∈ Icc l h, 0 < partialV D r (a,v)) :
    let Q := exteriorRectangle a b W
    let I := Icc (0:ℝ) W
    (fun v => rE (a,v)) '' I = (fun v => r (a,v)) '' I ∧
    ∀ ρ ∈ (fun v => rE (a,v)) '' I, ∀ j ≤ 3,
      iteratedDerivWithin j (bondiScalar Q rE φE a)
        (BondiConv2.fixedUSlice (Gt36.bondiMap rE '' Q) a) ρ =
      iteratedDerivWithin j (bondiScalar D r φ a)
        (BondiConv2.fixedUSlice (Gt36.bondiMap r '' D) a) ρ := by
  have hQOut (v : ℝ) (hv : v ∈ Icc 0 W) : (b,v) ∈ exteriorRectangle a b W :=
    ⟨⟨hab.le,le_rfl⟩,hv⟩
  have hOutLapse := RrChainD.strip2G_outgoingLapse_unique hW hExt hFull hQOut
    (fun v hv => hsub (hQOut v hv)) (fun v hv => (hOut v hv).1)
    (fun v hv => (hOut v hv).2) hOutSlope (hZero b ⟨hab.le,le_rfl⟩).1
  have hData : ∀ p ∈ dataR a b 0 W, ΩE p = Ω p ∧ rE p = r p ∧ φE p = φ p := by
    rintro ⟨u,v⟩ (⟨hu,hv⟩ | ⟨hu,hv⟩)
    · change u ∈ ({b} : Set ℝ) at hu
      obtain rfl := mem_singleton_iff.mp hu
      exact ⟨hOutLapse v hv,hOut v hv⟩
    · change v ∈ ({0} : Set ℝ) at hv
      obtain rfl := mem_singleton_iff.mp hv
      exact hZero u hu
  exact exterior_bondi_jets_of_characteristic_traces hab hW hsub hExt hFull
    hExtPos hFullPos hData hSlice hSlope

/-- Graph node P:exterior-region-epsilon-proposition#c-in-convergence-exterior
(TeX L.2844–2848), identification step. Transfer the complete local
common-radius estimate to the retained initial cone with the same
coefficient, cutoff, radius margin and orders zero through two. -/
theorem exterior_cInConvergence_transfer_to_retained_cone
    {Λ a W εStar upperBg : ℝ} {b l h : ℝ → ℝ}
    {D : ℝ → Set (ℝ × ℝ)} {DBg : Set (ℝ × ℝ)}
    {ΩE rE φE Ω r φ : ℝ → ℝ × ℝ → ℝ} {rBg φBg : ℝ × ℝ → ℝ}
    (hW : 0 < W) :
    let Q := fun ε => exteriorRectangle a (b ε) W
    let I := Icc (0:ℝ) W
    let JBg := BondiConv2.fixedUSlice (Gt36.bondiMap rBg '' DBg) a
    let fBg := bondiScalar DBg rBg φBg a
    (∀ ε ∈ Ioo 0 εStar,
      a < b ε ∧ Q ε ⊆ D ε ∧
      IsDoubleNullSolution 3 Λ (Q ε) (ΩE ε) (rE ε) (φE ε) ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      (∀ p ∈ Q ε, 0 < rE ε p ∧ 0 < r ε p) ∧
      (∀ u ∈ Icc a (b ε),
        ΩE ε (u,0) = Ω ε (u,0) ∧ rE ε (u,0) = r ε (u,0) ∧ φE ε (u,0) = φ ε (u,0)) ∧
      (∀ v ∈ I, rE ε (b ε,v) = r ε (b ε,v) ∧ φE ε (b ε,v) = φ ε (b ε,v)) ∧
      (∀ v ∈ I, 0 < partialV (D ε) (r ε) (b ε,v)) ∧
      BondiConv2.fixedUSlice (D ε) a = Icc (l ε) (h ε) ∧
      (∀ v ∈ Icc (l ε) (h ε), 0 < partialV (D ε) (r ε) (a,v))) →
    (∃ C > 0, ∃ δ ∈ Ioc 0 εStar, ∀ ε ∈ Ioo 0 δ,
      ∀ ρ ∈ (fun v => rE ε (a,v)) '' I, ρ ∈ Icc 0 upperBg ∧
      ∀ j ≤ 2,
        |iteratedDerivWithin j (bondiScalar (Q ε) (rE ε) (φE ε) a)
          (BondiConv2.fixedUSlice (Gt36.bondiMap (rE ε) '' Q ε) a) ρ -
          iteratedDerivWithin j fBg JBg ρ| ≤ C*ε) →
    ∃ C > 0, ∃ δ ∈ Ioc 0 εStar, ∀ ε ∈ Ioo 0 δ,
      ∀ ρ ∈ (fun v => r ε (a,v)) '' I, ρ ∈ Icc 0 upperBg ∧
      ∀ j ≤ 2,
        |iteratedDerivWithin j (bondiScalar (D ε) (r ε) (φ ε) a)
          (BondiConv2.fixedUSlice (Gt36.bondiMap (r ε) '' D ε) a) ρ -
          iteratedDerivWithin j fBg JBg ρ| ≤ C*ε := by
  intro Q I JBg fBg hMembers hLocal
  obtain ⟨C,hC,δ,hδ,hLocal⟩ := hLocal
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ε hε ρ hρ
  obtain ⟨hab,hsub,hExt,hFull,hPos,hZero,hOut,hOutSlope,hSlice,hSlope⟩ :=
    hMembers ε ⟨hε.1,hε.2.trans_le hδ.2⟩
  obtain ⟨hImage,hJets⟩ := exterior_bondi_jets_of_attained_data hab hW hsub hExt hFull
    (fun p hp => (hPos p hp).1) (fun p hp => (hPos p hp).2) hZero hOut hOutSlope hSlice hSlope
  have hρE := hImage.symm ▸ hρ
  obtain ⟨hMargin,hBound⟩ := hLocal ε hε ρ hρE
  refine ⟨hMargin,fun j hj => ?_⟩
  rw [← hJets ρ hρE j (hj.trans (by decide))]
  exact hBound j hj

end CriticalCollapse.P66ExtB
