module

public import CriticalCollapse.Proofs.Prio10.ExteriorDecomposition
public import CriticalCollapse.Proofs.RrChainD.MixedChartTransfer

@[expose] public section
namespace CriticalCollapse.Prio10
open Set B0 BdFam DoubleNull GammaCe Geom Gt36 LocRi191 RrChainD Rrx294

/-- BD-DEC (P65-BONDI-DIFFS L.97–102), internal implication from the
covered physical strip furnished by STRIP2-B. The renormalization is
constructed on the prescribed outgoing background, and the positive
outgoing radius derivative is transported from the common cone datum. -/
theorem bdDec_on_covered_physical_strip {n : ℕ} {Λ uIn t V eps : ℝ}
    (hΛ : Λ < 0) (hu : uIn < t) (ht : t < 0) (hV : V < 0)
    (he : 0 ≤ eps) (he1 : eps ≤ 1)
    {D : Set (ℝ × ℝ)} {Ob rb pb : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ D Ob rb pb)
    (hBgStrip : Icc uIn t ×ˢ Icc V 0 ⊆ D)
    (hBgV : ∀ p ∈ D, 0 < partialV D rb p)
    {O r φ : ℝ × ℝ → ℝ}
    (hPhys : IsDoubleNullSolution 3 Λ (strip2 uIn t V) O r φ)
    (hRadiusNonneg : ∀ p ∈ strip2 uIn t V, 0 ≤ r p)
    (hRadius : ∀ x ∈ Icc V 0, r (t,x) = rb (t,x)) :
    let w := tildeV eps ((Elem.b0c n)^2) |t| (fun x => bondiGamma D Ob rb (t,x))
    let wE := w V
    let fi := Function.invFunOn w (Icc V 0)
    let Dw := RiiEps.strip uIn t wE
    let Ωw := fun p : ℝ × ℝ =>
      O (p.1,fi p.2) / derivWithin w (Icc V 0) (fi p.2)
    let rw := fun p : ℝ × ℝ => r (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => φ (p.1,fi p.2)
    ∀ u ∈ Icc uIn t,
      (∀ q : KFamily,
        |q.value Dw Ωw rw φw (u,0) - q.scale eps * q.value D Ob rb pb (u,0)| ≤
        |q.value Dw Ωw rw φw (u,wE) - q.scale eps * q.value D Ob rb pb (u,V)| +
        (∫ x in wE..0, |partialV Dw (q.value Dw Ωw rw φw) (u,x)|) +
        ∫ x in V..0, |partialV D (q.value D Ob rb pb) (u,x)|) ∧
      (|bondiGammabar Dw rw (u,0) - bondiGammabar D rb (u,0)| ≤
        |bondiGammabar Dw rw (u,wE) - bondiGammabar D rb (u,V)| +
        (∫ x in wE..0, |partialV Dw (bondiGammabar Dw rw) (u,x)|) +
        ∫ x in V..0, |partialV D (bondiGammabar D rb) (u,x)|) ∧
      (|partialU Dw φw (u,0) - (1-eps) * partialU D pb (u,0)| ≤
        |partialU Dw φw (u,wE) - (1-eps) * partialU D pb (u,V)| +
        (∫ x in wE..0, |partialV Dw (partialU Dw φw) (u,x)|) +
        ∫ x in V..0, |partialV D (partialU D pb) (u,x)|) := by
  intro w wE fi Dw Ωw rw φw
  let I := Icc V 0
  let Q := Icc uIn t ×ˢ I
  have hEdge (x : ℝ) (hx : x ∈ I) : (t,x) ∈ Q := ⟨⟨hu.le,le_rfl⟩,hx⟩
  have hγ : ContDiffOn ℝ 3 (fun x => bondiGamma D Ob rb (t,x)) I :=
    ((hBg.2.2.1.mono hBgStrip).div
      ((Calc.contDiffOn_partialV hBg.2.1 hBg.2.2.2.1).mono hBgStrip)
      (fun p hp => (hBgV p (hBgStrip hp)).ne')).comp (contDiffOn_const.prodMk contDiffOn_id) hEdge
  have hγpos (x : ℝ) (hx : x ∈ I) : 0 < bondiGamma D Ob rb (t,x) :=
    div_pos (hBg.2.2.2.2.2.1 _ (hBgStrip (hEdge x hx))) (hBgV _ (hBgStrip (hEdge x hx)))
  let base := fun x => 2*|t|^(Elem.b0c n)^2 / bondiGamma D Ob rb (t,x)
  have hBasePos (x : ℝ) (hx : x ∈ I) : 0 < base x :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)) (hγpos x hx)
  have hJac : ContDiffOn ℝ 3 (fun x => base x^(eps*(2-eps))) I :=
    (contDiffOn_const.div hγ (fun x hx => (hγpos x hx).ne')).rpow_const_of_ne
      (fun x hx => (hBasePos x hx).ne')
  have hDer x hx := tildeV_hasDerivWithinAt (eps := eps) (a := (Elem.b0c n)^2)
    (T := |t|) (VEnd := V) (V := x) hx hJac.continuousOn
  have hJpos (x : ℝ) (hx : x ∈ I) : 0 < derivWithin w I x := by
    rw [(hDer x hx).derivWithin (uniqueDiffOn_Icc hV x hx)]
    exact Real.rpow_pos_of_pos (hBasePos x hx) _
  have hW : ContDiffOn ℝ 4 w I := by
    refine (contDiffOn_succ_iff_derivWithin (n := 3) (uniqueDiffOn_Icc hV)).mpr
      ⟨fun x hx => (hDer x hx).differentiableWithinAt,by simp,?_⟩
    exact hJac.congr (fun x hx => ((hDer x hx).derivWithin (uniqueDiffOn_Icc hV x hx)))
  have hW0 : w 0 = 0 := by simp [w,tildeV]
  have hLeft : V ∈ I := ⟨le_rfl,hV.le⟩
  have hRight : 0 ∈ I := ⟨hV.le,le_rfl⟩
  have hWi := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show I.Nontrivial from ⟨V,hLeft,0,hRight,hV.ne⟩) hW (by norm_num) hJpos
  have hImg := hW.continuousOn.image_Icc_of_monotoneOn hV.le hWi.strictMonoOn.monotoneOn
  have hw : IsIncrDiffeoOn 4 w fi I (Icc (w V) (w 0)) := hImg ▸ hWi
  have hwE : wE < 0 := hW0 ▸ hw.strictMonoOn hLeft hRight hV
  have hRep := strip2G_mixedRectangleReparam hu hw
  have hQ : Q = strip2 uIn t V := by
    ext p
    exact ⟨fun hp => ⟨hp.1.1,hp.1.2,hp.2⟩,fun hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩⟩
  have hDw : Icc uIn t ×ˢ Icc (w V) (w 0) = Dw := by rw [hW0]; rfl
  have hLapse (p : ℝ × ℝ) (hp : p ∈ Q) :
      Ωw (id p.1,w p.2) =
        O p /
          (derivWithin id (Icc uIn t) p.1 * derivWithin w I p.2) := by
    dsimp only [Ωw,id_eq]
    rw [hw.leftInvOn hp.2,
      (hasDerivWithinAt_id p.1 _).derivWithin (uniqueDiffOn_Icc hu _ hp.1),one_mul]
  have hRen := (isDoubleNullSolution_reparam_iff hRep
    (fun p hp => by show rw (p.1,w p.2) = _; simp only [rw,hw.leftInvOn hp.2])
    (fun p hp => by show φw (p.1,w p.2) = _; simp only [φw,hw.leftInvOn hp.2])
    hLapse).mpr (hQ.symm ▸ hPhys)
  have hSol : IsDoubleNullSolution 3 Λ Dw Ωw rw φw := hDw ▸ hRen
  have hwMap (z : ℝ) (hz : z ∈ Icc wE 0) : fi z ∈ I :=
    hw.mapsTo_inv (hW0.symm ▸ hz)
  have hRnonneg (p : ℝ × ℝ) (hp : p ∈ Dw) : 0 ≤ rw p :=
    hRadiusNonneg (p.1,fi p.2) (hQ ▸ ⟨hp.1,hwMap _ hp.2⟩)
  have hEdgew (z : ℝ) (hz : z ∈ Icc wE 0) : (t,z) ∈ Dw := ⟨⟨hu.le,le_rfl⟩,hz⟩
  have hEdgePos (z : ℝ) (hz : z ∈ Icc wE 0) : 0 < partialV Dw rw (t,z) := by
    have hZi : z ∈ Icc (w V) (w 0) := hW0.symm ▸ hz
    have hB := trace_hasDerivWithinAt (fun x hx => hBgStrip (hEdge x hx))
      (hBg.2.2.2.1.differentiableOn (by norm_num) _ (hBgStrip (hEdge _ (hwMap z hz))))
    have hPull := hB.comp z (hw.symm.hasDerivWithinAt (by norm_num) hZi) hw.mapsTo_inv
    have hR := trace_hasDerivWithinAt hEdgew
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hEdgew z hz))
    have hEq (y : ℝ) (hy : y ∈ Icc wE 0) : rb (t,fi y) = rw (t,y) :=
      (hRadius (fi y) (hwMap y hy)).symm
    have hPull' := (hPull.mono (show Icc wE 0 ⊆ Icc (w V) (w 0) from hW0.symm ▸ Subset.rfl)).congr
      (fun y hy => (hEq y hy).symm) (hEq z hz).symm
    rw [← hR.derivWithin (uniqueDiffOn_Icc hwE z hz),
      hPull'.derivWithin (uniqueDiffOn_Icc hwE z hz)]
    exact mul_pos (hBgV _ (hBgStrip (hEdge _ (hwMap z hz)))) (hw.symm.derivWithin_pos (by norm_num) hZi)
  have hRpos := RiiEps.strip_radius_partialV_pos hΛ hSol hRnonneg hEdgePos
  intro u hU
  exact bdDec_closed_slices hBg hSol hBgV hRpos hV.le hwE.le he he1
    (fun x hx => hBgStrip ⟨hU,hx⟩) (fun x hx => ⟨hU,hx⟩)

end CriticalCollapse.Prio10
