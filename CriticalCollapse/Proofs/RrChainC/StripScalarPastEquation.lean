module

public import CriticalCollapse.Proofs.RrChainC.StripScalarSource
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Rrx294 DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.2, 2.4): the approximate
scalar is C² on the characteristic rectangle and solves its approximate
wave equation there, with no values required above the rectangle. The
first V partial is the outgoing data partial times the square-root factor. -/
theorem strip2B_approximateScalarPast {u uEnd VEnd V : ℝ} {φ : ℝ × ℝ → ℝ}
    (hu : u < uEnd) (hEnd : uEnd < 0) (hV : VEnd < V) :
    let Q := Icc u uEnd ×ˢ Icc VEnd V
    let φa := stripPhiA uEnd VEnd φ
    ContDiffOn ℝ 2 φ Q →
    ContDiffOn ℝ 2 φa Q ∧
    ∀ p ∈ Q,
      partialV Q φa p = Real.sqrt (|uEnd|/|p.1|)*partialV Q φ (uEnd,p.2) ∧
      partialU Q (partialV Q φa) p = partialV Q φa p/(2*|p.1|) := by
  intro Q φa hφ
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hV)
  have hU : ContDiffOn ℝ 2 (fun s => φ (s,VEnd)) (Icc u uEnd) :=
    hφ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs => ⟨hs,⟨le_rfl,hV.le⟩⟩)
  have hOut (t : ℝ) (ht : t ∈ Icc VEnd V) : (uEnd,t) ∈ Q := ⟨⟨hu.le,le_rfl⟩,ht⟩
  have hVc : ContDiffOn ℝ 2 (fun t => φ (uEnd,t)) (Icc VEnd V) :=
    hφ.comp (contDiffOn_const.prodMk contDiffOn_id) hOut
  have hroot : ContDiffOn ℝ 2 (fun s : ℝ => Real.sqrt (|uEnd|/|s|)) (Icc u uEnd) := by
    have hn : ∀ s ∈ Icc u uEnd, s < 0 := fun s hs => hs.2.trans_lt hEnd
    have hd : ContDiffOn ℝ 2 (fun s => |uEnd|/(-s)) (Icc u uEnd) :=
      contDiffOn_const.div contDiff_neg.contDiffOn (fun s hs => neg_ne_zero.mpr (hn s hs).ne)
    exact (hd.sqrt (fun s hs => (div_pos (abs_pos.mpr hEnd.ne) (neg_pos.mpr (hn s hs))).ne')).congr
      (fun s hs => by rw [abs_of_neg (hn s hs)])
  have hfst : MapsTo Prod.fst Q (Icc u uEnd) := fun _ hp => hp.1
  have hsnd : MapsTo Prod.snd Q (Icc VEnd V) := fun _ hp => hp.2
  have ha : ContDiffOn ℝ 2 φa Q :=
    (hU.comp contDiff_fst.contDiffOn hfst).add
      ((hroot.comp contDiff_fst.contDiffOn hfst).mul
        ((hVc.comp contDiff_snd.contDiffOn hsnd).sub contDiffOn_const))
  have hpart (p : ℝ × ℝ) (hp : p ∈ Q) :
      partialV Q φa p = Real.sqrt (|uEnd|/|p.1|)*partialV Q φ (uEnd,p.2) := by
    have htrace := GammaCe.trace_hasDerivWithinAt
      (fun t ht => show (p.1,t) ∈ Q from ⟨hp.1,ht⟩)
      ((ha p hp).differentiableWithinAt (by norm_num))
    have hdata := GammaCe.trace_hasDerivWithinAt hOut
      ((hφ (uEnd,p.2) (hOut _ hp.2)).differentiableWithinAt (by norm_num))
    have hh := ((hdata.sub_const (φ (uEnd,VEnd))).const_mul
      (Real.sqrt (|uEnd|/|p.1|))).const_add (φ (p.1,VEnd))
    exact (uniqueDiffOn_Icc hV p.2 hp.2).eq_deriv _ htrace hh
  refine ⟨ha,fun p hp => ⟨hpart p hp,?_⟩⟩
  have hreg := contDiffOn_partialV (n := 1) ha hQ
  have hline : HasDerivWithinAt (fun s : ℝ => (s,p.2)) (1,0) (Icc u uEnd) p.1 :=
    (hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const p.1 _ p.2)
  have happ := ((hreg p hp).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt p.1 hline (fun s hs => show (s,p.2) ∈ Q from ⟨hs,hp.2⟩)
  change HasDerivWithinAt (fun s => partialV Q φa (s,p.2))
    (partialU Q (partialV Q φa) p) (Icc u uEnd) p.1 at happ
  have hsq := (approximateSolutionStrip_sqrtFactor (abs_pos.mpr hEnd.ne)
    (hp.1.2.trans_lt hEnd)).mono
      (show Icc u uEnd ⊆ Iio (0 : ℝ) from fun _ hs => hs.2.trans_lt hEnd)
  have hh := (hsq.mul_const (partialV Q φ (uEnd,p.2))).congr
    (fun s hs => hpart (s,p.2) ⟨hs,hp.2⟩) (hpart p hp)
  rw [(uniqueDiffOn_Icc hu p.1 hp.1).eq_deriv _ happ hh,hpart p hp]
  ring

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.4): on a nondegenerate
characteristic rectangle, the actual PDE gives the scalar error
transport with the four explicit forcing terms. Both characteristic
values of the scalar error vanish by the literal approximation. -/
theorem strip2B_scalarPastEquation {u uEnd VEnd V Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : u < uEnd) (hEnd : uEnd < 0) (hV : VEnd < V) :
    let Q := Icc u uEnd ×ˢ Icc VEnd V
    let φa := stripPhiA uEnd VEnd φ
    let ψ := stripPsi uEnd VEnd φ
    IsDoubleNullSolution 2 Λ Q Ω r φ → (∀ p ∈ Q, 0 < r p) →
    ContDiffOn ℝ 2 ψ Q ∧
    (∀ t ∈ Icc VEnd V, ψ (uEnd,t) = 0) ∧ (∀ s ∈ Icc u uEnd, ψ (s,VEnd) = 0) ∧
    ∀ p ∈ Q, partialU Q (partialV Q ψ) p =
      partialV Q ψ p/(2*|p.1|) + stripScalarSource Q r φ φa p := by
  intro Q φa ψ hsol hr
  have hφ := hsol.2.2.2.2.1
  obtain ⟨ha,happrox⟩ := strip2B_approximateScalarPast hu hEnd hV hφ
  have hψ : ContDiffOn ℝ 2 ψ Q := hφ.sub ha
  have hQ := hsol.2.1
  have hEnd0 := (abs_pos.mpr hEnd.ne).ne'
  refine ⟨hψ,fun t _ => by simp [ψ,stripPsi,stripPhiA,hEnd0],
    fun s _ => by simp [ψ,stripPsi,stripPhiA],?_⟩
  have hsubV : EqOn (partialV Q (φ-φa)) (partialV Q φ - partialV Q φa) Q :=
    fun p hp => partialV_sub (hQ p hp)
      ((hφ p hp).differentiableWithinAt (by norm_num)) ((ha p hp).differentiableWithinAt (by norm_num))
  have hφV : ContDiffOn ℝ 1 (partialV Q φ) Q := contDiffOn_partialV hφ hQ
  have haV : ContDiffOn ℝ 1 (partialV Q φa) Q := contDiffOn_partialV ha hQ
  intro p hp
  have hsubUV : partialU Q (partialV Q ψ) p =
      partialU Q (partialV Q φ) p - partialU Q (partialV Q φa) p := by
    change partialU Q (partialV Q (φ-φa)) p =
      partialU Q (partialV Q φ) p - partialU Q (partialV Q φa) p
    rw [partialU_congr hsubV hp]
    exact partialU_sub (hQ p hp)
      ((hφV p hp).differentiableWithinAt (by norm_num))
      ((haV p hp).differentiableWithinAt (by norm_num))
  have hsubU : partialU Q (φ-φa) p = partialU Q φ p - partialU Q φa p :=
    partialU_sub (hQ p hp) ((hφ p hp).differentiableWithinAt (by norm_num))
      ((ha p hp).differentiableWithinAt (by norm_num))
  have hwave := (hsol.2.2.2.2.2.2 p hp).1
  have hr0 := (hr p hp).ne'
  have hu0 := (abs_pos.mpr (hp.1.2.trans_lt hEnd).ne).ne'
  change partialU Q (partialV Q ψ) p =
    partialV Q (φ-φa) p/(2*|p.1|) + stripScalarSource Q r φ φa p
  have hawave : partialU Q (partialV Q φa) p = partialV Q φa p/(2*|p.1|) := (happrox p hp).2
  rw [hsubUV,hawave]
  unfold stripScalarSource
  rw [hsubU,hsubV hp]
  change 2*r p*partialU Q (partialV Q φ) p =
    -(partialU Q r p*partialV Q φ p)-partialV Q r p*partialU Q φ p at hwave
  simp only [Pi.sub_apply]
  field_simp [hr0,hu0]
  linear_combination |p.1| * hwave

end CriticalCollapse.RrChainC
