module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract

@[expose] public section

namespace CriticalCollapse.Cond

open Set EpsChainB Elem RrChainA RrChainC NCData Rrx294

set_option autoImplicit false

/-- A continuous map on a compact ambient set commutes with closing
any subset of that set. -/
theorem rr64b2Seam_imageClosure {E S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    (hE : IsCompact E) (hS : S ⊆ E) (hF : ContinuousOn F E) :
    F '' closure S = closure (F '' S) := by
  have hSE := closure_minimal hS hE.isClosed
  have hFc := hF.mono hSE
  have hCompact := (hE.of_isClosed_subset isClosed_closure hSE).image_of_continuousOn hFc
  exact hFc.image_closure.antisymm
    (closure_minimal (image_mono subset_closure) hCompact.isClosed)

/-- A convex strip cut by an open half-space and the closure of that
cut both have unique derivatives and dense interiors. The empty side
is included. -/
theorem rr64b2Seam_convexSide {E O : Set (ℝ × ℝ)}
    (hE : Convex ℝ E) (hDense : E ⊆ closure (interior E))
    (ho : IsOpen O) (hO : Convex ℝ O) :
    let S := E ∩ O
    UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) ∧
      UniqueDiffOn ℝ (closure S) ∧ closure S ⊆ closure (interior (closure S)) := by
  intro S
  have hS : S ⊆ closure (interior S) := by
    change E ∩ O ⊆ closure (interior (E ∩ O))
    rw [interior_inter,ho.interior_eq]
    exact (inter_subset_inter_left _ hDense).trans ho.closure_inter
  have hCl : closure S ⊆ closure (interior (closure S)) :=
    closure_minimal (hS.trans (closure_mono (interior_mono subset_closure))) isClosed_closure
  by_cases hNonempty : S.Nonempty
  · have hInt : (interior S).Nonempty := closure_nonempty_iff.mp (hNonempty.mono hS)
    exact ⟨uniqueDiffOn_convex (hE.inter hO) hInt,hS,
      uniqueDiffOn_convex (hE.inter hO).closure (hInt.mono (interior_mono subset_closure)),hCl⟩
  · have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hNonempty
    rw [hEmpty,closure_empty]
    simp [UniqueDiffOn]

/-- The fixed first strip is compact in the physical chart and convex
with nonempty interior in the real power chart. -/
theorem rr64b2Seam_powerGeometry {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1) :
    let B := firstStrip c Λ uIn eps
    let b := 1-(cEps c eps)^2
    let P := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
    let T := P '' B
    IsCompact B ∧ Convex ℝ T ∧ T ⊆ closure (interior T) := by
  intro B b P T
  let t := uEps eps
  let X := epsilonSeam c Λ eps
  let C := vCurveEps c Λ eps
  have ht := uEps_neg he
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hC : Continuous C := by
    change Continuous (vCurveEps c Λ eps)
    rw [show vCurveEps c Λ eps = fun u =>
      -(curveCoeffEps c Λ eps*|u|^((cEps c eps)^2+2)) from funext (rrP_curveFormula hd)]
    exact (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by positivity))).neg
  have hBClosed : IsClosed B := by
    have hBEq : B = ((Prod.fst ⁻¹' Icc uIn t) ∩
        ({p : ℝ × ℝ | C p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ 0})) ∩ Prod.snd ⁻¹' Iic X := by
      ext p
      exact and_congr_left' and_assoc.symm
    rw [hBEq]
    exact ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hC.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))).inter (isClosed_Iic.preimage continuous_snd)
  have hRect : B ⊆ Icc uIn t ×ˢ Icc (C uIn) X := by
    intro p hp
    have hMono := (rr64bW_curveStrictMono hΛ hd).monotoneOn
    exact ⟨⟨hp.1.1,hp.1.2.1⟩,
      (hMono (hIn.trans ht).le (hp.1.2.1.trans ht.le) hp.1.1).trans hp.1.2.2.1,hp.2⟩
  refine ⟨(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hBClosed hRect,?_⟩
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha₀ ha₁
  have hβ := (Riid288.curveC_exponents ha₀ ha₁).2.1
  have hβ₁ : 2-alphaC (cEps c eps) ≤ 1 := by
    change 2-(cEps c eps)^2*((cEps c eps)^2+1) ≤ 1
    nlinarith only [ha₀,sq_nonneg ((cEps c eps)^2-(3/4:ℝ))]
  have hEq : T = {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ t ∧
    -((curveCoeffEps c Λ eps)^b*|p.1|^(2-alphaC (cEps c eps))) ≤ p.2 ∧
    p.2 ≤ -((curveCoeffEps c Λ eps)^b*|t|^(2-alphaC (cEps c eps)))} :=
    firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
  rw [hEq]
  have hData := realFirstStrip_calculus hIn ht hK hβ hβ₁
  exact ⟨hData.1,hData.2.2.2⟩

private theorem interiorInOutgoingChart {S : Set (ℝ × ℝ)} {J : Set ℝ} {g : ℝ → ℝ}
    (hRange : MapsTo Prod.snd S J) (hg : ContinuousOn g J) (hm : StrictMonoOn g J) :
    let F := fun p : ℝ × ℝ => (p.1,g p.2)
    MapsTo F (interior S) (interior (F '' S)) := by
  intro F p hp
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let l := p.2-δ/2
  let b := p.2+δ/2
  have hlb : l < b := by dsimp only [l,b]; linarith
  have hSub : Icc l b ⊆ J := by
    intro y hy
    have hy₁ : p.2-δ/2 ≤ y := hy.1
    have hy₂ : y ≤ p.2+δ/2 := hy.2
    have hyS : (p.1,y) ∈ S := interior_subset (hBall (by
      simp only [Metric.mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff]
      refine ⟨hδ,abs_lt.mpr ⟨?_,?_⟩⟩
      · exact (show -δ < -δ/2 by linarith).trans_le (by linarith only [hy₁])
      · exact (show y-p.2 ≤ δ/2 by linarith only [hy₂]).trans_lt (by linarith)))
    exact hRange hyS
  have hgl : g l < g p.2 := hm (hSub ⟨le_rfl,hlb.le⟩) (hRange (interior_subset hp))
    (by dsimp only [l]; linarith)
  have hgb : g p.2 < g b := hm (hRange (interior_subset hp)) (hSub ⟨hlb.le,le_rfl⟩)
    (by dsimp only [b]; linarith)
  let O := Metric.ball p.1 δ ×ˢ Ioo (g l) (g b)
  have hO : IsOpen O := Metric.isOpen_ball.prod isOpen_Ioo
  have hpO : F p ∈ O := ⟨Metric.mem_ball_self hδ,hgl,hgb⟩
  apply interior_maximal _ hO hpO
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  have hImage := (hg.mono hSub).image_Ioo_of_strictMonoOn hlb.le (hm.mono hSub)
  obtain ⟨y,hy,rfl⟩ : z ∈ g '' Ioo l b := hImage ▸ hz
  refine ⟨(x,y),interior_subset (hBall ?_),rfl⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨hx,?_⟩
  change dist y p.2 < δ
  rw [Real.dist_eq,abs_lt]
  have hy₁ : p.2-δ/2 < y := hy.1
  have hy₂ : y < p.2+δ/2 := hy.2
  exact ⟨by linarith only [hy₁,hδ],by linarith only [hy₂,hδ]⟩

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §3.4). Interior
accumulation on the physical side persists throughout its corrected
image, including the matching curve and the outgoing edge. -/
theorem rr64b2Seam_denseInteriorInChart {S : Set (ℝ × ℝ)} {J : Set ℝ} {g : ℝ → ℝ}
    (hS : S ⊆ closure (interior S))
    (hRange : MapsTo Prod.snd S J) (hg : ContinuousOn g J) (hm : StrictMonoOn g J) :
    let F := fun p : ℝ × ℝ => (p.1,g p.2)
    F '' S ⊆ closure (interior (F '' S)) := by
  intro F q hq
  obtain ⟨p,hp,rfl⟩ := hq
  have hF : ContinuousOn F S := continuousOn_fst.prodMk (hg.comp continuousOn_snd hRange)
  exact ((hF p hp).mono interior_subset).mem_closure (hS hp)
    (interiorInOutgoingChart hRange hg hm)

end CriticalCollapse.Cond
