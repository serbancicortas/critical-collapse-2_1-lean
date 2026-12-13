module

public import CriticalCollapse.Proofs.BnChainC.NearCentreTransfer
public import CriticalCollapse.Proofs.BnChainC.CornerIdentification
public import CriticalCollapse.Proofs.Cext206.MixedGeometry

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 CentreExt GGGou2 Gcc258

/-- Graph node BNC09-THM, actual identified-solution assembly
: the full chosen R-prime-LOC conclusion and
full corner identification transfer its jets to the actual backward
solution. The logarithmic left-strip bounds are derived from 01S.
The missing second scalar jet is integrated from the left strip.
The source quadrant constant is explicitly enlarged to (delta+2)C,
which retains its original top-jet estimates. No unknown solution
bound is added. The remaining geometric input is the admissibility
of the chosen corner domain in the actual backward polygon. -/
theorem bnc09Thm_of_identified_corner
    {Λ c η C q uIn εa εb ε ε₂ εStar X δL : ℝ} {P : ℝ → Prop} {a : ℝ → ℝ}
    {rX ωX φX rS ωS φS rB ωB φB : ℝ × ℝ → ℝ}
    {rCone ωCone φCone : ℝ → ℝ}
    (hBnc09RpLoc : 0 < η ∧
      IsDoubleNullSolution 3 Λ (bnc04Domain (c-η) c (c+η))
        (fun p => Real.exp (ωX p)) rX φX ∧
      ContDiffOn ℝ 3 ωX (bnc04Domain (c-η) c (c+η)) ∧
      (∀ wp ww wr : List Bool, wp.length=3 → ww.length=3 → wr.length=4 →
        ∀ p ∈ bnc09Quadrant c η,
          |wordPartial (bnc04Domain (c-η) c (c+η)) wp φX p| +
          |wordPartial (bnc04Domain (c-η) c (c+η)) ww ωX p| +
          |wordPartial (bnc04Domain (c-η) c (c+η)) wr rX p| ≤ C) ∧
      EqOn rX rS (centreTriangle (c-η) c) ∧
      EqOn ωX ωS (centreTriangle (c-η) c) ∧
      EqOn φX φS (centreTriangle (c-η) c) ∧
      (∀ v ∈ Icc c (c+η), rX (c,v)=rCone v ∧
        ωX (c,v)=ωCone v ∧ φX (c,v)=φCone v) ∧
      ∀ r' ω' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (centreTriangle (c-η) c)
          (fun p => Real.exp (ω' p)) r' φ' →
        (∀ p ∈ centreTriangle (c-η) c, p.1 < p.2 → 0 < r' p) →
        (∀ t ∈ Icc (c-η) c, r' (t,t)=0 ∧
          partialV (centreTriangle (c-η) c) r' (t,t)=1/2 ∧
          ω' (t,t)=0 ∧ φ' (t,t)=a t) →
        bnc09QuadrantClass Λ c η r' ω' φ' →
        (∀ v ∈ Icc c (c+η), r' (c,v)=rCone v ∧
          ω' (c,v)=ωCone v ∧ φ' (c,v)=φCone v) →
        ∀ p ∈ bnc04Domain (c-η) c (c+η),
          r' p=rX p ∧ ω' p=ωX p ∧ φ' p=φX p)
    (hq : 0 ≤ q) (hΛ : Λ < 0) (huIn : |uIn| < 1)
    (hc : c=Elem.uEps ε) (hε : ε ∈ Icc εa εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (hδL : 0 < δL) (hwidth : δL ≤ bncLeftWidth q Λ uIn εa εb)
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain uIn c X)
      (fun p => Real.exp (ωB p)) rB φB)
    (hpos : ∀ p ∈ centreTriangle uIn c, p.1 < p.2 → 0 < rB p)
    (hcen : ∀ t ∈ Icc uIn c, rB (t,t)=0 ∧
      partialV (bnc04Domain uIn c X) rB (t,t)=1/2 ∧
      Real.exp (ωB (t,t))=1 ∧ φB (t,t)=bncCentreDatum q ε t)
    (hKsub : bnc04Domain (c-η) c (c+η) ⊆ bnc04Domain uIn c X)
    (hBnc09RpId : EqOn rB rX (bnc04Domain (c-η) c (c+η)) ∧
      EqOn ωB ωX (bnc04Domain (c-η) c (c+η)) ∧
      EqOn φB φX (bnc04Domain (c-η) c (c+η))) :
    let δ := min δL η
    let K := max (bncKL3 (bncFamilyRadius q Λ εa) (bncA2 q εa) (bncA3 q εa))
      (4*(1+bncA2 q εa))
    let CQ := (δ+2)*C
    let D := bnc04Domain uIn c X
    0 < δ ∧ C ≤ CQ ∧ ∀ p ∈ nearCentre uIn c X δ,
      (|partialU D (partialU D φB) p|+
        |partialU D (partialU D (partialV D φB)) p|+
        |partialU D (partialU D (partialU D φB)) p| ≤ 8*K+CQ) ∧
      (∀ w : List Bool, w.length=3 →
        |wordPartial D w φB p|+|wordPartial D w ωB p| ≤ 8*K+CQ) ∧
      (∀ w : List Bool, w.length=4 → |wordPartial D w rB p| ≤ 8*K+CQ) := by
  intro δ K CQ D
  obtain ⟨hη,hsX,cωX,topX,_,_,_,_,_⟩ := hBnc09RpLoc
  have hδ : 0 < δ := lt_min hδL hη
  have hδLle : δ ≤ δL := min_le_left _ _
  have hδη : δ ≤ η := min_le_right _ _
  have hQK : bnc09Quadrant c η ⊆ bnc04Domain (c-η) c (c+η) := by
    intro p hp
    exact ⟨hp.1.1,hp.1.2,hp.1.2.trans hp.2.1,hp.2.2⟩
  have hQD : bnc09Quadrant c η ⊆ D := hQK.trans hKsub
  have hQδ : bnc09Quadrant c δ ⊆ bnc09Quadrant c η := by
    intro p hp
    exact ⟨⟨by linarith [min_le_right δL η,hp.1.1],hp.1.2⟩,
      ⟨hp.2.1,by linarith [min_le_right δL η,hp.2.2]⟩⟩
  have hCX : c ≤ X := by
    have hp : (c,c) ∈ bnc04Domain (c-η) c (c+η) :=
      ⟨by linarith,le_rfl,le_rfl,by linarith⟩
    exact (hKsub hp).2.2.2
  have left := bnc0901B_logarithmic_left_strip hq hΛ hε hJ huIn hδL hwidth
    (hc ▸ hCX) (hc ▸ hs) (hc ▸ hpos) (hc ▸ hcen)
  rw [← hc] at left
  have cωB : ContDiffOn ℝ 3 ωB D := by
    have hlog := hs.2.2.1.log
      (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
    have he : (fun p => Real.log (Real.exp (ωB p)))=ωB := by
      funext p
      exact Real.log_exp _
    rw [he] at hlog
    exact hlog
  have ef := bnc09Thm_corner_words hη hQD hs.2.1 hsX.2.1
    hs.2.2.2.2.1 hsX.2.2.2.2.1 hBnc09RpId.2.2
  have ew := bnc09Thm_corner_words hη hQD hs.2.1 hsX.2.1 cωB cωX hBnc09RpId.2.1
  have er := bnc09Thm_corner_words hη hQD hs.2.1 hsX.2.1
    hs.2.2.2.1 hsX.2.2.2.1 hBnc09RpId.1
  have hC : 0 ≤ C := by
    have hp : (c,c) ∈ bnc09Quadrant c η :=
      ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
    have he := topX [true,true,true] [true,true,true] [true,true,true,true]
      (by simp) (by simp) (by simp) (c,c) hp
    linarith [abs_nonneg (wordPartial (bnc04Domain (c-η) c (c+η)) [true,true,true] φX (c,c)),
      abs_nonneg (wordPartial (bnc04Domain (c-η) c (c+η)) [true,true,true] ωX (c,c)),
      abs_nonneg (wordPartial (bnc04Domain (c-η) c (c+η)) [true,true,true,true] rX (c,c))]
  have hCQ : C ≤ CQ := by dsimp only [CQ]; nlinarith
  have hA2 : 0 ≤ bncA2 q εa := by
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    have hea : 0 < εa := (hJ ⟨le_rfl,hε.1.trans hε.2⟩).1
    unfold bncA2
    positivity
  have hK : 0 ≤ K := (show 0 ≤ 4*(1+bncA2 q εa) by positivity).trans (le_max_right _ _)
  have htop (p : ℝ × ℝ) (hp : p ∈ bnc09Quadrant c η) (w : List Bool) (hw : w.length=3) :
      |wordPartial D w φB p|+|wordPartial D w ωB p| ≤ C := by
    rw [ef w hw.le hp,ew w hw.le hp]
    have he := topX w w [true,true,true,true] hw hw (by simp) p hp
    linarith [abs_nonneg (wordPartial (bnc04Domain (c-η) c (c+η)) [true,true,true,true] rX p)]
  have hrad (p : ℝ × ℝ) (hp : p ∈ bnc09Quadrant c η) (w : List Bool) (hw : w.length=4) :
      |wordPartial D w rB p| ≤ C := by
    rw [er w hw.le hp]
    have he := topX [true,true,true] [true,true,true] w (by simp) (by simp) hw p hp
    linarith [abs_nonneg (wordPartial (bnc04Domain (c-η) c (c+η)) [true,true,true] φX p),
      abs_nonneg (wordPartial (bnc04Domain (c-η) c (c+η)) [true,true,true] ωX p)]
  have initial (u : ℝ) (hu : u ∈ Icc (c-δ) c) : |partialU D (partialU D φB) (u,c)| ≤ 8*K := by
    have hpQ : (u,c) ∈ bnc09Quadrant c δ := ⟨hu,le_rfl,by linarith⟩
    have hpD := hQD (hQδ hpQ)
    have hpL : (u,c) ∈ leftStrip uIn c δL := by
      refine ⟨⟨hpD.1,hu.2,le_rfl⟩,?_⟩
      change c-u ≤ δL
      linarith [hu.1]
    have he := (left (u,c) hpL).1
    linarith [abs_nonneg (partialU D (partialU D (partialV D φB)) (u,c)),
      abs_nonneg (partialU D (partialU D (partialU D φB)) (u,c))]
  have residual := bnc09Thm_corner_residual hδ hC hs
    (Cext206.bn17_mem_closure_interior
      (show uIn<c by
        have hp : (c-η,c) ∈ bnc04Domain (c-η) c (c+η) := ⟨le_rfl,by linarith,by linarith,by linarith⟩
        have he := (hKsub hp).1
        linarith)
      (show c<X by
        have hp : (c,c+η) ∈ bnc04Domain (c-η) c (c+η) := ⟨by linarith,le_rfl,by linarith,le_rfl⟩
        have he := (hKsub hp).2.2.2
        linarith))
    (hQδ.trans hQD) initial (fun p hp => by
      have h1 := htop p (hQδ hp) [true,true,false] (by simp)
      have h2 := htop p (hQδ hp) [true,true,true] (by simp)
      have hnon1 := abs_nonneg (wordPartial D [true,true,false] ωB p)
      have hnon2 := abs_nonneg (wordPartial D [true,true,true] ωB p)
      constructor
      · change |wordPartial D [true,true,false] φB p| ≤ C
        linarith
      · change |wordPartial D [true,true,true] φB p| ≤ C
        linarith)
  refine ⟨hδ,hCQ,?_⟩
  intro p hp
  have hgap : p.2-p.1 ≤ δ := hp.2
  rcases le_total p.2 c with hv | hv
  · have hpL : p ∈ leftStrip uIn c δL :=
      ⟨⟨hp.1.1,hp.1.2.2.1,hv⟩,hgap.trans hδLle⟩
    obtain ⟨hr,hf,hradius⟩ := left p hpL
    simp only [Real.log_exp] at hf
    have hcq : 0 ≤ CQ := hC.trans hCQ
    exact ⟨hr.trans (le_add_of_nonneg_right hcq),
      fun w hw => (hf w hw).trans (le_add_of_nonneg_right hcq),
      fun w hw => (hradius w hw).trans (le_add_of_nonneg_right hcq)⟩
  · have hpQ : p ∈ bnc09Quadrant c δ :=
      ⟨⟨by linarith,hp.1.2.1⟩,⟨hv,by linarith [hp.1.2.1]⟩⟩
    exact ⟨residual p hpQ,
      fun w hw => (htop p (hQδ hpQ) w hw).trans (by linarith),
      fun w hw => (hrad p (hQδ hpQ) w hw).trans (by linarith)⟩

end CriticalCollapse.BnChainC
