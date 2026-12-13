module

public import CriticalCollapse.Proofs.LocPos.Positivity
public import CriticalCollapse.Proofs.RrChainA.FirstRadiusMajorants
public import CriticalCollapse.Proofs.RrChainB.SourceOutgoing
public import CriticalCollapse.Proofs.Rij276.SqrtCalculus
public import Mathlib.Topology.Order.Lattice

@[expose] public section

namespace CriticalCollapse.Cond

open Set CentreExt DoubleNull LocPos Rij276 RrChainA RrChainB

set_option autoImplicit false

private theorem horizontalAntitone {G : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u b v : ℝ}
    (hub : u ≤ b) (hseg : ∀ t ∈ Icc u b, (t,v) ∈ G)
    (hf : ContinuousOn f G) (hd : ∀ t ∈ Ioo u b, DifferentiableWithinAt ℝ f G (t,v))
    (hSign : ∀ t ∈ Ioo u b, partialU G f (t,v) ≤ 0) : f (b,v) ≤ f (u,v) := by
  have h := image_sub_le_of_hasDerivAt hub
    (show ContinuousOn (fun t => f (t,v)) (Icc u b) from hf.comp (by fun_prop) hseg)
    (fun t ht => (hasDerivWithinAt_sliceU (hd t ht) hseg).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (C := 0) hSign
  linarith only [h]

private theorem verticalMonotone {G : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (u,t) ∈ G)
    (hf : ContinuousOn f G) (hd : ∀ t ∈ Ioo a b, DifferentiableWithinAt ℝ f G (u,t))
    (hSign : ∀ t ∈ Ioo a b, 0 ≤ partialV G f (u,t)) : f (u,a) ≤ f (u,b) := by
  have h := image_sub_le_of_hasDerivAt hab
    (show ContinuousOn (fun t => -f (u,t)) (Icc a b) from hf.neg.comp (by fun_prop) hseg)
    (fun t ht => ((hasDerivWithinAt_sliceV (hd t ht) hseg).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).neg)
    (C := 0) (fun t ht => neg_nonpos.mpr (hSign t ht))
  linarith only [h]

/-- The two scalar null slopes keep the centre sign on the past triangle.
The weighted transport equations exclude a first zero as the radial
coordinate increases from the centre. -/
theorem rrF1RI_scalarSlopeProductNonneg {a b Λ c : ℝ}
    (hab : a < b) (hb : b < 0) (hΛ : Λ < 0) (hc : c ≠ 0)
    {Ω r φ : ℝ × ℝ → ℝ} :
    let G := centreTriangle a b
    IsDoubleNullSolution 3 Λ G Ω r φ →
    HasCenterData G (phiCenterLog c) Ω r φ →
    ∀ p ∈ G, 0 ≤ partialU G φ p * partialV G φ p := by
  intro G hs hd
  let U := partialU G
  let V := partialV G
  let F := fun p => c*U φ p
  let H := fun p => c*V φ p
  let S := fun p => Real.sqrt (r p)
  let P := fun p => S p*F p
  let Q := fun p => S p*H p
  have hcl : G ⊆ closure (interior G) := fun _ hp => mem_closure_interior_centreTriangle hab hp
  have hRu (p : ℝ × ℝ) (hp : p ∈ G) : U r p ≤ -1/2 := by
    have h := locexPos_partialUOnStrip (d := p.2-p.1) (a0 := (1:ℝ)/2) hab
      (hs.2.2.2.1.of_le (by norm_num)) hΛ.le
      (fun q hq => (hs.2.2.2.2.2.1 q hq).le) (fun q hq => (hs.2.2.2.2.2.2 q hq).2.1)
      (fun s h => (hd.1 (s,s) ⟨h.1,le_rfl,h.2⟩).2.mpr rfl)
      (fun s h => (hd.2 (s,s) ⟨h.1,le_rfl,h.2⟩ rfl).1.ge)
      (fun q hq _ => (hd.1 q hq).1) hp le_rfl
    linarith only [h]
  have hRv (p : ℝ × ℝ) (hp : p ∈ G) : 1/2 ≤ V r p := by
    have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (t,p.2) ∈ G :=
      ⟨hp.1.trans ht.1,ht.2,hp.2.2⟩
    have h := rrF1D_outgoingTransport hs hΛ.le hp.2.1 hseg
      (fun t ht => (hd.1 _ (hseg t ht)).1)
    rw [(hd.2 _ (hseg p.2 ⟨hp.2.1,le_rfl⟩) rfl).1,Prod.mk.eta] at h
    exact h
  have hφ₂ : ContDiffOn ℝ 2 φ G := hs.2.2.2.2.1.of_le (by norm_num)
  have hφU : ContDiffOn ℝ 1 (U φ) G := contDiffOn_partialU (n := 1) hφ₂ hs.2.1
  have hφV : ContDiffOn ℝ 1 (V φ) G := contDiffOn_partialV (n := 1) hφ₂ hs.2.1
  have hF : ContDiffOn ℝ 1 F G := contDiffOn_const.mul hφU
  have hH : ContDiffOn ℝ 1 H G := contDiffOn_const.mul hφV
  have hS : ContinuousOn S G := hs.2.2.2.1.continuousOn.sqrt
  have hP : ContinuousOn P G := hS.mul hF.continuousOn
  have hQ : ContinuousOn Q G := hS.mul hH.continuousOn
  have hrPos (p : ℝ × ℝ) (hp : p ∈ G) (hp' : p.1 < p.2) : 0 < r p :=
    lt_of_le_of_ne (hd.1 p hp).1 (Ne.symm (fun h => hp'.ne ((hd.1 p hp).2.mp h)))
  have ds (p : ℝ × ℝ) (hp : p ∈ G) : DifferentiableWithinAt ℝ r G p :=
    hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have hsDiff (p : ℝ × ℝ) (hp : p ∈ G) (hp' : p.1 < p.2) :
      DifferentiableWithinAt ℝ S G p := (ds p hp).sqrt (hrPos p hp hp').ne'
  have hWave (p : ℝ × ℝ) (hp : p ∈ G) (hp' : p.1 < p.2) :
      V P p = -(U r p)*H p/(2*S p) ∧ U Q p = -(V r p)*F p/(2*S p) := by
    have hr := hrPos p hp hp'
    have hss : S p ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hsSq : (S p)^2 = r p := Real.sq_sqrt hr.le
    have heq := (hs.2.2.2.2.2.2 p hp).1
    have hUV := partialU_partialV_comm (hs.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hp (hcl hp)
    have hGradU := hφU.differentiableOn one_ne_zero p hp
    have hGradV := hφV.differentiableOn one_ne_zero p hp
    have eV : V S p = V r p/(2*S p) := partialV_sqrt (hs.2.1 p hp) (ds p hp) hr.ne'
    have eU : U S p = U r p/(2*S p) := partialU_sqrt (hs.2.1 p hp) (ds p hp) hr.ne'
    have eF : V F p = c*V (U φ) p := GT03.partialV_const_mul c (hs.2.1 p hp) hGradU
    have eH : U H p = c*U (V φ) p := GT03.partialU_const_mul c (hs.2.1 p hp) hGradV
    have hE₁ : V P p = V S p*F p+S p*V F p :=
      partialV_mul (hs.2.1 p hp) (hsDiff p hp hp') (hF.differentiableOn one_ne_zero p hp)
    have hE₂ : U Q p = U S p*H p+S p*U H p :=
      partialU_mul (hs.2.1 p hp) (hsDiff p hp hp') (hH.differentiableOn one_ne_zero p hp)
    change 2*r p*U (V φ) p = -(U r p*V φ p)-V r p*U φ p at heq
    change U (V φ) p = V (U φ) p at hUV
    constructor
    · rw [hE₁,eV,eF,← hUV]
      dsimp only [F,H]
      field_simp [hss]
      linear_combination heq + 2*U (V φ) p*hsSq
    · rw [hE₂,eU,eH]
      dsimp only [F,H]
      field_simp [hss]
      linear_combination heq + 2*U (V φ) p*hsSq
  have hCentre (t : ℝ) (ht : (t,t) ∈ G) : 0 < F (t,t) ∧ 0 < H (t,t) := by
    have ht₀ : t < 0 := ht.2.2.trans_lt hb
    have hc' := sq_pos_of_ne_zero hc
    dsimp only [F,H,U,V]
    rw [(hd.2 (t,t) ht rfl).2.2.1,(hd.2 (t,t) ht rfl).2.2.2.1,
      GarfProv.phiCenterLog_deriv c ht₀]
    have he : c*(-c/t/2) = c^2/((-t)*2) := by field_simp
    rw [he]
    have hDen := mul_pos (neg_pos.mpr ht₀) (by norm_num : (0:ℝ) < 2)
    exact ⟨div_pos hc' hDen,div_pos hc' hDen⟩
  have hPositive : ∀ p ∈ G, 0 < F p ∧ 0 < H p := by
    let Bad := {p ∈ G | min (F p) (H p) ≤ 0}
    have hG := isCompact_centreTriangle a b
    have hClosed : IsClosed Bad := (hF.continuousOn.inf' hH.continuousOn).preimage_isClosed_of_isClosed
      hG.isClosed isClosed_Iic
    have hBad : IsCompact Bad := hG.of_isClosed_subset hClosed (fun _ h => h.1)
    by_contra! hn
    obtain ⟨p,hp,hpBad⟩ := hn
    have hne : Bad.Nonempty := ⟨p,hp,by
      by_cases hf : 0 < F p
      · exact (min_le_right _ _).trans (hpBad hf)
      · exact (min_le_left _ _).trans (le_of_not_gt hf)⟩
    obtain ⟨q,hq,hqMin⟩ := hBad.exists_isMinOn hne
      (show ContinuousOn (fun p : ℝ × ℝ => p.2-p.1) Bad from
        (continuous_snd.sub continuous_fst).continuousOn)
    have hqG : q ∈ G := hq.1
    have hqOff : q.1 < q.2 := by
      rcases hqG.2.1.eq_or_lt with hh | hh
      · have hq' : (q.1,q.1) = q := Prod.ext rfl hh
        have hh' := hCentre q.1 (hq'.symm ▸ hqG)
        have hmin := lt_min hh'.1 hh'.2
        exact (not_le_of_gt (hq' ▸ hmin) hq.2).elim
      · exact hh
    have hYoung (w : ℝ × ℝ) (hw : w ∈ G) (hw' : w.2-w.1 < q.2-q.1) : 0 < F w ∧ 0 < H w := by
      have hmin : 0 < min (F w) (H w) := by
        by_contra! hh
        exact (not_le_of_gt hw') (hqMin (show w ∈ Bad from ⟨hw,hh⟩))
      exact ⟨hmin.trans_le (min_le_left _ _),hmin.trans_le (min_le_right _ _)⟩
    let m := (q.1+q.2)/2
    have hm₁ : q.1 < m := by dsimp [m]; linarith
    have hm₂ : m < q.2 := by dsimp [m]; linarith
    have hSegV (t : ℝ) (ht : t ∈ Icc m q.2) : (q.1,t) ∈ G :=
      ⟨hqG.1,hm₁.le.trans ht.1,ht.2.trans hqG.2.2⟩
    have hSegU (t : ℝ) (ht : t ∈ Icc q.1 m) : (t,q.2) ∈ G :=
      ⟨hqG.1.trans ht.1,ht.2.trans hm₂.le,hqG.2.2⟩
    have hPV := verticalMonotone hm₂.le hSegV hP
      (fun t ht => (hsDiff _ (hSegV t ⟨ht.1.le,ht.2.le⟩) (hm₁.trans ht.1)).mul
        (hF.differentiableOn one_ne_zero _ (hSegV t ⟨ht.1.le,ht.2.le⟩)))
      (fun t ht => by
        have hpt := hSegV t ⟨ht.1.le,ht.2.le⟩
        have hh := hYoung (q.1,t) hpt (by dsimp; linarith only [ht.2])
        change 0 ≤ V P (q.1,t)
        rw [(hWave _ hpt (hm₁.trans ht.1)).1]
        exact div_nonneg (mul_nonneg (neg_nonneg.mpr ((hRu _ hpt).trans (by norm_num))) hh.2.le)
          (by dsimp only [S]; positivity))
    have hQU := horizontalAntitone hm₁.le hSegU hQ
      (fun t ht => (hsDiff _ (hSegU t ⟨ht.1.le,ht.2.le⟩) (ht.2.trans hm₂)).mul
        (hH.differentiableOn one_ne_zero _ (hSegU t ⟨ht.1.le,ht.2.le⟩)))
      (fun t ht => by
        have hpt := hSegU t ⟨ht.1.le,ht.2.le⟩
        have hh := hYoung (t,q.2) hpt (by dsimp; linarith only [ht.1])
        change U Q (t,q.2) ≤ 0
        rw [(hWave _ hpt (ht.2.trans hm₂)).2]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ((by norm_num : (0:ℝ) ≤ 1/2).trans (hRv _ hpt))) hh.1.le)
          (by dsimp only [S]; positivity))
    have p₁ : 0 < P (q.1,m) := mul_pos (Real.sqrt_pos.mpr (hrPos _ (hSegV m ⟨le_rfl,hm₂.le⟩) hm₁))
      (hYoung _ (hSegV m ⟨le_rfl,hm₂.le⟩) (by dsimp; linarith only [hm₂])).1
    have p₂ : 0 < Q (m,q.2) := mul_pos (Real.sqrt_pos.mpr (hrPos _ (hSegU m ⟨hm₁.le,le_rfl⟩) hm₂))
      (hYoung _ (hSegU m ⟨hm₁.le,le_rfl⟩) (by dsimp; linarith only [hm₁])).2
    rw [Prod.mk.eta] at hPV hQU
    have hS₀ : 0 ≤ S q := Real.sqrt_nonneg _
    have hF₀ : 0 < F q := pos_of_mul_pos_right (p₁.trans_le hPV) hS₀
    have hH₀ : 0 < H q := pos_of_mul_pos_right (p₂.trans_le hQU) hS₀
    exact (not_le_of_gt (lt_min hF₀ hH₀)) hq.2
  intro p hp
  have h := mul_pos (hPositive p hp).1 (hPositive p hp).2
  change 0 < (c*U φ p)*(c*V φ p) at h
  have h' : 0 < c^2*(U φ p*V φ p) := by nlinarith only [h]
  exact (pos_of_mul_pos_right h' (sq_nonneg c)).le

/-- The radius-wave integrand is bounded below by the centre-gauge
contribution on the whole past triangle. -/
theorem rrF1RI_backgroundRadiusSecondLower {a b Λ c : ℝ}
    (hab : a < b) (hb : b < 0) (hΛ : Λ < 0) (hc : c ≠ 0)
    {Ω r φ : ℝ × ℝ → ℝ} :
    let G := centreTriangle a b
    IsDoubleNullSolution 3 Λ G Ω r φ →
    HasCenterData G (phiCenterLog c) Ω r φ →
    (|Λ|/4)*(b-a) ≤ partialV G (partialV G r) (a,b) := by
  intro G hs hd
  let V := partialV G
  let L := fun p => Real.log (Ω p)
  have hs₂ := LocRi191.gtContU_solution_two hs
  have hcl : G ⊆ closure (interior G) := fun _ hp => mem_closure_interior_centreTriangle hab hp
  have hLog₂ : ContDiffOn ℝ 2 L G :=
    (hs.2.2.1.of_le (by norm_num)).log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hLogV := contDiffOn_partialV (n := 1) hLog₂ hs.2.1
  have hHor (p : ℝ × ℝ) (hp : p ∈ G) (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (t,p.2) ∈ G :=
    ⟨hp.1.trans ht.1,ht.2,hp.2.2⟩
  have hLogId (p : ℝ × ℝ) (hp : p ∈ G) : V L p = (Ω p)⁻¹*V Ω p :=
    GT03.partialV_log (hs.2.1 p hp) (hs.2.2.1.differentiableOn (by norm_num) p hp)
      (hs.2.2.2.2.2.1 p hp).ne'
  have hLogSign (p : ℝ × ℝ) (hp : p ∈ G) : 0 ≤ V L p := by
    have hseg := hHor p hp
    have h := horizontalAntitone hp.2.1 hseg hLogV.continuousOn
      (fun t ht => hLogV.differentiableOn one_ne_zero _ (hseg t ⟨ht.1.le,ht.2.le⟩))
      (fun t ht => by
        have hq := hseg t ⟨ht.1.le,ht.2.le⟩
        have hWave := (hs.2.2.2.2.2.2 _ hq).2.2.1
        have hProd := rrF1RI_scalarSlopeProductNonneg hab hb hΛ hc hs hd _ hq
        have hΛΩ := mul_nonpos_of_nonpos_of_nonneg hΛ.le (hs.2.2.2.2.2.1 _ hq).le
        linarith only [hWave,hProd,hΛΩ])
    have hCentre := hd.2 _ (hseg p.2 ⟨hp.2.1,le_rfl⟩) rfl
    change V L (p.2,p.2) ≤ V L (p.1,p.2) at h
    have hZero : V Ω (p.2,p.2) = 0 := hCentre.2.2.2.2.2.2
    rw [hLogId _ (hseg p.2 ⟨hp.2.1,le_rfl⟩),hZero,mul_zero,Prod.mk.eta] at h
    exact h
  have hOv (p : ℝ × ℝ) (hp : p ∈ G) : 0 ≤ V Ω p := by
    have h := hLogSign p hp
    rw [hLogId p hp] at h
    exact nonneg_of_mul_nonneg_right h (inv_pos.mpr (hs.2.2.2.2.2.1 p hp))
  have hO (p : ℝ × ℝ) (hp : p ∈ G) : 1 ≤ Ω p := by
    have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G :=
      ⟨hp.1,ht.1,ht.2.trans hp.2.2⟩
    have h := verticalMonotone hp.2.1 hseg hs.2.2.1.continuousOn
      (fun t ht => hs.2.2.1.differentiableOn (by norm_num) _ (hseg t ⟨ht.1.le,ht.2.le⟩))
      (fun t ht => hOv _ (hseg t ⟨ht.1.le,ht.2.le⟩))
    rw [(hd.2 _ (hseg p.1 ⟨le_rfl,hp.2.1⟩) rfl).2.2.2.2.1,Prod.mk.eta] at h
    exact h
  have hRv (p : ℝ × ℝ) (hp : p ∈ G) : 1/2 ≤ V r p := by
    have hseg := hHor p hp
    have h := rrF1D_outgoingTransport hs hΛ.le hp.2.1 hseg
      (fun t ht => (hd.1 _ (hseg t ht)).1)
    rw [(hd.2 _ (hseg p.2 ⟨hp.2.1,le_rfl⟩) rfl).1,Prod.mk.eta] at h
    exact h
  have hJet : ContDiffOn ℝ 1 (V (V r)) G :=
    contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2)
      (hs.2.2.2.1.of_le (by norm_num)) hs.2.1) hs.2.1
  have hseg (t : ℝ) (ht : t ∈ Icc a b) : (t,b) ∈ G := ⟨ht.1,ht.2,le_rfl⟩
  have hBound := image_sub_le_of_hasDerivAt hab.le
    (show ContinuousOn (fun t => V (V r) (t,b)) (Icc a b) from hJet.continuousOn.comp (by fun_prop) hseg)
    (fun t ht => (hasDerivWithinAt_sliceU
      (hJet.differentiableOn one_ne_zero _ (hseg t ⟨ht.1.le,ht.2.le⟩)) hseg).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (C := Λ/4) (fun t ht => by
      have hq := hseg t ⟨ht.1.le,ht.2.le⟩
      have hWave := (radiusWave_derivatives hs₂ hcl _ hq).1
      have hPart := mul_nonneg (hd.1 _ hq).1 (hOv _ hq)
      have hPart' := mul_le_mul (hO _ hq) (hRv _ hq)
        (by norm_num : (0:ℝ) ≤ 1/2) (zero_le_one.trans (hO _ hq))
      have hSum : 1/2 ≤ r (t,b)*V Ω (t,b)+Ω (t,b)*V r (t,b) := by
        linarith only [hPart,hPart']
      have h := mul_le_mul_of_nonpos_left hSum (show Λ/2 ≤ 0 by linarith only [hΛ])
      linarith only [h,hWave])
  have hZero : V (V r) (b,b) = 0 := (r63b4_radiusSecondCentre hs₂ hd (hseg b ⟨hab.le,le_rfl⟩)).2
  rw [hZero,zero_sub] at hBound
  rw [abs_of_neg hΛ]
  linarith only [hBound]

end CriticalCollapse.Cond
