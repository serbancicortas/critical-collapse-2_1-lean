module

public import CriticalCollapse.Proofs.SideS3.LocalLeibniz
public import CriticalCollapse.Proofs.SideS3.S0TimeKernel

/-! # Actual second radial inner derivative for GT-CT-S0
Source: L.257–265.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2

/-- Graph node GT-CT-S0 (L.264): joint continuity of the radial kernel derivative
on its open analytic domain. -/
lemma continuousOn_gR_open {σ : ℝ} (hσ : 0 < σ) : ContinuousOn (gR σ) (sideOpen σ) := by
  intro q hq
  have hρ : 0 < q.1 := hq.1
  have hZ : ContinuousAt (fun q : ℝ × ℝ => sideZ q.1 σ q.2) q := by
    unfold sideZ
    fun_prop (disch := positivity)
  have hM : ContinuousAt (fun q : ℝ × ℝ => sM σ q.1) q := by
    unfold sM
    exact (continuousAt_fst.mul_const σ).rpow_const (Or.inl (by positivity))
  have hE : ContinuousAt (fun z : ℝ × ℝ => legendrePExt (sideZ z.1 σ z.2)) q :=
    (analyticOnNhd_legendrePExt (sideZ q.1 σ q.2) hq.2).continuousAt.comp (f := fun z : ℝ × ℝ => sideZ z.1 σ z.2) hZ
  have hE1 : ContinuousAt (fun z : ℝ × ℝ => deriv legendrePExt (sideZ z.1 σ z.2)) q :=
    (analyticOnNhd_legendrePExt.deriv (sideZ q.1 σ q.2) hq.2).continuousAt.comp (f := fun z : ℝ × ℝ => sideZ z.1 σ z.2) hZ
  have hzr : ContinuousAt (fun q : ℝ × ℝ => sZr σ q.1 q.2) q := by
    unfold sZr
    fun_prop (disch := positivity)
  unfold gR
  exact (((hM.neg.div (continuousAt_fst.const_mul 2) (by positivity)).mul hE).add
    (hM.mul (hE1.mul hzr))).const_mul (1/2:ℝ) |>.continuousWithinAt

/-- Graph node GT-CT-S0 (L.264): joint continuity of the second radial kernel
formula on its open analytic domain. -/
lemma continuousOn_gRR_open {σ : ℝ} (hσ : 0 < σ) : ContinuousOn (gRR σ) (sideOpen σ) := by
  intro q hq
  have hρ : 0 < q.1 := hq.1
  have hZ : ContinuousAt (fun q : ℝ × ℝ => sideZ q.1 σ q.2) q := by
    unfold sideZ
    fun_prop (disch := positivity)
  have hM : ContinuousAt (fun q : ℝ × ℝ => sM σ q.1) q := by
    unfold sM
    exact (continuousAt_fst.mul_const σ).rpow_const (Or.inl (by positivity))
  have hE : ContinuousAt (fun z : ℝ × ℝ => legendrePExt (sideZ z.1 σ z.2)) q :=
    (analyticOnNhd_legendrePExt (sideZ q.1 σ q.2) hq.2).continuousAt.comp (f := fun z : ℝ × ℝ => sideZ z.1 σ z.2) hZ
  have hE1 : ContinuousAt (fun z : ℝ × ℝ => deriv legendrePExt (sideZ z.1 σ z.2)) q :=
    (analyticOnNhd_legendrePExt.deriv (sideZ q.1 σ q.2) hq.2).continuousAt.comp (f := fun z : ℝ × ℝ => sideZ z.1 σ z.2) hZ
  have hE2 : ContinuousAt (fun z : ℝ × ℝ => deriv (deriv legendrePExt) (sideZ z.1 σ z.2)) q :=
    (analyticOnNhd_legendrePExt.deriv.deriv (sideZ q.1 σ q.2) hq.2).continuousAt.comp (f := fun z : ℝ × ℝ => sideZ z.1 σ z.2) hZ
  have hzr : ContinuousAt (fun q : ℝ × ℝ => sZr σ q.1 q.2) q := by
    unfold sZr
    fun_prop (disch := positivity)
  have hzrr : ContinuousAt (fun q : ℝ × ℝ => sZrr σ q.1 q.2) q := by
    unfold sZrr
    fun_prop (disch := positivity)
  unfold gRR
  have h1 := ((hM.const_mul 3).div ((continuousAt_fst.pow 2).const_mul 4) (by exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hρ.ne'))).mul hE
  have h2 := (((hM.neg.div (continuousAt_fst.const_mul 2) (by positivity)).const_mul 2).mul (hE1.mul hzr))
  exact ((h1.add h2).add (hM.mul ((hE2.mul (hzr.pow 2)).add (hE1.mul hzrr)))).const_mul
    (1/2:ℝ) |>.continuousWithinAt

/-- Graph node GT-CT-S0 (L.257–258): differentiating the radial inner formula
produces exactly the source's second radial expression, at time-interior output points. -/
theorem gtCtS0_hasDerivAt_innerRadial {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    HasDerivAt (fun r => sideWR g r σ t)
      (innerRR g (partialV (sideTriangle t₀ δ) g) ρ σ t) ρ := by
  let Δ := sideTriangle t₀ δ
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hσδ : σ ≤ δ/2 := by linarith
  let U : Set (ℝ × ℝ) := sideOpen σ ∩ {q | t₀+σ < t-q.2 ∧ t-q.2 < t₀+δ-σ}
  have hU : IsOpen U := (isOpen_sideOpen hσ).inter
    ((isOpen_lt continuous_const (continuous_const.sub continuous_snd)).inter
      (isOpen_lt (continuous_const.sub continuous_snd) continuous_const))
  have hmap : ∀ q ∈ U, (σ,t-q.2) ∈ Δ := fun q hq =>
    ⟨hσ.le,hσδ,hq.2.1.le,hq.2.2.le⟩
  have hcG : ContinuousOn (fun q : ℝ × ℝ => g (σ,t-q.2)) U :=
    hg.continuousOn.comp (by fun_prop) hmap
  have hseg : ({ρ} ×ˢ uIcc (-(ρ-σ)) (ρ-σ)) ⊆ U := by
    rintro ⟨r,s⟩ ⟨hr,hs⟩
    simp only [mem_singleton_iff] at hr
    subst r
    rw [uIcc_of_le (by linarith)] at hs
    exact ⟨sideRegion_subset_open hσ ⟨hσρ,abs_le.2 hs⟩,by linarith [hs.2],by linarith [hs.1]⟩
  have hi := hasDerivAt_movingIntegral_open
    (F := fun r s => gR σ (r,s)*g (σ,t-s))
    (F' := fun r s => gRR σ (r,s)*g (σ,t-s)) hU
    ((continuousOn_gR_open hσ).mono (fun _ h => h.1) |>.mul hcG)
    ((continuousOn_gRR_open hσ).mono (fun _ h => h.1) |>.mul hcG)
    (fun q hq => (hasDerivAt_gR hσ hq.1).mul_const (g (σ,t-q.2)))
    (((hasDerivAt_id ρ).sub_const σ).neg) ((hasDerivAt_id ρ).sub_const σ) hseg
  have hslice (y : ℝ) (hylo : t₀+σ < y) (hyhi : y < t₀+δ-σ) :
      HasDerivAt (fun y => g (σ,y)) (partialV Δ g (σ,y)) y := by
    have hp : (σ,y) ∈ Δ := ⟨hσ.le,hσδ,hylo.le,hyhi.le⟩
    apply (hasDerivWithinAt_timeSlice (hg.differentiableOn (by norm_num) _ hp)).hasDerivAt
    apply Filter.mem_of_superset (Ioo_mem_nhds hylo hyhi)
    intro z hz
    exact ⟨hσ.le,hσδ,hz.1.le,hz.2.le⟩
  have hminus := (hslice (t-(ρ-σ)) (by linarith) (by linarith)).comp ρ
    ((hasDerivAt_const ρ t).sub ((hasDerivAt_id ρ).sub_const σ))
  have hplus := (hslice (t+(ρ-σ)) (by linarith) (by linarith)).comp ρ
    ((hasDerivAt_const ρ t).add ((hasDerivAt_id ρ).sub_const σ))
  have hk : HasDerivAt (fun r => sideKappa r σ) (deriv (fun r => sideKappa r σ) ρ) ρ := by
    exact ((hasDerivAt_sM hσ hρ).const_mul (1/2:ℝ)).differentiableAt.hasDerivAt
  have h := (hk.mul (hminus.add hplus)).add hi
  convert h using 1
  · rfl
  · dsimp only [Δ,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.mul_apply,Function.comp_apply,id_eq]
    simp only [innerRR,gR_neg,zero_sub,zero_add,mul_one,mul_neg,sub_neg_eq_add]
    ring

/-- Graph node GT-CT-S0 (L.259–265): the actual radial derivative of W_ρ
satisfies the homogeneous EPD identity in the time interior. -/
theorem gtCtS0_innerHomogeneous {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    HasDerivAt (fun r => sideWR g r σ t)
      (sideWT (partialV (sideTriangle t₀ δ) g) ρ σ t-sideWR g ρ σ t/ρ) ρ := by
  have hp : (ρ,t) ∈ sideTriangle t₀ δ := ⟨hσ.le.trans hσρ,by linarith,htlo.le,hthi.le⟩
  have hc : ContinuousOn (fun s => g (σ,t-s)) (Icc (-(ρ-σ)) (ρ-σ)) :=
    hg.continuousOn.comp (by fun_prop)
      (fun s hs => sideTriangle_cone hp ⟨hσ.le,hσρ⟩ (abs_le.2 hs))
  have he := gtCtS0_innerFormulaResidual hσ hσρ hc (partialV (sideTriangle t₀ δ) g)
  rw [gtCtS0_innerTT_eq hg hp hσ hσρ] at he
  exact (gtCtS0_hasDerivAt_innerRadial hg hσ hσρ htlo hthi).congr_deriv (by linarith)

end CriticalCollapse.SideS3
