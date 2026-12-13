module

public import CriticalCollapse.Proofs.BnChainD.RegularIntegralLimit
public import CriticalCollapse.Proofs.BnChainD.UniformAlgebra
public import CriticalCollapse.Proofs.AxcGeo2.IFForm

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology MeasureTheory AxcK3Verified AxcGeo2 GtCt14

/-- Graph node BNC09-06 (CTMAIN-ORDER B.5):
the FULL integral system passes to an actual C1 limit on the closed
quadrant. Both double integrals, both square-root transports and both
absolute-integrability clauses use the same limiting fields. The
linear lower bound supplies the singular domination; no mixed
derivative of the C1 limit is assumed. -/
theorem bnc0906_integral_system_limit {η Λ c C : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hC : 0 ≤ C)
    {rn ωn φn : ℕ → ℝ × ℝ → ℝ} {r ω φ : ℝ × ℝ → ℝ}
    (hrn : ∀ n, ContDiffOn ℝ 1 (rn n) (quadrant η))
    (hωn : ∀ n, ContDiffOn ℝ 1 (ωn n) (quadrant η))
    (hφn : ∀ n, ContDiffOn ℝ 1 (φn n) (quadrant η))
    (hr : ContDiffOn ℝ 1 r (quadrant η))
    (hω : ContDiffOn ℝ 1 ω (quadrant η))
    (hφ : ContDiffOn ℝ 1 φ (quadrant η))
    (hIF : ∀ n, IsIFSolution η Λ (rn n) (ωn n) (φn n))
    (hlinear : ∀ n, ∀ z ∈ quadrant η, c*(z.1+z.2) ≤ rn n z)
    (hbr : ∀ n, JetDist 1 (quadrant η) (rn n) (fun _ => 0) C)
    (hbφ : ∀ n, JetDist 1 (quadrant η) (φn n) (fun _ => 0) C)
    (lr : UniformJetLimit 1 (quadrant η) rn r)
    (lω : UniformJetLimit 1 (quadrant η) ωn ω)
    (lφ : UniformJetLimit 1 (quadrant η) φn φ) :
    IsIFSolution η Λ r ω φ := by
  have hK : IsCompact (quadrant η) := isCompact_Icc.prod isCompact_Icc
  have hU : UniqueDiffOn ℝ (quadrant η) := (uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)
  have crn := fun n => (hrn n).continuousOn
  have cωn := fun n => (hωn n).continuousOn
  have cpn := fun n => (c1_partialU_continuous hη (hφn n)).neg
  have cqn := fun n => c1_partialV_continuous hη (hφn n)
  have cAn := fun n => c1_partialV_continuous hη (hrn n)
  have cBn := fun n => c1_partialU_continuous hη (hrn n)
  have cp := (c1_partialU_continuous hη hφ).neg
  have cq := c1_partialV_continuous hη hφ
  have cA := c1_partialV_continuous hη hr
  have cB := c1_partialU_continuous hη hr
  have lp : TendstoUniformlyOn (fun n => scalarP η (φn n)) (scalarP η φ) atTop (quadrant η) := lφ.2.1.neg
  have lq : TendstoUniformlyOn (fun n => scalarQ η (φn n)) (scalarQ η φ) atTop (quadrant η) := lφ.2.2
  have mulLimit {an bn : ℕ → ℝ × ℝ → ℝ} {a b : ℝ × ℝ → ℝ}
      (can : ∀ n, ContinuousOn (an n) (quadrant η)) (cbn : ∀ n, ContinuousOn (bn n) (quadrant η))
      (ca : ContinuousOn a (quadrant η)) (cb : ContinuousOn b (quadrant η))
      (la : TendstoUniformlyOn an a atTop (quadrant η))
      (lb : TendstoUniformlyOn bn b atTop (quadrant η)) :
      TendstoUniformlyOn (fun n z => an n z*bn n z) (fun z => a z*b z) atTop (quadrant η) :=
    BnChainA.bnc09RpLoc_jet_mul hK hU (fun n => contDiffOn_zero.mpr (can n))
      (fun n => contDiffOn_zero.mpr (cbn n)) (contDiffOn_zero.mpr ca) (contDiffOn_zero.mpr cb) la lb
  have lexp : TendstoUniformlyOn (fun n z => Real.exp (ωn n z)) (fun z => Real.exp (ω z))
      atTop (quadrant η) := BnChainA.bnc09RpLoc_jet_exp hK hU
    (fun n => contDiffOn_zero.mpr (cωn n)) (contDiffOn_zero.mpr hω.continuousOn) lω.1
  have lc : TendstoUniformlyOn (fun (_ : ℕ) (_ : ℝ × ℝ) => |Λ|/2)
      (fun _ => |Λ|/2) atTop (quadrant η) := (tendsto_const_nhds : Tendsto (fun _ : ℕ => |Λ|/2) atTop (𝓝 (|Λ|/2))).tendstoUniformlyOn_const _
  have lcexp := mulLimit (fun _ => continuousOn_const) (fun n => (cωn n).rexp)
    continuousOn_const hω.continuousOn.rexp lc lexp
  have lgr : TendstoUniformlyOn (fun n => radiusSource Λ (rn n) (ωn n))
      (radiusSource Λ r ω) atTop (quadrant η) :=
    mulLimit (fun n => continuousOn_const.mul (cωn n).rexp) crn
      (continuousOn_const.mul hω.continuousOn.rexp) hr.continuousOn lcexp lr.1
  have lgw : TendstoUniformlyOn (fun n => omegaSource η Λ (ωn n) (φn n))
      (omegaSource η Λ ω φ) atTop (quadrant η) :=
    (mulLimit cpn cqn cp cq lp lq).add lcexp
  have cgrn : ∀ n, ContinuousOn (radiusSource Λ (rn n) (ωn n)) (quadrant η) := fun n => (continuousOn_const.mul (cωn n).rexp).mul (crn n)
  have cgr : ContinuousOn (radiusSource Λ r ω) (quadrant η) := (continuousOn_const.mul hω.continuousOn.rexp).mul hr.continuousOn
  have cgwn : ∀ n, ContinuousOn (omegaSource η Λ (ωn n) (φn n)) (quadrant η) := fun n => ((cpn n).mul (cqn n)).add (continuousOn_const.mul (cωn n).rexp)
  have cgw : ContinuousOn (omegaSource η Λ ω φ) (quadrant η) := (cp.mul cq).add (continuousOn_const.mul hω.continuousOn.rexp)
  have eqLimit {an bn : ℕ → ℝ} {a b : ℝ}
      (la : Tendsto an atTop (𝓝 a)) (lb : Tendsto bn atTop (𝓝 b)) (he : ∀ n, an n=bn n) : a=b :=
    tendsto_nhds_unique la (lb.congr' (Eventually.of_forall (fun n => (he n).symm)))
  have hlow (z : ℝ × ℝ) (hz : z ∈ quadrant η) : c*(z.1+z.2) ≤ r z :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (lr.1.tendsto_at hz)
      (Eventually.of_forall (fun n => hlinear n z hz))
  have hTP (x y : ℝ) (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
      IntervalIntegrable (fun t => radiusB η r (x,t)*scalarQ η φ (x,t)/(2*Real.sqrt (r (x,t)))) volume 0 y ∧
      Real.sqrt (r (x,y))*scalarP η φ (x,y)=Real.sqrt (r (x,0))*scalarP η φ (x,0)+
        ∫ t in (0:ℝ)..y, radiusB η r (x,t)*scalarQ η φ (x,t)/(2*Real.sqrt (r (x,t))) := by
    have hm : MapsTo (fun t : ℝ => (x,t)) (Icc 0 y) (quadrant η) :=
      fun t ht => ⟨hx,⟨ht.1,ht.2.trans hy.2⟩⟩
    apply bnc0906_sqrt_transport_limit hy.1 hc (mul_self_nonneg C)
      (Rn := fun n t => rn n (x,t)) (R := fun t => r (x,t))
      (Nn := fun n t => radiusB η (rn n) (x,t)*scalarQ η (φn n) (x,t))
      (N := fun t => radiusB η r (x,t)*scalarQ η φ (x,t))
      (Yn := fun n t => scalarP η (φn n) (x,t)) (Y := fun t => scalarP η φ (x,t))
      (fun n => (crn n).comp (continuous_const.prodMk continuous_id).continuousOn hm)
      (fun n => ((cBn n).mul (cqn n)).comp (continuous_const.prodMk continuous_id).continuousOn hm)
      (hr.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm)
      ((cB.mul cq).comp (continuous_const.prodMk continuous_id).continuousOn hm)
    · intro n t ht
      have he := hlinear n (x,t) (hm ht)
      dsimp at he
      nlinarith [mul_nonneg hc.le hx.1]
    · intro n t ht
      rw [abs_mul]
      exact mul_le_mul (by simpa [radiusB,partialU] using (hbr n).2.1 (x,t) (hm ht))
        (by simpa [scalarQ,partialV] using (hbφ n).2.2 (x,t) (hm ht)) (abs_nonneg _) hC
    · exact fun t ht => lr.1.tendsto_at (hm ht)
    · exact fun t ht => (lr.2.1.tendsto_at (hm ht)).mul (lq.tendsto_at (hm ht))
    · exact lp.tendsto_at (hm ⟨le_rfl,hy.1⟩)
    · exact lp.tendsto_at (hm ⟨hy.1,le_rfl⟩)
    · intro n
      by_cases hz : (x,y)=(0,0)
      · have hx0 := congrArg Prod.fst hz
        have hy0 := congrArg Prod.snd hz
        change x=0 at hx0
        change y=0 at hy0
        simp [hx0,hy0]
      · exact (hIF n).transport_p x hx y hy hz
  have hTQ (x y : ℝ) (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
      IntervalIntegrable (fun t => radiusA η r (t,y)*scalarP η φ (t,y)/(2*Real.sqrt (r (t,y)))) volume 0 x ∧
      Real.sqrt (r (x,y))*scalarQ η φ (x,y)=Real.sqrt (r (0,y))*scalarQ η φ (0,y)+
        ∫ t in (0:ℝ)..x, radiusA η r (t,y)*scalarP η φ (t,y)/(2*Real.sqrt (r (t,y))) := by
    have hm : MapsTo (fun t : ℝ => (t,y)) (Icc 0 x) (quadrant η) :=
      fun t ht => ⟨⟨ht.1,ht.2.trans hx.2⟩,hy⟩
    apply bnc0906_sqrt_transport_limit hx.1 hc (mul_self_nonneg C)
      (Rn := fun n t => rn n (t,y)) (R := fun t => r (t,y))
      (Nn := fun n t => radiusA η (rn n) (t,y)*scalarP η (φn n) (t,y))
      (N := fun t => radiusA η r (t,y)*scalarP η φ (t,y))
      (Yn := fun n t => scalarQ η (φn n) (t,y)) (Y := fun t => scalarQ η φ (t,y))
      (fun n => (crn n).comp (continuous_id.prodMk continuous_const).continuousOn hm)
      (fun n => ((cAn n).mul (cpn n)).comp (continuous_id.prodMk continuous_const).continuousOn hm)
      (hr.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hm)
      ((cA.mul cp).comp (continuous_id.prodMk continuous_const).continuousOn hm)
    · intro n t ht
      have he := hlinear n (t,y) (hm ht)
      dsimp at he
      nlinarith [mul_nonneg hc.le hy.1]
    · intro n t ht
      rw [abs_mul]
      exact mul_le_mul (by simpa [radiusA,partialV] using (hbr n).2.2 (t,y) (hm ht))
        (by simpa [scalarP,partialU,abs_neg] using (hbφ n).2.1 (t,y) (hm ht)) (abs_nonneg _) hC
    · exact fun t ht => lr.1.tendsto_at (hm ht)
    · exact fun t ht => (lr.2.2.tendsto_at (hm ht)).mul (lp.tendsto_at (hm ht))
    · exact lq.tendsto_at (hm ⟨le_rfl,hx.1⟩)
    · exact lq.tendsto_at (hm ⟨hx.1,le_rfl⟩)
    · intro n
      by_cases hz : (x,y)=(0,0)
      · have hx0 := congrArg Prod.fst hz
        have hy0 := congrArg Prod.snd hz
        change x=0 at hx0
        change y=0 at hy0
        simp [hx0,hy0]
      · exact (hIF n).transport_q x hx y hy hz
  refine ⟨isTransportField_of_continuous cp,isTransportField_of_continuous cq,
    isTransportField_of_continuous cgr,isTransportField_of_continuous cgw,?_,?_,?_,
    fun x hx y hy _ => (hTP x y hx hy).2,fun x hx y hy _ => (hTQ x y hx hy).2,
    fun x hx y hy => (hTP x y hx hy).1,fun x hx y hy => (hTQ x y hx hy).1⟩
  · intro z hz hne
    have hsum : 0 < z.1+z.2 := by
      by_contra hh
      have h1 : z.1=0 := by linarith [hz.1.1,hz.2.1]
      have h2 : z.2=0 := by linarith [hz.1.1,hz.2.1]
      exact hne (Prod.ext h1 h2)
    exact (mul_pos hc hsum).trans_le (hlow z hz)
  · intro x hx y hy
    have hsub : Icc 0 x ×ˢ Icc 0 y ⊆ quadrant η :=
      fun z hz => ⟨⟨hz.1.1,hz.1.2.trans hx.2⟩,⟨hz.2.1,hz.2.2.trans hy.2⟩⟩
    have li := bnc0906_rectangle_integral_limit hx.1 hy.1
      (fun n => (cgrn n).mono hsub) (cgr.mono hsub) (lgr.mono hsub)
    exact eqLimit (lr.1.tendsto_at ⟨hx,hy⟩)
      (((lr.1.tendsto_at ⟨hx,⟨le_rfl,hη.le⟩⟩).add
        (lr.1.tendsto_at ⟨⟨le_rfl,hη.le⟩,hy⟩)).add li)
      (fun n => (hIF n).radius_integral x hx y hy)
  · intro x hx y hy
    have hsub : Icc 0 x ×ˢ Icc 0 y ⊆ quadrant η :=
      fun z hz => ⟨⟨hz.1.1,hz.1.2.trans hx.2⟩,⟨hz.2.1,hz.2.2.trans hy.2⟩⟩
    have li := bnc0906_rectangle_integral_limit hx.1 hy.1
      (fun n => (cgwn n).mono hsub) (cgw.mono hsub) (lgw.mono hsub)
    exact eqLimit (lω.1.tendsto_at ⟨hx,hy⟩)
      ((((lω.1.tendsto_at ⟨hx,⟨le_rfl,hη.le⟩⟩).add
        (lω.1.tendsto_at ⟨⟨le_rfl,hη.le⟩,hy⟩)).sub
        (lω.1.tendsto_at ⟨⟨le_rfl,hη.le⟩,⟨le_rfl,hη.le⟩⟩)).add li)
      (fun n => (hIF n).omega_integral x hx y hy)

end CriticalCollapse.BnChainD
