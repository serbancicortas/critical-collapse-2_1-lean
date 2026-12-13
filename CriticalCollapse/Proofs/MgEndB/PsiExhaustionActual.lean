module

public import CriticalCollapse.Proofs.MgEndB.JointRadialExhaustion
public import CriticalCollapse.Proofs.MgEndB.PsiSliceContinuity

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- MG-PSIp#gronwall, MASS-GAP L1162: perform simultaneous radial
exhaustion for the ACTUAL slice and area energies. Both uncut integrabilities,
the factor-13 bound, and both full cutoff limits follow from the uniform
cutoff estimates. No uncut energy is postulated. -/
theorem psi_exhaustion_actual {k : ℕ} {Λ R a u σ C E0 : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ} {e : ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (hu : u ∈ Ico 0 a) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ ε ∈ Ioc 0 (r (u,a)), psiSlice D r φ a σ ε u+psiCutoffBulk D r φ a σ ε u ≤
      13*(C+e ε)*E0) :
    IntervalIntegrable (fun y => y^(-σ)*partialV (bondiImage D r a)
      (psi (bondiImage D r a) (bondiW D r φ a)) (uB D r u,y)^2) volume 0 (r (u,a)) ∧
    IntegrableOn (psiBulkDensity D r φ a σ) (truncBondi D r a u) volume ∧
    psiSlice D r φ a σ 0 u+psiBulk D r φ a σ u ≤ 13*C*E0 ∧
    Tendsto (fun ε => psiSlice D r φ a σ ε u) (𝓝[>] 0) (𝓝 (psiSlice D r φ a σ 0 u)) ∧
    Tendsto (fun ε => psiCutoffBulk D r φ a σ ε u) (𝓝[>] 0) (𝓝 (psiBulk D r φ a σ u)) := by
  let B := r (u,a)
  let U := bondiImage D r a
  let ps := psi U (bondiW D r φ a)
  let f := fun y:ℝ => y^(-σ)*partialV U ps (uB D r u,y)^2
  let g := psiBulkDensity D r φ a σ
  let S := Icc (0:ℝ) B
  let T := truncBondi D r a u
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hp : (u,a) ∈ deltaP a := mem_deltaP_iff.mpr ⟨hu.1,hu.2.le,le_rfl,hu.2⟩
  have hB : 0 < B := by
    have hr := hd.2.2.2.2.2.2.1 _ (hDp hp)
    exact lt_of_le_of_ne hr.1 (fun he => hu.2.ne (hr.2.mp he.symm))
  have hT := (truncBondi_isCompact hΛ hd hDp hu.1 hu.2).1
  have hqr : ∀ q ∈ T, 0 ≤ q.2 := by
    rintro q ⟨p,hp,he⟩
    rw [← he]
    exact (hd.2.2.2.2.2.2.1 p (hDp hp.1)).1
  have hsliceSet (ε:ℝ) (hε:0<ε) : S ∩ {y | ε ≤ y} = Icc ε B := by
    ext y
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hε.le.trans h.1,h.2⟩,h.1⟩⟩
  have hbulkSet (ε:ℝ) (hε:0<ε) : T ∩ {q:ℝ×ℝ | ε ≤ q.2} = cutoffBondi D r a u ε := by
    rw [cutoffBondi_eq_image hd hDp hv hu.1 hu.2 hε]
    ext q
    constructor
    · rintro ⟨⟨p,hp,he⟩,hr⟩
      refine ⟨p,⟨hp.1,hp.2,?_⟩,he⟩
      change ε ≤ q.2 at hr
      simpa only [← he,chartMap] using hr
    · rintro ⟨p,hp,he⟩
      exact ⟨⟨p,⟨hp.1,hp.2.1⟩,he⟩,by change ε ≤ q.2; simpa only [← he,chartMap] using hp.2.2⟩
  have hsliceEq (ε:ℝ) (hε:ε∈Ioc 0 B) : (∫ y in S ∩ {y | ε ≤ y}, f y) = psiSlice D r φ a σ ε u := by
    rw [hsliceSet ε hε.1,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hε.2]
    rfl
  have hbulkEq (ε:ℝ) (hε:0<ε) : (∫ q in T ∩ {q:ℝ×ℝ | ε ≤ q.2}, g q) = psiCutoffBulk D r φ a σ ε u := by
    rw [hbulkSet ε hε]
    rfl
  have hfi : ∀ ε ∈ Ioc 0 B, IntegrableOn f (S ∩ {y | ε ≤ y}) volume := by
    intro ε hε
    rw [hsliceSet ε hε.1]
    have hC := (cutoff_fields_continuousOn (σ:=σ) hΛ hd hDp hv hf hu.1 hu.2 hε.1).2.2.2.2.2.2.1
    have hgpSlice : ContinuousOn (fun y => partialV U ps (uB D r u,y)) (Icc ε B) :=
      hC.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy => ⟨u,⟨hu.1,le_rfl⟩,rfl,hy⟩)
    have hfc : ContinuousOn f (Icc ε B) :=
      (continuousOn_id.rpow_const (fun y hy => Or.inl (hε.1.trans_le hy.1).ne')).mul (hgpSlice.pow 2)
    exact hfc.integrableOn_compact isCompact_Icc
  have hgi : ∀ ε ∈ Ioc 0 B, IntegrableOn g (T ∩ {q:ℝ×ℝ | ε ≤ q.2}) volume := by
    intro ε hε
    rw [hbulkSet ε hε.1]
    have hC := cutoff_fields_continuousOn (σ:=σ) hΛ hd hDp hv hf hu.1 hu.2 hε.1
    have hK := cutoffBondi_isCompact hΛ hd hDp hv hu.1 hu.2 hε.1
    have hpos : ∀ q ∈ cutoffBondi D r a u ε, 0 < q.2 :=
      fun q hq => hε.1.trans_le hq.choose_spec.2.2.1
    have hp (p:ℝ) : ContinuousOn (fun q:ℝ×ℝ => q.2^p) (cutoffBondi D r a u ε) :=
      continuousOn_snd.rpow_const (fun q hq => Or.inl (hpos q hq).ne')
    have hgc : ContinuousOn g (cutoffBondi D r a u ε) :=
      ((hC.2.2.2.2.2.2.1.pow 2).div (hp (1+σ)) (fun q hq => (Real.rpow_pos_of_pos (hpos q hq) _).ne')).add
        ((hC.2.2.2.2.2.1.pow 2).div (hp (3+σ)) (fun q hq => (Real.rpow_pos_of_pos (hpos q hq) _).ne'))
    exact hgc.integrableOn_compact hK
  have hfz : f 0 = 0 := by dsimp only [f]; rw [Real.zero_rpow (neg_ne_zero.mpr hσ.ne'),zero_mul]
  have hgz : ∀ q ∈ T, q.2 = 0 → g q = 0 := by
    intro q hq hz
    dsimp only [g,psiBulkDensity]
    rw [hz,Real.zero_rpow (by linarith only [hσ] : 1+σ ≠ 0),
      Real.zero_rpow (by linarith only [hσ] : 3+σ ≠ 0)]
    simp only [div_zero,add_zero]
  obtain ⟨hif,hig,hh,hlf,hlg⟩ := joint_radial_exhaustion (μ:=volume) (ν:=volume) (S:=S) (T:=T) (f:=f) (g:=g) (r:=id) (s:=Prod.snd) (a:=C)
    measurableSet_Icc hT.isClosed.measurableSet measurable_id measurable_snd hB hE0
    (fun y hy => hy.1) hqr
    (fun y hy => mul_nonneg (Real.rpow_nonneg hy.1 _) (sq_nonneg _))
    (fun q hq => psiBulkDensity_nonneg D r φ a σ (hqr q hq))
    (fun y hy hz => by have hy0 : y = 0 := hz; rw [hy0]; exact hfz) hgz hfi hgi he
    (fun ε hε => by
      change (∫ y in S ∩ {y | ε ≤ y}, f y)+(∫ q in T ∩ {q:ℝ×ℝ | ε ≤ q.2}, g q) ≤ 13*(C+e ε)*E0
      rw [hsliceEq ε hε,hbulkEq ε hε.1]
      exact hbound ε hε)
  have hfullEq : (∫ y in S, f y) = psiSlice D r φ a σ 0 u := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hB.le]
    rfl
  have hevent : ∀ᶠ ε:ℝ in 𝓝[>] 0, ε ∈ Ioc 0 B := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hB).filter_mono nhdsWithin_le_nhds] with ε hε hεB
    exact ⟨hε,hεB.le⟩
  rw [hfullEq] at hh hlf
  have hlf' : Tendsto (fun ε => psiSlice D r φ a σ ε u) (𝓝[>] 0) (𝓝 (psiSlice D r φ a σ 0 u)) := by
    apply hlf.congr'
    filter_upwards [hevent] with ε hε
    exact hsliceEq ε hε
  have hlg' : Tendsto (fun ε => psiCutoffBulk D r φ a σ ε u) (𝓝[>] 0) (𝓝 (psiBulk D r φ a σ u)) := by
    apply hlg.congr'
    filter_upwards [hevent] with ε hε
    exact hbulkEq ε hε.1
  refine ⟨?_,hig,hh,hlf',hlg'⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le]
  exact hif.mono_set Ioc_subset_Icc_self

end CriticalCollapse.MgEndB
