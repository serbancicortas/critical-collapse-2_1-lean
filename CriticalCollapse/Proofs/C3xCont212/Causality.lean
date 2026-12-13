module

public import CriticalCollapse.Proofs.Uc196.GgUcr
public import CriticalCollapse.Proofs.SmallSet2.Propagation
public import CriticalCollapse.Proofs.SmallSet2.CtxRepr
public import CriticalCollapse.Proofs.Loc4A.Translate
public import CriticalCollapse.Proofs.ReadyD179.Consts

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Filter Topology MeasureTheory Loc4 GtCt14 Flat Abel ReadyD179 SmallSet2

/--: the outgoing radius trace in centre-normalised coordinates. -/
noncomputable def coneRadius (t₀ : ℝ) (X : Triple) (v : ℝ) : ℝ :=
  X.1 ((v-t₀)/2, (t₀+v)/2)

/-- and L.625: K(G) is the outgoing restriction of S[N]. -/
noncomputable def coneCorrection (t₀ δ : ℝ) (X : Triple) (v : ℝ) : ℝ :=
  sideS (scalarSource t₀ δ X) ((v-t₀)/2, (t₀+v)/2)

/-- Graph node CTX-VC#causality: formula (star) is
Volterra, including the upper endpoint, with possibly different ambient lengths. -/
theorem ctxVc_abelInverse_local {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f g : ℝ → ℝ} (he : EqOn f g (Icc 0 a)) :
    EqOn (abelInverse b f) (abelInverse a g) (Icc 0 a) := by
  intro τ hτ
  by_cases hz : τ = 0
  · subst τ
    simpa [abelInverse] using he ⟨le_rfl, ha.le⟩
  have hτ0 : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hz)
  unfold abelInverse
  rw [he ⟨le_rfl, ha.le⟩]
  congr 1
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [] with x
  intro hx
  have hx' : x ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
  by_cases hx1 : x = 1
  · subst x
    simp
  have hxa : τ*x ∈ Ioo (0 : ℝ) a := by
    constructor
    · exact mul_pos hτ0 hx'.1
    · have : x < 1 := lt_of_le_of_ne hx'.2 hx1
      have hh := mul_lt_mul_of_pos_left this hτ0
      nlinarith [hτ.2]
  have hxb : τ*x ∈ Ioo (0 : ℝ) b := ⟨hxa.1, hxa.2.trans_le hab⟩
  have hnha : Icc (0 : ℝ) a ∈ 𝓝 (τ*x) := Icc_mem_nhds hxa.1 hxa.2
  have hnhb : Icc (0 : ℝ) b ∈ 𝓝 (τ*x) := Icc_mem_nhds hxb.1 hxb.2
  have he' : f =ᶠ[𝓝 (τ*x)] g := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Icc 0 a, hnha, fun y hy => he hy⟩
  rw [derivWithin_of_mem_nhds hnhb, derivWithin_of_mem_nhds hnha, he'.deriv_eq]

/-- Graph node CTX-VC#causality (SWEEP2 section 6):
restriction of a pinned centre solution equals the old solution on the closed
old triangle, at the source's admissible M prime. -/
theorem ctxVc_restriction {Λ t₀ η δ : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hΛ : Λ < 0) (hη : 0 < η) (hηδ : η ≤ δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+η)))
    (hpin : EqOn G F (Icc t₀ (t₀+η)))
    (hwidth : δ ≤ delta14 (bigM2 Λ (kappa2 t₀ η F+1)))
    (hX : X ∈ classUJ Λ F t₀ η) (hY : Y ∈ classUJ Λ G t₀ δ) :
    EqOn Y.1 X.1 (deltaJ t₀ η) ∧ EqOn Y.2.1 X.2.1 (deltaJ t₀ η) ∧
      EqOn Y.2.2 X.2.2 (deltaJ t₀ η) := by
  have hδ : 0 < δ := hη.trans_le hηδ
  have hsub : deltaJ t₀ η ⊆ deltaJ t₀ δ := by
    intro p hp
    exact ⟨hp.1, hp.2.1.trans (by linarith), hp.2.2.1, hp.2.2.2.trans (by linarith)⟩
  have hY' := gtCt14Uniqueness_restrictClass hδ hη hsub hY
  have hYF : Y ∈ classUJ Λ F t₀ η := by
    refine ⟨hY'.1, hY'.2.1, hY'.2.2.1, hY'.2.2.2.1,
      hY'.2.2.2.2.1, hY'.2.2.2.2.2.1, hY'.2.2.2.2.2.2.1, ?_⟩
    intro p hp
    have hc := hY'.2.2.2.2.2.2.2 p hp
    have ht : p.2 ∈ Icc t₀ (t₀+η) := by
      have hz : p.1 = 0 := hp.2
      constructor <;> linarith [hp.1.2.2.1, hp.1.2.2.2]
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
      hc.2.2.2.2.1.trans (hpin ht), hc.2.2.2.2.2⟩
  have hM : 4*(1+|Λ|+fC2Norm t₀ η F^2) ≤ bigM2 Λ (kappa2 t₀ η F+1) := by
    have h0 := fC2Norm_nonneg t₀ η F
    have hκ := le_max_right (1 : ℝ) (fC2Norm t₀ η F)
    change fC2Norm t₀ η F ≤ kappa2 t₀ η F at hκ
    dsimp [bigM2]
    nlinarith
  obtain ⟨⟨Sg, _, _, _, hu⟩, _⟩ := Uc196.ggUcr hΛ hη hF _ hM (hηδ.trans hwidth)
  have hy := hu Y hYF
  have hx := hu X hX
  exact ⟨fun p hp => (hy.1 hp).trans (hx.1 hp).symm,
    fun p hp => (hy.2.1 hp).trans (hx.2.1 hp).symm,
    fun p hp => (hy.2.2 hp).trans (hx.2.2 hp).symm⟩

/-- Graph node CTX-VC#causality: points of the old outgoing
cone belong to the closed old triangle, including both endpoints. -/
theorem ctxVc_conePoint_mem {t₀ η v : ℝ} (_hη : 0 ≤ η)
    (hv : v ∈ Icc t₀ (t₀+η)) :
    ((v-t₀)/2, (t₀+v)/2) ∈ deltaJ t₀ η := by
  constructor
  · dsimp; linarith [hv.1]
  constructor
  · dsimp; linarith [hv.2]
  constructor <;> dsimp <;> linarith [hv.1, hv.2]

/-- Graph node CTX-VC#causality: the translated Abel
inverse is Volterra without any regularity premise on the larger argument. -/
theorem ctxVc_inverse_local {t₀ η δ : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    {f g : ℝ → ℝ} (he : EqOn f g (Icc t₀ (t₀+η))) :
    EqOn (flatConeInverse t₀ δ f) (flatConeInverse t₀ η g) (Icc t₀ (t₀+η)) := by
  have he0 : EqOn (fun t => f (t₀+t)) (fun t => g (t₀+t)) (Icc 0 η) := by
    intro t ht
    apply he
    constructor <;> linarith [ht.1, ht.2]
  intro v hv
  exact ctxVc_abelInverse_local hη hηδ he0
    (show v-t₀ ∈ Icc 0 η by constructor <;> linarith [hv.1,hv.2])

/-- Graph node CTX-VC#causality (SWEEP2 section 6):
the restricted solutions, outgoing radii and scalar correction traces agree,
and the actual source map Theta(G) is pinned to F on the old interval. The
only assumptions on G used here are its source pinning and its centre solution. -/
theorem ctxVc_causality {Λ t₀ η δ : ℝ} {F G φc : ℝ → ℝ} {X Y : Triple}
    (hΛ : Λ < 0) (hη : 0 < η) (hηδ : η ≤ δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+η)))
    (hpin : EqOn G F (Icc t₀ (t₀+η)))
    (hwidth : δ ≤ delta14 (bigM2 Λ (kappa2 t₀ η F+1)))
    (hX : X ∈ classUJ Λ F t₀ η) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hcone : ∀ v ∈ Icc t₀ (t₀+η),
      X.2.2 ((v-t₀)/2,(t₀+v)/2) = φc (coneRadius t₀ X v)) :
    EqOn (coneRadius t₀ Y) (coneRadius t₀ X) (Icc t₀ (t₀+η)) ∧
    EqOn (coneCorrection t₀ δ Y) (coneCorrection t₀ η X) (Icc t₀ (t₀+η)) ∧
    (EqOn Y.1 X.1 (deltaJ t₀ η) ∧ EqOn Y.2.1 X.2.1 (deltaJ t₀ η) ∧
      EqOn Y.2.2 X.2.2 (deltaJ t₀ η)) ∧
    EqOn (flatConeInverse t₀ δ
      (fun v => φc (coneRadius t₀ Y v)-coneCorrection t₀ δ Y v))
      F (Icc t₀ (t₀+η)) := by
  have hδ : 0 < δ := hη.trans_le hηδ
  have heq := ctxVc_restriction hΛ hη hηδ hF hpin hwidth hX hY
  have hp (v : ℝ) (hv : v ∈ Icc t₀ (t₀+η)) :=
    ctxVc_conePoint_mem hη.le hv
  have hbig (v : ℝ) (hv : v ∈ Icc t₀ (t₀+η)) :
      ((v-t₀)/2,(t₀+v)/2) ∈ deltaJ t₀ δ :=
    ctxVc_conePoint_mem hδ.le ⟨hv.1,hv.2.trans (by linarith)⟩
  have hr : EqOn (coneRadius t₀ Y) (coneRadius t₀ X) (Icc t₀ (t₀+η)) :=
    fun v hv => heq.1 (hp v hv)
  have hrepX := (ctxRepr hη hX).2.2
  have hrepY := (ctxRepr hδ hY).2.2
  have hA : ∀ v ∈ Icc t₀ (t₀+η), flatCone t₀ G v = flatCone t₀ F v := by
    intro v hv
    have h := flACm3_average_eq hpin (hp v hv)
    simpa only [flatThetaAverage, flatA_eq_theta, flatCone] using h.symm
  have hK : EqOn (coneCorrection t₀ δ Y) (coneCorrection t₀ η X) (Icc t₀ (t₀+η)) := by
    intro v hv
    have hx := hrepX (hp v hv)
    have hy := hrepY (hbig v hv)
    have he := heq.2.2 (hp v hv)
    have ha := hA v hv
    change flatA G ((t₀+v)/2) ((v-t₀)/2) =
      flatA F ((t₀+v)/2) ((v-t₀)/2) at ha
    change Y.2.2 _ = flatA G _ _ + coneCorrection t₀ δ Y v at hy
    change X.2.2 _ = flatA F _ _ + coneCorrection t₀ η X v at hx
    linarith
  have harg : EqOn (fun v => φc (coneRadius t₀ Y v)-coneCorrection t₀ δ Y v)
      (flatCone t₀ F) (Icc t₀ (t₀+η)) := by
    intro v hv
    change φc (coneRadius t₀ Y v)-coneCorrection t₀ δ Y v = flatCone t₀ F v
    rw [hr hv,hK hv]
    have hx := hrepX (hp v hv)
    have hc := hcone v hv
    change X.2.2 _ = flatCone t₀ F v + coneCorrection t₀ η X v at hx
    linarith
  have hFlat : ContDiffOn ℝ 1 (flatCone t₀ F) (Icc t₀ (t₀+η)) := by
    have hAreg := flACm3_contDiffOn hη hF
    have hm : MapsTo (fun v : ℝ => ((v-t₀)/2,(t₀+v)/2))
        (Icc t₀ (t₀+η)) (flatTriangle t₀ η) := fun v hv => hp v hv
    have hcomp := hAreg.comp (show ContDiffOn ℝ 2
      (fun v : ℝ => ((v-t₀)/2,(t₀+v)/2)) (Icc t₀ (t₀+η)) by fun_prop) hm
    exact hcomp.of_le (by norm_num)
  have hinv := (flAb_inversion_translated hη hFlat).2.2 F hF.continuousOn
    (fun _ _ => rfl)
  have hlocal := ctxVc_inverse_local hη hηδ harg
  exact ⟨hr,hK,heq,fun v hv => (hlocal hv).trans (hinv hv).symm⟩

end CriticalCollapse.C3xCont212
