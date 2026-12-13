module

public import CriticalCollapse.Proofs.Gt18U.LocalClosure

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set DoubleNull Gt18U Gt18p

/-- and L.1214: the maximum of all within-domain
coordinate jets through order two; used only to derive compact C² bounds. -/
noncomputable def localJetSize (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  max |f p| (max |partialU D f p| (max |partialV D f p|
    (max |partialU D (partialU D f) p| (max |partialU D (partialV D f) p|
      (max |partialV D (partialU D f) p| |partialV D (partialV D f) p|)))))

/-- Graph node GT-19#continuation-sup:
the coordinate C² jet size is continuous under exactly within-domain C² regularity. -/
theorem gt19_jetSize_continuous {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (hD : UniqueDiffOn ℝ D) : ContinuousOn (localJetSize D f) D := by
  have hu : ContDiffOn ℝ 1 (partialU D f) D := contDiffOn_partialU hf hD
  have hv : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_partialV hf hD
  exact hf.continuousOn.abs.sup (hu.continuousOn.abs.sup
    (hv.continuousOn.abs.sup (((contDiffOn_partialU (n := 0) hu hD).continuousOn.abs).sup
      (((contDiffOn_partialU (n := 0) hv hD).continuousOn.abs).sup
        (((contDiffOn_partialV (n := 0) hu hD).continuousOn.abs).sup
          (contDiffOn_partialV (n := 0) hv hD).continuousOn.abs)))))

/-- Graph node GT-19#continuation-sup:
a compact C² field has a positive common bound on all seven coordinate jets. -/
theorem gt19_compact_c2Bound {D : Set (ℝ × ℝ)} (hcomp : IsCompact D)
    (hD : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) :
    ∃ K > 0, C2Bound D K f := by
  obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuousOn (gt19_jetSize_continuous hf hD)
  have hK : 0 < |M|+1 := by positivity
  refine ⟨|M|+1,hK,?_⟩
  have hb : ∀ p ∈ D, localJetSize D f p ≤ |M|+1 := by
    intro p hp
    exact (le_abs_self _).trans ((hM p hp).trans (by linarith [le_abs_self M]))
  have hparts : ∀ p ∈ D, |f p| ≤ |M|+1 ∧ |partialU D f p| ≤ |M|+1 ∧
      |partialV D f p| ≤ |M|+1 ∧ |partialU D (partialU D f) p| ≤ |M|+1 ∧
      |partialU D (partialV D f) p| ≤ |M|+1 ∧ |partialV D (partialU D f) p| ≤ |M|+1 ∧
      |partialV D (partialV D f) p| ≤ |M|+1 := by
    intro p hp
    simpa only [localJetSize,max_le_iff] using hb p hp
  exact ⟨fun p hp => (hparts p hp).1,fun p hp => (hparts p hp).2.1,
    fun p hp => (hparts p hp).2.2.1,fun p hp => (hparts p hp).2.2.2.1,
    fun p hp => (hparts p hp).2.2.2.2.1,fun p hp => (hparts p hp).2.2.2.2.2.1,
    fun p hp => (hparts p hp).2.2.2.2.2.2⟩

/-- Graph node GT-19#continuation-sup:
enlarging a jet bound does not add regularity assumptions. -/
theorem gt19_c2Bound_mono {D : Set (ℝ × ℝ)} {K L : ℝ} {f : ℝ × ℝ → ℝ}
    (h : C2Bound D K f) (hKL : K ≤ L) : C2Bound D L f :=
  ⟨fun p hp => (h.value p hp).trans hKL,fun p hp => (h.du p hp).trans hKL,
    fun p hp => (h.dv p hp).trans hKL,fun p hp => (h.duu p hp).trans hKL,
    fun p hp => (h.duv p hp).trans hKL,fun p hp => (h.dvu p hp).trans hKL,
    fun p hp => (h.dvv p hp).trans hKL⟩

/-- Graph node GT-19#continuation-sup (GT-18p L.1210–1219): the source comparison alone gives a positive local
uniqueness width; all finite C² bounds required by GT-18p are derived by compactness. -/
theorem gt19_source_localUniqueness {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : Gt18Fix.SourceComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ a > 0, a ≤ d ∧ EqOn r₁ r₂ (CentreExt.centreTriangle 0 a) ∧
      EqOn Ω₁ Ω₂ (CentreExt.centreTriangle 0 a) ∧ EqOn φ₁ φ₂ (CentreExt.centreTriangle 0 a) := by
  have hcomp := isCompact_centreTriangle d
  have hD := CentreExt.uniqueDiffOn_centreTriangle hd
  obtain ⟨K₁,hK₁,B₁⟩ := gt19_compact_c2Bound hcomp hD H.left.2.2.1
  obtain ⟨K₂,hK₂,B₂⟩ := gt19_compact_c2Bound hcomp hD H.right.2.2.1
  obtain ⟨K₃,hK₃,B₃⟩ := gt19_compact_c2Bound hcomp hD (H.left.2.2.2.1.of_le (by norm_num))
  obtain ⟨K₄,hK₄,B₄⟩ := gt19_compact_c2Bound hcomp hD (H.right.2.2.2.1.of_le (by norm_num))
  obtain ⟨K₅,hK₅,B₅⟩ := gt19_compact_c2Bound hcomp hD H.left.2.2.2.2.1
  obtain ⟨K₆,hK₆,B₆⟩ := gt19_compact_c2Bound hcomp hD H.right.2.2.2.2.1
  let K := K₁+K₂+K₃+K₄+K₅+K₆
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨c₀,hc,U,hU,hΓ,hrad⟩ := H.radial_positive_near_centre
  have hb : BoundedComparison Λ d K c₀ Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ :=
    ⟨H,gt19_c2Bound_mono B₁ (by dsimp [K]; linarith),
      gt19_c2Bound_mono B₂ (by dsimp [K]; linarith),
      gt19_c2Bound_mono B₃ (by dsimp [K]; linarith),
      gt19_c2Bound_mono B₄ (by dsimp [K]; linarith),
      gt19_c2Bound_mono B₅ (by dsimp [K]; linarith),
      gt19_c2Bound_mono B₆ (by dsimp [K]; linarith),⟨U,hU,hΓ,hrad⟩⟩
  obtain ⟨δ,hδ,huniq⟩ := Gt18U.gt18p_localUniqueness K hK c₀ hc
  let a := min d δ
  have ha : 0 < a := lt_min hd hδ
  obtain ⟨hr,hΩ,hφ⟩ := huniq Λ d hd Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ hb a ha le_rfl
  exact ⟨a,ha,min_le_left _ _,hr,hΩ,hφ⟩

/-- Graph node GT-19#continuation-sup:
two C² regular-centre solutions with the same cone traces agree on a positive
triangle. The fixed radial lower bound in the GT-18p interface is derived from
centre positivity and continuity after shrinking, rather than added as a premise. -/
theorem gt19_centre_localUniqueness {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ a > 0, a ≤ d ∧ EqOn r₁ r₂ (CentreExt.centreTriangle 0 a) ∧
      EqOn Ω₁ Ω₂ (CentreExt.centreTriangle 0 a) ∧ EqOn φ₁ φ₂ (CentreExt.centreTriangle 0 a) := by
  let D := CentreExt.centreTriangle 0 d
  have h0 : ((0:ℝ),(0:ℝ)) ∈ D := ⟨le_rfl,le_rfl,hd.le⟩
  have hpos₁ : 0 < partialRho D r₁ (0,0) := by
    obtain ⟨a,ha,hU,hV,hΩ,hρ,hpos⟩ := (BPIds2.gt04_regularCentre_first H.regular_left h0).1
    exact hpos
  have hpos₂ : 0 < partialRho D r₂ (0,0) := by
    obtain ⟨a,ha,hU,hV,hΩ,hρ,hpos⟩ := (BPIds2.gt04_regularCentre_first H.regular_right h0).1
    exact hpos
  let c₀ := min (partialRho D r₁ (0,0)) (partialRho D r₂ (0,0))/2
  have hc : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₁ : c₀ < partialRho D r₁ (0,0) := by
    dsimp [c₀]; linarith [min_le_left (partialRho D r₁ (0,0)) (partialRho D r₂ (0,0))]
  have hc₂ : c₀ < partialRho D r₂ (0,0) := by
    dsimp [c₀]; linarith [min_le_right (partialRho D r₁ (0,0)) (partialRho D r₂ (0,0))]
  have hradCont {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r D) :
      ContinuousOn (partialRho D r) D :=
    (contDiffOn_partialV (n := 1) hr H.left.2.1).continuousOn.sub
      (contDiffOn_partialU (n := 1) hr H.left.2.1).continuousOn
  have hcont₁ := hradCont (H.left.2.2.2.1.of_le (by norm_num))
  have hcont₂ := hradCont (H.right.2.2.2.1.of_le (by norm_num))
  have hev := ((hcont₁ (0,0) h0).eventually_const_lt hc₁).and
    ((hcont₂ (0,0) h0).eventually_const_lt hc₂)
  obtain ⟨ε,hε,hεv⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let w := min d (ε/2)
  have hw : 0 < w := lt_min hd (by positivity)
  have hwd : w ≤ d := min_le_left _ _
  have hwε : w < ε := (min_le_right _ _).trans_lt (by linarith)
  let Q := CentreExt.centreTriangle 0 w
  have hsub : Q ⊆ D := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hwd⟩
  have hbound : ∀ p ∈ Q, c₀ ≤ partialRho D r₁ p ∧ c₀ ≤ partialRho D r₂ p := by
    intro p hp
    have he := hεv (show p ∈ Metric.ball (0,0) ε ∩ D from ⟨?_,hsub hp⟩)
    · exact ⟨he.1.le,he.2.le⟩
    · rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
        abs_of_nonneg hp.1,abs_of_nonneg (hp.1.trans hp.2.1)]
      exact max_lt ((hp.2.1.trans hp.2.2).trans_lt hwε) (hp.2.2.trans_lt hwε)
  have Hq := H.restrict hw hwd
  have hQ := CentreExt.uniqueDiffOn_centreTriangle hw
  have hρeq {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r D) {p : ℝ × ℝ} (hp : p ∈ Q) :
      partialRho Q r p=partialRho D r p := by
    have hdif := hr.differentiableOn two_ne_zero p (hsub hp)
    exact congrArg₂ (·-·) (Model2.partialV_subset hsub hQ hp hdif)
      (Model2.partialU_subset hsub hQ hp hdif)
  have hrad : ∀ p ∈ Q, c₀ ≤ partialRho Q r₁ p ∧ c₀ ≤ partialRho Q r₂ p := by
    intro p hp
    rw [hρeq (H.left.2.2.2.1.of_le (by norm_num)) hp,
      hρeq (H.right.2.2.2.1.of_le (by norm_num)) hp]
    exact hbound p hp
  have HS : Gt18Fix.SourceComparison Λ w Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ :=
    ⟨Hq.left,Hq.right,Hq.regular_left,Hq.regular_right,Hq.same_radius,Hq.same_logLapse,Hq.same_scalar,
      ⟨c₀,hc,univ,isOpen_univ,fun _ _ => mem_univ _,fun p hp => hrad p hp.1⟩⟩
  obtain ⟨a,ha,haw,hr,hΩ,hφ⟩ := gt19_source_localUniqueness hw HS
  exact ⟨a,ha,haw.trans hwd,hr,hΩ,hφ⟩

end CriticalCollapse.GtMisc
