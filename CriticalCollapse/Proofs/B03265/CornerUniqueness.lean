module

public import CriticalCollapse.Proofs.B03265.CornerInitialProfile
public import CriticalCollapse.Proofs.AxcC1F.Bounds

@[expose] public section
namespace CriticalCollapse.B03265
open Set AxcK3Verified AxcGeo2 AxcEU AxcLip

/-- The uniform mixed-source upper bound for the step-5 uniqueness size
in . A C² bound N controls
P,Q,r,omega, hence both evolution sources; the added 1 makes it positive. -/
noncomputable def cornerUniquenessSource (Λ N : ℝ) : ℝ :=
  1+N^2+|Λ| *Real.exp N*(1+N)

/-- The actual AXC analytic step-5 size used in. The
corner slopes are the source normalized 1/2; N is max(C2Q,KL2). The
edge interval is a separate cap. This size depends only on N and |Λ|. -/
noncomputable def cornerUniquenessSize (Λ N : ℝ) : ℝ :=
  AxcEU2.analyticCutoff (1/2) (1/2) (1+N) |Λ| (1+N)
    (cornerUniquenessSource Λ N)

/-- Graph node BNC09-03, uniqueness size positivity:
the chosen actual step-5 size is positive for every nonnegative norm bound. -/
theorem bnc0903_uniquenessSize_pos {Λ N : ℝ} (hΛ : Λ < 0) (hN : 0 ≤ N) :
    0 < cornerUniquenessSize Λ N := by
  apply AxcEU2.analyticCutoff_pos (by norm_num) (by norm_num) (by linarith)
    (abs_pos.mpr hΛ.ne) (by linarith)
  unfold cornerUniquenessSource
  positivity

/-- Graph node BNC09-03, norm-to-AXC source bounds: the actual C² norms bound P and both mixed
sources. No solution-dependent supremum enters the chosen constant. -/
theorem bnc0903_uniquenessSourceBounds {η Λ N : ℝ} (hη : 0 < η) (hN : 0 ≤ N)
    {r ω φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (quadrant η))
    (hω : ContDiffOn ℝ 2 ω (quadrant η))
    (hφ : ContDiffOn ℝ 2 φ (quadrant η))
    (nr : Inv.fieldCkNorm 2 (quadrant η) r ≤ N)
    (nw : Inv.fieldCkNorm 2 (quadrant η) ω ≤ N)
    (nf : Inv.fieldCkNorm 2 (quadrant η) φ ≤ N) :
    SourceBounds η Λ r ω φ (1+N) (cornerUniquenessSource Λ N) := by
  have hu := Bnc181.uniqueDiffOn_quadrant hη
  have hcl : quadrant η ⊆ closure (interior (quadrant η)) :=
    (Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      ⟨0,⟨le_rfl,hη.le⟩,η,⟨hη.le,le_rfl⟩,hη.ne⟩
      ⟨0,⟨le_rfl,hη.le⟩,η,⟨hη.le,le_rfl⟩,hη.ne⟩).2
  have hb {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (quadrant η))
      (hn : Inv.fieldCkNorm 2 (quadrant η) f ≤ N)
      (w : List Bool) (hw : w.length ≤ 2) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
      |GGGou2.wordPartial (quadrant η) w f z| ≤ N :=
    (bnc0903_word_le_ckNorm (isCompact_Icc.prod isCompact_Icc) hu hcl hf w hw hz).trans hn
  have hvalues (z : ℝ × ℝ) (hz : z ∈ quadrant η) :
      |r z| ≤ N ∧ |ω z| ≤ N ∧ |scalarP η φ z| ≤ N ∧ |scalarQ η φ z| ≤ N := by
    exact ⟨hb hr nr [] (by decide) hz,hb hω nw [] (by decide) hz,
      by simpa [scalarP,GGGou2.wordPartial] using hb hφ nf [true] (by decide) hz,
      hb hφ nf [false] (by decide) hz⟩
  have hG : 0 ≤ |Λ| *Real.exp N := by positivity
  have hGN : 0 ≤ |Λ| *Real.exp N*N := mul_nonneg hG hN
  refine ⟨fun z hz => (hvalues z hz).2.2.1.trans (by linarith),?_,?_⟩
  · intro z hz
    obtain ⟨hrz,hwz,hpz,hqz⟩ := hvalues z hz
    have he : Real.exp (ω z) ≤ Real.exp N := Real.exp_le_exp.mpr ((le_abs_self _).trans hwz)
    have H := mul_le_mul he hrz (abs_nonneg _) (Real.exp_pos N).le
    unfold radiusSource cornerUniquenessSource
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |Λ| /2),
      abs_of_pos (Real.exp_pos _)]
    have H' := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ |Λ| /2)
    nlinarith [sq_nonneg N]
  · intro z hz
    obtain ⟨hrz,hwz,hpz,hqz⟩ := hvalues z hz
    have he : Real.exp (ω z) ≤ Real.exp N := Real.exp_le_exp.mpr ((le_abs_self _).trans hwz)
    have H := mul_le_mul hpz hqz (abs_nonneg _) hN
    have H' := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ |Λ| /2)
    unfold omegaSource cornerUniquenessSource
    calc
      |scalarP η φ z*scalarQ η φ z+|Λ| /2*Real.exp (ω z)| ≤
          |scalarP η φ z| *|scalarQ η φ z|+|Λ| /2*Real.exp (ω z) := by
            simpa only [abs_mul,abs_of_nonneg (by positivity : 0 ≤ |Λ| /2),
              abs_of_pos (Real.exp_pos _)] using abs_add_le
                (scalarP η φ z*scalarQ η φ z) (|Λ| /2*Real.exp (ω z))
      _ ≤ 1+N^2+|Λ| *Real.exp N*(1+N) := by nlinarith

/-- Graph node BNC09-03, actual uniform step-5 uniqueness ( and its graph NOTE): two C¹-class solutions with the stated C²
upper bound agree below the chosen cutoff. The bound is chosen before
both solutions; neither partner is required to be regular at the centre. -/
theorem bnc0903_uniqueness {η ηbar ηe Λ N E : ℝ} {e : Edges}
    (hN : 0 ≤ N) (he : HasEdgeData e ηe (1/2) (1/2) E)
    (hE : E ≤ 1+N) (X Y : C1Class ηbar Λ) (hdom : ηbar ≤ ηe)
    (hXE : HasIFEdges ηbar e X.r X.ω X.φ) (hYE : HasIFEdges ηbar e Y.r Y.ω Y.φ)
    (hφE : ∀ y ∈ Icc 0 ηbar, X.φ (0,y)=Y.φ (0,y))
    (hrX : ContDiffOn ℝ 2 X.r (quadrant ηbar))
    (hwX : ContDiffOn ℝ 2 X.ω (quadrant ηbar))
    (hfX : ContDiffOn ℝ 2 X.φ (quadrant ηbar))
    (hrY : ContDiffOn ℝ 2 Y.r (quadrant ηbar))
    (hwY : ContDiffOn ℝ 2 Y.ω (quadrant ηbar))
    (hfY : ContDiffOn ℝ 2 Y.φ (quadrant ηbar))
    (nrX : Inv.fieldCkNorm 2 (quadrant ηbar) X.r ≤ N)
    (nwX : Inv.fieldCkNorm 2 (quadrant ηbar) X.ω ≤ N)
    (nfX : Inv.fieldCkNorm 2 (quadrant ηbar) X.φ ≤ N)
    (nrY : Inv.fieldCkNorm 2 (quadrant ηbar) Y.r ≤ N)
    (nwY : Inv.fieldCkNorm 2 (quadrant ηbar) Y.ω ≤ N)
    (nfY : Inv.fieldCkNorm 2 (quadrant ηbar) Y.φ ≤ N)
    (hη : 0 < η) (hs : η ≤ min ηbar (cornerUniquenessSize Λ N)) :
    EqOn X.r Y.r (quadrant η) ∧ EqOn X.ω Y.ω (quadrant η) ∧ EqOn X.φ Y.φ (quadrant η) := by
  have hE0 : 0 < E := by linarith [he.bound_one]
  have hG : 0 < cornerUniquenessSource Λ N := by unfold cornerUniquenessSource; positivity
  have hmono := AxcEU2.analyticCutoff_antitone (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<1/2) (abs_pos.mpr X.lambda_neg.ne) hE0
    (by linarith : 0<1+N) hG hE le_rfl le_rfl
  apply AxcU3.gtAxcUniqueness_c1_scoped he X Y hdom hE hXE hYE
    (bnc0903_uniquenessSourceBounds X.eta_pos hN hrX hwX hfX nrX nwX nfX)
    (bnc0903_uniquenessSourceBounds Y.eta_pos hN hrY hwY hfY nrY nwY nfY) hφE hη
  exact le_min (hs.trans (min_le_left _ _)) ((hs.trans (min_le_right _ _)).trans hmono)

end CriticalCollapse.B03265
