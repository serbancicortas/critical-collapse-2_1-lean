module

public import CriticalCollapse.Proofs.Rii153.XiUniqueness

@[expose] public section

namespace CriticalCollapse.Rii153

open Set Filter Topology

/-- Graph node RII-GA (source L.1220–1222, L.1336–1357): a source
Region II with a C¹ matching curve has unique within-domain derivatives
and every point is approached from the interior. The facts are proved
by the landed closed-strip parametrization, including the initial corner. -/
theorem regionII_calculus {a : ℝ} {vC : ℝ → ℝ}
    (hvc : Continuous vC) (hvc1 : ContDiffOn ℝ 1 vC (Iio 0))
    (hmono : MonotoneOn vC (Iio 0)) :
    UniqueDiffOn ℝ (XiOde.regionII a vC) ∧
      XiOde.regionII a vC ⊆ closure (interior (XiOde.regionII a vC)) := by
  have hlocal : ∀ p ∈ XiOde.regionII a vC,
      UniqueDiffWithinAt ℝ (XiOde.regionII a vC) p ∧
        p ∈ closure (interior (XiOde.regionII a vC)) := by
    intro p hp
    let top := p.2/2
    have hvtop : p.2 < top := by dsimp [top]; linarith [hp.2.2]
    have htop : top < 0 := by dsimp [top]; linarith [hp.2.2]
    have hn0 : ∀ᶠ t in 𝓝 p.1, t < 0 := Iio_mem_nhds hp.1.2
    have hn : ∀ᶠ t in 𝓝 p.1, t < 0 ∧ vC t < top :=
      hn0.and
        (hvc.continuousAt.eventually (Iio_mem_nhds (hp.2.1.trans_lt hvtop)))
    obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hn
    let b := p.1+r/2
    have hpb : p.1 < b := by dsimp [b]; linarith
    have hbb : b ∈ Metric.ball p.1 r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      dsimp [b]
      constructor <;> linarith
    have hb : b < 0 := (hball b hbb).1
    have hbt : vC b < top := (hball b hbb).2
    have hab : a < b := hp.1.1.trans_lt hpb
    have hI0 : Icc a b ⊆ Iio (0 : ℝ) := fun t ht => ht.2.trans_lt hb
    have hwidth : ∀ t ∈ Icc a b, vC t < top :=
      fun t ht => (hmono (hI0 ht) hb ht.2).trans_lt hbt
    let E := XiOde.curvedStrip a b top vC
    have hsub : E ⊆ XiOde.regionII a vC := fun q hq =>
      ⟨⟨hq.1.1,hq.1.2.trans_lt hb⟩,⟨hq.2.1,hq.2.2.trans_lt htop⟩⟩
    have hE : UniqueDiffOn ℝ E := XiOde.uniqueDiffOn_curvedStrip hab hwidth
      (fun t ht => (((hvc1.mono hI0).differentiableOn (by norm_num)) t ht).hasDerivWithinAt)
    have hpE : p ∈ E := ⟨⟨hp.1.1,hpb.le⟩,⟨hp.2.1,hvtop.le⟩⟩
    refine ⟨(hE p hpE).mono hsub,?_⟩
    let R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1
    let R0 : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo (0 : ℝ) 1
    have hcl : R ⊆ closure R0 := by
      simp only [R,R0,closure_prod_eq,closure_Ioo hab.ne,
        closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact Subset.rfl
    have hP : Continuous (XiOde.stripParam top vC) :=
      continuous_fst.prodMk ((hvc.comp continuous_fst).add
        ((continuous_const.sub (hvc.comp continuous_fst)).mul continuous_snd))
    let O : Set (ℝ × ℝ) := {q | a < q.1 ∧ q.1 < 0 ∧ vC q.1 < q.2 ∧ q.2 < 0}
    have ho : IsOpen O :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt (hvc.comp continuous_fst) continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)))
    have hOsub : O ⊆ XiOde.regionII a vC :=
      fun q hq => ⟨⟨hq.1.le,hq.2.1⟩,hq.2.2.1.le,hq.2.2.2⟩
    have hmaps : XiOde.stripParam top vC '' R0 ⊆ interior (XiOde.regionII a vC) := by
      rintro q ⟨s,hs,rfl⟩
      apply interior_maximal hOsub ho
      change a < s.1 ∧ s.1 < 0 ∧ vC s.1 < vC s.1+(top-vC s.1)*s.2 ∧
        vC s.1+(top-vC s.1)*s.2 < 0
      have hw := hwidth s.1 ⟨hs.1.1.le,hs.1.2.le⟩
      refine ⟨hs.1.1,hs.1.2.trans hb,?_,?_⟩ <;> nlinarith [hs.2.1,hs.2.2]
    have hpimage : p ∈ XiOde.stripParam top vC '' R := by
      rw [XiOde.stripParam_image hwidth]
      exact hpE
    obtain ⟨s,hs,hsP⟩ := hpimage
    apply closure_mono hmaps
    rw [← hsP]
    exact image_closure_subset_closure_image hP (mem_image_of_mem _ (hcl hs))
  exact ⟨fun p hp => (hlocal p hp).1, fun p hp => (hlocal p hp).2⟩

/-- Graph node RII-GA (source L.1301, L.1336–1357): the actual source
matching curve meets the preceding geometric hypotheses, without any
extra premise on a solution or on its derivatives. -/
theorem sourceRegionII_calculus (a Λ c : ℝ) (hΛ : Λ < 0) :
    UniqueDiffOn ℝ (XiOde.regionII a (XiOde.paperCurve Λ c)) ∧
      XiOde.regionII a (XiOde.paperCurve Λ c) ⊆
        closure (interior (XiOde.regionII a (XiOde.paperCurve Λ c))) := by
  have hc : Continuous (XiOde.paperCurve Λ c) :=
    continuous_const.mul ((Real.continuous_rpow_const (by positivity : 0 ≤ c ^ 2 + 2)).comp continuous_id.neg)
  exact regionII_calculus hc (XiOde.sourceCurve_C1 _ _)
    (XiOde.sourceCurve_monotone (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)))

end CriticalCollapse.Rii153
