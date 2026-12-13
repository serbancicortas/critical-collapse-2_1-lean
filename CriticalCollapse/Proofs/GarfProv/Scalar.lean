module

public import CriticalCollapse.Proofs.GarfProv.Energy

@[expose] public section

namespace CriticalCollapse.GarfProv

open Set GarfExact DoubleNull

/-- Graph node P:garfinkle-approximation-proposition#uniqueness-in-center-gauge
(GARFUNIQ-CLOSE L127-L178): the homogeneous reduced scalar equation with zero
centre value and separate first jets has only the zero C2 solution on D0. -/
theorem scalar_zero {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w D0)
    (heq : ∀ p ∈ D0, (p.2-p.1) * partialU D0 (partialV D0 w) p =
      (partialV D0 w p - partialU D0 w p) / 2)
    (hc : ∀ t : ℝ, t < 0 → w (t,t) = 0 ∧
      partialU D0 w (t,t) = 0 ∧ partialV D0 w (t,t) = 0) :
    EqOn w (fun _ => 0) D0 := by
  have hP : ContDiffOn ℝ 1 (partialV D0 w) D0 :=
    contDiffOn_partialV (n := 1) hw garfExact_uniqueDiff
  have hQ : ContDiffOn ℝ 1 (partialU D0 w) D0 :=
    contDiffOn_partialU (n := 1) hw garfExact_uniqueDiff
  have hVzero : EqOn (partialV D0 w) (fun _ => 0) D0 := by
    apply outgoing_zero_of_energy hP hQ
      (fun t ht => (hc t ht).2.2) (fun t ht => (hc t ht).2.1)
    intro p hp
    rw [partialU_sq (garfExact_uniqueDiff p hp) (hP.differentiableOn (by norm_num) p hp),
      partialV_sq (garfExact_uniqueDiff p hp) (hQ.differentiableOn (by norm_num) p hp)]
    by_cases he : p.1 = p.2
    · have ep : p = (p.2,p.2) := Prod.ext he rfl
      rw [ep, (hc p.2 hp.2).2.1, (hc p.2 hp.2).2.2]
      simp only [mul_zero, zero_mul, le_refl]
    · have hlt : p.1 < p.2 := lt_of_le_of_ne hp.1 he
      have ho : IsOpen {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < 0} :=
        (isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
      have hi : p ∈ interior D0 := mem_interior_iff_mem_nhds.2
        (Filter.mem_of_superset (ho.mem_nhds ⟨hlt,hp.2⟩) (fun _ hq => ⟨hq.1.le,hq.2⟩))
      rw [← partialU_partialV_comm hw garfExact_uniqueDiff hp (subset_closure hi)]
      have hE := heq p hp
      have hnn : 0 ≤ (p.2-p.1) * (partialU D0 (partialV D0 w) p)^2 :=
        mul_nonneg (sub_nonneg.mpr hp.1) (sq_nonneg _)
      have hm := congrArg (fun x : ℝ => x * partialU D0 (partialV D0 w) p) hE
      nlinarith [hm]
  intro p hp
  have hm : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ D0 :=
    fun t ht => ⟨ht.1, ht.2.trans_lt hp.2⟩
  have hcont := hw.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hm
  have hd : ∀ t ∈ Ioo p.1 p.2, HasDerivAt (fun s => w (p.1,s)) 0 t := by
    intro t ht
    have hpt := hm t ⟨ht.1.le,ht.2.le⟩
    have hh := LocPos.hasDerivWithinAt_sliceV
      (hw.differentiableOn (by norm_num) (p.1,t) hpt) hm
    rw [hVzero hpt] at hh
    exact hh.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hz := GarfR.rGarFormula_sliceConstant hp.1 hcont hd
  change w p = w (p.1,p.1) at hz
  exact hz.trans (hc p.1 (hp.1.trans_lt hp.2)).1

end CriticalCollapse.GarfProv
