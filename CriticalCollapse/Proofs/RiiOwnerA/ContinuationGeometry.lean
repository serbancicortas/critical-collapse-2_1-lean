module

public import CriticalCollapse.Proofs.Phia285.TraceExport
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set

/-- Graph node RII-BC (RII-MAIN-GAPS §6.1): uniformly below a parameter-only
cutoff, the union of the two source regions is precisely the centre triangle. -/
theorem riiBc_domain (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0,
      regionI c Λ uIn ∪ regionII c Λ uIn =
        {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0} := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let K : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hK : 0 < K := by dsimp [K]; have hL := abs_pos.mpr hΛ.ne; positivity
  refine ⟨Riabc272.bootstrapThreshold Λ q K, Riabc272.riaBc_threshold_positive hΛ hqlo hqhi hK, ?_⟩
  intro c hc uIn huIn
  have hKeq : Riid288.curveK c Λ = K := by unfold Riid288.curveK zC K; rw [hc]
  have hu : uIn ∈ Ico (-Riabc272.bootstrapThreshold Λ (c ^ 2) (Riid288.curveK c Λ)) 0 := by
    simpa only [hc, hKeq] using huIn
  have hcurve (u : ℝ) (hu' : u ∈ Ico uIn 0) : u < vCurve c Λ u ∧ vCurve c Λ u < 0 := by
    have hpC : (u, vCurve c Λ u) ∈ curveC c Λ uIn := Riid288.mem_curveC_iff_vCurve.mpr ⟨hu', rfl⟩
    have H := Riid288.curveC_mem_regionI hΛ (by rw [hc]; exact hqlo) (by rw [hc]; exact hqhi) hu
      hpC
    exact ⟨H.2.2.2.2.1, H.2.2.2.2.2.1⟩
  ext p
  constructor
  · rintro (hp | hp)
    · have hpv : p.2 ≤ vCurve c Λ p.1 := hp.2.2.2
      exact ⟨hp.1, hp.2.2.1, hpv.trans_lt (hcurve p.1 ⟨hp.1, hp.2.1⟩).2⟩
    · have hpv : vCurve c Λ p.1 ≤ p.2 := hp.2.2.1
      exact ⟨hp.1, (hcurve p.1 ⟨hp.1, hp.2.1⟩).1.le.trans hpv, hp.2.2.2⟩
  · intro hp
    rcases le_total p.2 (vCurve c Λ p.1) with hv | hv
    · exact Or.inl ⟨hp.1, hp.2.1.trans_lt hp.2.2, hp.2.1, hv⟩
    · exact Or.inr ⟨hp.1, hp.2.1.trans_lt hp.2.2, hv, hp.2.2⟩

/-- Graph node RII-BC (RII-MAIN-GAPS §6.1): each closed centre cutoff is
compact; its backward centre triangles stay inside that same cutoff. -/
theorem riiBc_cut_compact (uIn s : ℝ) :
    IsCompact {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s} ∧
    ∀ p : ℝ × ℝ, uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s →
      ∀ q : ℝ × ℝ, p.1 ≤ q.1 → q.1 ≤ q.2 → q.2 ≤ p.2 →
        uIn ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ s := by
  constructor
  · have hc : IsClosed {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s} :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
    exact ((isCompact_Icc : IsCompact (Icc uIn s)).prod isCompact_Icc).of_isClosed_subset hc
      (fun p hp => ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩)
  · intro p hp q h1 h2 h3
    exact ⟨hp.1.trans h1, h2, h3.trans hp.2.2⟩

/-- Graph nodes RII-BC and RII-SM (RII-MAIN-GAPS §6.1, §6.4–6.5):
the source cutoff range [u_in/2,0) exhausts the centre triangle through relative
neighbourhoods, so no higher-order quantitative threshold is required for gluing. -/
theorem riiBc_cut_exhausts {uIn : ℝ} (huIn : uIn < 0) {p : ℝ × ℝ}
    (hp : uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0) :
    ∃ s ∈ Ico (uIn / 2) 0, p.2 < s ∧
      p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ s} := by
  refine ⟨max (uIn / 2) (p.2 / 2), ⟨le_max_left _ _, max_lt (by linarith) (by linarith [hp.2.2])⟩,
    ?_, hp.1, hp.2.1, ?_⟩
  · exact (by linarith [hp.2.2] : p.2 < p.2 / 2).trans_le (le_max_right _ _)
  · exact (by linarith [hp.2.2] : p.2 ≤ p.2 / 2).trans (le_max_right _ _)

end CriticalCollapse.RiiOwnerA
