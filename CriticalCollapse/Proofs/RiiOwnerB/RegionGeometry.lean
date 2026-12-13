module

public import CriticalCollapse.Proofs.Rii283.ChartWave
public import CriticalCollapse.Proofs.SmallB151.RegionIIInst

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph nodes RII-C0B, RII-DUPHI and the Region II pointwise transport nodes
(arXiv v1 L.1743–1804): identify the frozen chart region with the landed source
calculus carrier, rather than postulating domain regularity. -/
theorem regionIIV_eq_source {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    regionIIV n c Λ uIn = Rii153.sourceRegionIIV n c Λ uIn := by
  have hc0 : 0 < c ^ 2 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hc]
    exact div_pos (by linarith) (by positivity)
  have hvc : Rii153.sourceVC n c Λ = fun u => coordV n (vCurve c Λ u) := by
    funext u
    simp only [Rii153.sourceVC, coordV, Riid288.vCurve_eq hc0,
      RiiX2.curveK, Riid288.curveK, zC, neg_mul]
  ext p
  rw [SmallB151.regionIIV_iff (by omega)]
  simp only [Rii153.sourceRegionIIV, XiOde.regionII, mem_ofPred_eq, mem_Ico, hvc]
  tauto

/-- Graph nodes RII-DUPHI and P:main-proposition-region-ii#dV2-phi
(RII-MAIN-GAPS (5.1), arXiv v1 L.1794–1797): every frozen chart point is a
limit of interior points, so the within-domain mixed partials commute at all edges. -/
theorem regionIIV_calculus {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) :
    UniqueDiffOn ℝ (regionIIV n c Λ uIn) ∧
      regionIIV n c Λ uIn ⊆ closure (interior (regionIIV n c Λ uIn)) := by
  rw [regionIIV_eq_source hn hc]
  exact ⟨(Rii153.sourceRegionIIV_calculus hn hc hΛ).1,
    (Rii153.sourceRegionIIV_calculus hn hc hΛ).2.1⟩

/-- Graph nodes RII-DUPHI and P:main-proposition-region-ii#lapse-first-derivative-u
(arXiv v1 L.1747, L.1703–1705): the full vertical segment from the matching curve
is contained in the frozen Region II chart, including collapsed segments. -/
theorem regionIIV_vertical {n : ℕ} (hn : 1 ≤ n) {c Λ uIn u V : ℝ}
    (hp : (u, V) ∈ regionIIV n c Λ uIn) :
    coordV n (vCurve c Λ u) ≤ V ∧
      ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V, (u, W) ∈ regionIIV n c Λ uIn := by
  have h := (SmallB151.regionIIV_iff hn c Λ uIn (u, V)).1 hp
  refine ⟨h.2.2.1, ?_⟩
  intro W hW
  exact (SmallB151.regionIIV_iff hn c Λ uIn (u, W)).2
    ⟨h.1, h.2.1, hW.1, hW.2.trans_lt h.2.2.2⟩

/-- Graph nodes RII-DVPHI-B, P:main-proposition-region-ii#dV-phi-first-derivatives,
#lapse-first-derivative-V and #dV2-phi (arXiv v1 L.1755, L.1712, L.1737):
the full horizontal matching-curve segment lies in the frozen chart domain.
All endpoint inequalities are proved from the canonical source curve. -/
theorem regionIIV_horizontal {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn) :
    u ≤ uCurve c Λ (-|V| ^ (2 * n)) ∧
      ∀ t ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n))), (t, V) ∈ regionIIV n c Λ uIn := by
  have hn1 : 1 ≤ n := by omega
  have h := (SmallB151.regionIIV_iff hn1 c Λ uIn (u, V)).1 hp
  have hc0 : c ^ 2 ≠ 0 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hc]
    exact (div_pos (by linarith) (by positivity)).ne'
  obtain ⟨K, hK, hKeq⟩ := SmallB151.VC_eq_neg n hn1 c hc Λ hΛ
  have hβ := SmallB151.two_sub_alphaC_mem n hn c hc
  let VC : ℝ → ℝ := fun x => coordV n (vCurve c Λ x)
  have hVC : VC = fun x => -(K * |x| ^ (2 - alphaC c)) := funext hKeq
  have hmono : StrictMonoOn VC (Iic 0) := by
    rw [hVC]
    exact SmallB151.strictMonoOn_negPow hK hβ.1
  let a := uCurve c Λ (-|V| ^ (2 * n))
  have ha : a < 0 := SmallB151.uCurve_neg hΛ.ne
    (neg_neg_of_pos (pow_pos (abs_pos.mpr h.2.2.2.ne) _)).ne
  have hca : VC a = V := SmallB151.VC_uC n hn1 hc0 hΛ.ne h.2.2.2.le
  have hua : u ≤ a := (hmono.le_iff_le h.2.1.le ha.le).1 (by
    change VC u ≤ VC a
    rw [hca]
    exact h.2.2.1)
  refine ⟨hua, ?_⟩
  intro t ht
  apply (SmallB151.regionIIV_iff hn1 c Λ uIn (t, V)).2
  refine ⟨h.1.trans ht.1, ht.2.trans_lt ha, ?_, h.2.2.2⟩
  change VC t ≤ V
  rw [← hca]
  exact hmono.monotoneOn (ht.2.trans ha.le) ha.le ht.2

end CriticalCollapse.RiiOwnerB
