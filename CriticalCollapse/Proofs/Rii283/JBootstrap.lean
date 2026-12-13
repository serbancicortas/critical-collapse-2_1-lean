module

public import CriticalCollapse.Proofs.Rii283.XiExports
public import CriticalCollapse.Proofs.Rii283.JIntegral

@[expose] public section

namespace CriticalCollapse.Rii283.Xi

open Set MeasureTheory Riixi300

/-- Graph node P:bound-on-j-lemma (arXiv v1 L.1654–1655): integration of the exact I
bound on each complete horizontal source segment yields the literal double-integral
majorant for J, including collapsed segments. The unproved bulk-phi-product step is
not assumed closed by this intermediate. -/
lemma boundOnJ_bootstrap_majorant {c Λ uIn uTilde vTilde α CI : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0) (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    (hα : α < 2) (hCI : 0 ≤ CI) {I f : ℝ × ℝ → ℝ}
    (hI : ContinuousOn I (regionIIBootXi c Λ uIn uTilde vTilde))
    (hf : ContinuousOn f (regionIIBootXi c Λ uIn uTilde vTilde))
    (hbound : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      |I p| ≤ CI * (|p.1| ^ (1 - α) + ∫ v' in vCurve c Λ p.1..p.2, f (p.1, v')))
    {p : ℝ × ℝ} (hp : p ∈ regionIIBootXi c Λ uIn uTilde vTilde) :
    |∫ t in uCurve c Λ p.2..p.1, -I (t, p.2)| ≤
      CI * (|p.1| ^ (2 - α) / (2 - α) +
        ∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2, f (t, v')) := by
  have hv : p.2 < 0 := hp.1.2.2.2
  have hb : uCurve c Λ p.2 < 0 := xi_uCurve_neg_of_neg hc hΛ hv
  have hub : p.1 ≤ uCurve c Λ p.2 :=
    (xi_vCurve_le_iff_le_uCurve hc hΛ hp.1.2.1 hv).1 hp.1.2.2.1
  have hmap : MapsTo (fun t => (t, p.2)) (Icc p.1 (uCurve c Λ p.2))
      (regionIIBootXi c Λ uIn uTilde vTilde) := by
    intro t ht
    exact mem_regionIIBootXi_of_segment hc hΛ hTilde.2.2.2 hp ht
      ⟨(xi_vCurve_le_iff_le_uCurve hc hΛ (ht.2.trans_lt hb) hv).2 ht.2, le_rfl⟩
  have hle : uTilde ≤ uCurve c Λ vTilde :=
    (xi_vCurve_le_iff_le_uCurve hc hΛ hTilde.2.1 hTilde.2.2.2).1 hTilde.2.2.1
  have hInt := continuousOn_boot_vertical_integral hc hΛ hTilde hle hf
  apply boundOnJ_integral_majorant hα hCI hub hb
    (hI.comp (continuousOn_id.prodMk continuousOn_const) hmap)
    (hInt.comp (continuousOn_id.prodMk continuousOn_const) hmap)
  intro t ht
  exact hbound _ (hmap ht)

end CriticalCollapse.Rii283.Xi
