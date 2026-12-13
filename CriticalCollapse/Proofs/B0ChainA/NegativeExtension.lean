module

public import CriticalCollapse.Proofs.B0ChainA.CurveSolution
public import CriticalCollapse.Proofs.B0ChainA.NegativeChart
public import CriticalCollapse.Proofs.B0ChainA.DenseSolution
public import CriticalCollapse.Proofs.B0ChainA.RegularExtension

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0x287 Elem

/-- Graph node B0-SOL (BRANCH-ZERO L.399-400): join the transformed
smooth negative solution to its selected REG41 extension on the ACTUAL closed
negative domain. Agreement on the genuine open overlap RII suffices; all
regularity and all five equations at V=0 follow. The centre and initial edge
are included and no local collar or derivative-matching premise is assumed. -/
theorem negative_extension_paste {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0)
    (hP1 : b0K n Λ * |uIn|^(b0c n^2+1) < 1)
    {Ωm rm φm Ωb rb φb : ℝ × ℝ → ℝ}
    (hm : IsDoubleNullSolution 3 Λ (toUV n '' b0D uIn) Ωm rm φm)
    (hb : IsDoubleNullSolution 3 Λ
      (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ωb rb φb)
    (he : EqOn Ωb Ωm (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn rb rm (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn φb φm (toUV n '' B0.regionII n Λ uIn)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω Ωm (toUV n '' b0D uIn) ∧ EqOn r rm (toUV n '' b0D uIn) ∧
        EqOn φ φm (toUV n '' b0D uIn)) ∧
      (EqOn Ω Ωb (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) ∧
        EqOn r rb (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) ∧
        EqOn φ φb (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn)) ∧
      IsDoubleNullSolution 3 Λ
        {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} Ω r φ := by
  classical
  let E := toUV n '' b0D uIn
  let B := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
  let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  have hE : E = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 < 0 ∧ b0VGamma n q.1 ≤ q.2 ∧ q.2 < 0} :=
    toUV_image_b0D (by omega : 1 ≤ n) uIn
  have hEB : toUV n '' B0.regionII n Λ uIn ⊆ E := by
    apply image_mono
    rw [← regionI_union_regionII hΛ (glue_curve_gap hΛ huIn hP1)]
    exact subset_union_right
  have hED : E ⊆ D := by
    rw [hE]
    exact fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le⟩
  have hBD : B ⊆ D := by
    intro p hp
    rcases hp with hp | hp
    · exact hED (hEB hp)
    · exact ⟨hp.1,hp.2.1,hp.2.2 ▸ (b0Vchart_neg (n := n) hp.2.1).le,hp.2.2.le⟩
  have hNearE {p : ℝ × ℝ} (hp : p ∈ D) (hneg : p.2 < 0) : E ∈ 𝓝[D] p := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 < 0 from
        (isOpen_lt continuous_snd continuous_const).mem_nhds hneg).filter_mono
        nhdsWithin_le_nhds] with q hq hqneg
    exact hE.symm ▸
      (show q ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 < 0 ∧ b0VGamma n q.1 ≤ q.2 ∧ q.2 < 0} from
        ⟨hq.1,hq.2.1,hq.2.2.1,hqneg⟩)
  have hNearB {p : ℝ × ℝ} (hp : p ∈ D) (hz : p.2 = 0) : B ∈ 𝓝[D] p := by
    have hgap : b0VC n Λ p.1 < p.2 := by rw [hz]; exact b0Vchart_neg (b0vC_neg n hΛ hp.2.1)
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ q : ℝ × ℝ in 𝓝 p, b0VC n Λ q.1 < q.2 from
        (isOpen_lt ((b0VC_continuous n Λ).comp continuous_fst) continuous_snd).mem_nhds hgap).filter_mono
        nhdsWithin_le_nhds] with q hq hqgap
    rcases lt_or_eq_of_le hq.2.2.2 with hqneg | hqzero
    · exact Or.inl ((reg41_region_iff (by omega : 1 ≤ n) hΛ).2
        ⟨hq.1,hq.2.1,hqgap.le,hqneg⟩)
    · exact Or.inr ⟨hq.1,hq.2.1,hqzero⟩
  let Ω := E.piecewise Ωm Ωb
  let r := E.piecewise rm rb
  let φ := E.piecewise φm φb
  have em : EqOn Ω Ωm E ∧ EqOn r rm E ∧ EqOn φ φm E :=
    ⟨fun _ hp => piecewise_eq_of_mem _ _ _ hp,
      fun _ hp => piecewise_eq_of_mem _ _ _ hp,
      fun _ hp => piecewise_eq_of_mem _ _ _ hp⟩
  have eb {f fm fb : ℝ × ℝ → ℝ} (hf : f = E.piecewise fm fb)
      (heq : EqOn fb fm (toUV n '' B0.regionII n Λ uIn)) : EqOn f fb B := by
    intro p hp
    rw [hf]
    by_cases hpE : p ∈ E
    · rw [piecewise_eq_of_mem _ _ _ hpE]
      rcases hp with hp | hp
      · exact (heq hp).symm
      · have hh : p.2 < 0 := (hE ▸ hpE).2.2.2
        exact False.elim (hh.ne hp.2.2)
    · exact piecewise_eq_of_notMem _ _ _ hpE
  have eb' : EqOn Ω Ωb B ∧ EqOn r rb B ∧ EqOn φ φb B :=
    ⟨eb rfl he.1,eb rfl he.2.1,eb rfl he.2.2⟩
  have regular {f fm fb : ℝ × ℝ → ℝ} {N : ℕ}
      (hfm : ContDiffOn ℝ N fm E) (hfb : ContDiffOn ℝ N fb B)
      (hem : EqOn f fm E) (heb : EqOn f fb B) : ContDiffOn ℝ N f D := by
    intro p hp
    rcases lt_or_eq_of_le hp.2.2.2 with hneg | hz
    · have hpE : p ∈ E := hE.symm ▸
        (show p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 < 0 ∧ b0VGamma n q.1 ≤ q.2 ∧ q.2 < 0} from
          ⟨hp.1,hp.2.1,hp.2.2.1,hneg⟩)
      exact ((hfm.congr hem) p hpE).mono_of_mem_nhdsWithin (hNearE hp hneg)
    · have hpB : p ∈ B := Or.inr ⟨hp.1,hp.2.1,hz⟩
      exact ((hfb.congr heb) p hpB).mono_of_mem_nhdsWithin (hNearB hp hz)
  have hΩ := regular hm.2.2.1 hb.2.2.1 em.1 eb'.1
  have hr := regular hm.2.2.2.1 hb.2.2.2.1 em.2.1 eb'.2.1
  have hφ := regular hm.2.2.2.2.1 hb.2.2.2.2.1 em.2.2 eb'.2.2
  have hpos : ∀ p ∈ D, 0 < Ω p := by
    intro p hp
    rcases lt_or_eq_of_le hp.2.2.2 with hneg | hz
    · have hpE : p ∈ E := hE.symm ▸
        (show p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 < 0 ∧ b0VGamma n q.1 ≤ q.2 ∧ q.2 < 0} from
          ⟨hp.1,hp.2.1,hp.2.2.1,hneg⟩)
      rw [em.1 hpE]
      exact hm.2.2.2.2.2.1 p hpE
    · have hpB : p ∈ B := Or.inr ⟨hp.1,hp.2.1,hz⟩
      rw [eb'.1 hpB]
      exact hb.2.2.2.2.2.1 p hpB
  have hD : UniqueDiffOn ℝ D := by
    intro p hp
    rcases lt_or_eq_of_le hp.2.2.2 with hneg | hz
    · have hpE : p ∈ E := hE.symm ▸
        (show p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 < 0 ∧ b0VGamma n q.1 ≤ q.2 ∧ q.2 < 0} from
          ⟨hp.1,hp.2.1,hp.2.2.1,hneg⟩)
      exact (hm.2.1 p hpE).mono hED
    · exact (hb.2.1 p (Or.inr ⟨hp.1,hp.2.1,hz⟩)).mono hBD
  have hcl : D ⊆ closure E := by
    intro p hp
    rcases lt_or_eq_of_le hp.2.2.2 with hneg | hz
    · exact subset_closure (hE.symm ▸
        (show p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 < 0 ∧ b0VGamma n q.1 ≤ q.2 ∧ q.2 < 0} from
          ⟨hp.1,hp.2.1,hp.2.2.1,hneg⟩))
    · have heP : p = (p.1,0) := Prod.ext rfl hz
      rw [heP]
      have ht : Tendsto (fun V : ℝ => (p.1,V)) (𝓝[<] 0) (𝓝 (p.1,0)) :=
        tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
      apply mem_closure_of_tendsto ht
      filter_upwards [(eventually_gt_nhds (b0Vchart_neg (n := n) hp.2.1)).filter_mono
        nhdsWithin_le_nhds,self_mem_nhdsWithin] with V hV hV0
      exact hE.symm ▸
        (show (p.1,V) ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 < 0 ∧ b0VGamma n q.1 ≤ q.2 ∧ q.2 < 0} from
          ⟨hp.1,hp.2.1,hV.le,hV0⟩)
  exact ⟨Ω,r,φ,em,eb',solution_of_dense_extension hED hcl
    (GarfProv.solution_congr em.1 em.2.1 em.2.2 hm) hD hΩ hr hφ hpos⟩

end CriticalCollapse.B0ChainA
