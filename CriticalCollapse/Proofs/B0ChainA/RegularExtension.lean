module

public import CriticalCollapse.Proofs.B0ChainA.DenseSolution
public import CriticalCollapse.Proofs.B0ChainA.JetGeometry

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0.Hyp51

/-- Graph nodes B0-REG41, B0-HYP51 and B0-SOL: the selected REG41 extension is a FULL frozen
C3/C4/C3 solution on the actual Region II union C0minus. Global regularity,
positive lapse and all five equations follow from the landed local extension;
the same fields also supply the local source input of the jet argument. -/
theorem b0Reg41_full_solution {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) {Ω r φ : ℝ × ℝ → ℝ}
    (h : Reg41Inputs n Λ uIn Ω r φ) :
    ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω' Ω (toUV n '' regionII n Λ uIn) ∧
      EqOn r' r (toUV n '' regionII n Λ uIn) ∧
      EqOn φ' φ (toUV n '' regionII n Λ uIn) ∧
      IsDoubleNullSolution 3 Λ
        (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) Ω' r' φ' ∧
      ConeInputs n Λ uIn r' (fun p => Real.log (Ω' p)) φ' := by
  obtain ⟨Ω',r',φ',hO,hR,hP,_,hRc,_,hpos,hreg⟩ := B0.b0Reg41 hn hΛ h
  let R := toUV n '' regionII n Λ uIn
  let D := R ∪ coneC0minus uIn
  have hs : IsDoubleNullSolution 3 Λ R Ω' r' φ' :=
    GarfProv.solution_congr hO hR hP (h.smoothSolution 3 (by norm_num))
  have hposD : ∀ p ∈ D, 0 < Ω' p := by
    intro p hp
    rcases hp with hp | hp
    · exact hs.2.2.2.2.2.1 p hp
    · exact hpos p hp
  have hCI : ConeInputs n Λ uIn r' (fun p => Real.log (Ω' p)) φ' := by
    intro u1 huI hu0 V1 hVC hV0
    obtain ⟨hpc,hlc,hrc,_⟩ := hreg u1 hu0 V1 ⟨hVC,hV0⟩
    exact inputs_of_reg41_extension (by omega) hΛ huI hu0 hVC hV0 h hO hR hP hRc hpc hlc hrc
  have hlocal := jet_background_local (by omega : 1 ≤ n) hΛ huIn hCI
  have hnear {p : ℝ × ℝ} (hp : p ∈ R) : R ∈ 𝓝[D] p := by
    have hV := (reg41_region_iff (by omega : 1 ≤ n) hΛ).1 hp
    filter_upwards [self_mem_nhdsWithin,
      (continuousAt_snd.eventually_lt continuousAt_const hV.2.2.2).filter_mono
        nhdsWithin_le_nhds] with q hq hqV
    rcases hq with hq | hq
    · exact hq
    · exact False.elim ((ne_of_lt hqV) hq.2.2)
  have regular {f : ℝ × ℝ → ℝ} {N : ℕ} (hfR : ContDiffOn ℝ N f R)
      (hfC : ∀ u ∈ Ico uIn 0, ContDiffWithinAt ℝ N f D (u,0)) : ContDiffOn ℝ N f D := by
    intro p hp
    rcases hp with hp | hp
    · exact (hfR p hp).mono_of_mem_nhdsWithin (hnear hp)
    · have he : p = (p.1,0) := Prod.ext rfl hp.2.2
      rw [he]
      exact hfC p.1 ⟨hp.1,hp.2.1⟩
  have hφD : ContDiffOn ℝ 3 φ' D := regular hs.2.2.2.2.1 (by
    intro u hu
    obtain ⟨Q,hp,hQ,he,_⟩ := hlocal u hu
    exact (hQ.phi_regular (u,0) hp).congr_set he.symm)
  have hrD : ContDiffOn ℝ 4 r' D := regular hs.2.2.2.1 (by
    intro u hu
    obtain ⟨Q,hp,hQ,he,_⟩ := hlocal u hu
    exact (hQ.r_regular (u,0) hp).congr_set he.symm)
  have hlR : ContDiffOn ℝ 3 (fun p => Real.log (Ω' p)) R :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hlD : ContDiffOn ℝ 3 (fun p => Real.log (Ω' p)) D := regular hlR (by
    intro u hu
    obtain ⟨Q,hp,hQ,he,_⟩ := hlocal u hu
    exact (hQ.ell_regular (u,0) hp).congr_set he.symm)
  have hΩD : ContDiffOn ℝ 3 Ω' D := hlD.exp.congr (fun p hp => (Real.exp_log (hposD p hp)).symm)
  have hD : UniqueDiffOn ℝ D := by
    intro p hp
    rcases hp with hp | hp
    · exact (hs.2.1 p hp).mono subset_union_left
    · have heP : p = (p.1,0) := Prod.ext rfl hp.2.2
      rw [heP]
      obtain ⟨Q,hpQ,_,he,_⟩ := hlocal p.1 ⟨hp.1,hp.2.1⟩
      exact (uniqueDiffWithinAt_congr (nhdsWithin_eq_iff_eventuallyEqSet.mpr he)).mpr (Q.unique _ hpQ)
  have hcl : D ⊆ closure R := by
    intro p hp
    rcases hp with hp | hp
    · exact subset_closure hp
    · have heP : p = (p.1,0) := Prod.ext rfl hp.2.2
      rw [heP]
      have hVC : b0VC n Λ p.1 < 0 := b0Vchart_neg (b0vC_neg n hΛ hp.2.1)
      have ht : Tendsto (fun V : ℝ => (p.1,V)) (𝓝[<] 0) (𝓝 (p.1,0)) :=
        tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
      apply mem_closure_of_tendsto ht
      filter_upwards [(eventually_gt_nhds hVC).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with V hV hV0
      exact (reg41_region_iff (by omega : 1 ≤ n) hΛ).2 ⟨hp.1,hp.2.1,hV.le,hV0⟩
  exact ⟨Ω',r',φ',hO,hR,hP,
    solution_of_dense_extension subset_union_left hcl hs hD hΩD hrD hφD hposD,hCI⟩

end CriticalCollapse.B0ChainA
