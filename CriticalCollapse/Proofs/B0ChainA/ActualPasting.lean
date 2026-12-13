module

public import CriticalCollapse.Proofs.B0ChainA.ClosedSolution
public import CriticalCollapse.Proofs.B0ChainA.JetGeometry

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0.Hyp51

/-- Graph node B0-SOL: construct ONE frozen
C3/C4/C3 solution on the ENTIRE curved physical P_V0 from the negative-side
solution and the exterior solution with the source pure-V jets. The initial,
centre and outer V edges are included with within-domain derivatives. All five
equations and positive lapse are proved for the constructed fields. This is the
actual-domain pasting step; constructing the negative-side solution from the
physical timelike-curve gluing is a separate outstanding producer obligation. -/
theorem b0Sol_paste_actual_domain {n : ℕ} (hn : 1 ≤ n) {uIn V0 Λ : ℝ}
    (_huIn : uIn < 0) (hV0 : 0 < V0)
    {Ωm rm φm Ωp rp φp : ℝ × ℝ → ℝ}
    (hm : IsDoubleNullSolution 3 Λ
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} Ωm rm φm)
    (hp : IsDoubleNullSolution 3 Λ (Ico uIn 0 ×ˢ Icc 0 V0) Ωp rp φp)
    (hφ : ∀ j : ℕ, j ≤ 3 → ∀ u ∈ Ico uIn 0,
      (partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0})^[j] φm (u,0) =
        (partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] φp (u,0))
    (hl : ∀ j : ℕ, j ≤ 3 → ∀ u ∈ Ico uIn 0,
      (partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0})^[j]
        (fun p => Real.log (Ωm p)) (u,0) =
      (partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] (fun p => Real.log (Ωp p)) (u,0))
    (hr : ∀ j : ℕ, j ≤ 4 → ∀ u ∈ Ico uIn 0,
      (partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0})^[j] rm (u,0) =
        (partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] rp (u,0)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω Ωm {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} ∧
       EqOn r rm {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} ∧
       EqOn φ φm {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}) ∧
      (EqOn Ω Ωp (Ico uIn 0 ×ˢ Icc 0 V0) ∧
       EqOn r rp (Ico uIn 0 ×ˢ Icc 0 V0) ∧ EqOn φ φp (Ico uIn 0 ×ˢ Icc 0 V0)) ∧
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ := by
  classical
  let Dm := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  let Dp := Ico uIn 0 ×ˢ Icc 0 V0
  let P := b0P n uIn V0
  have hUnion : Dm ∪ Dp = P := by
    ext p
    constructor
    · rintro (⟨hu,hu0,hlo,hup⟩ | ⟨⟨hu,hu0⟩,hlo,hup⟩)
      · exact ⟨hu,hu0,hlo,hup.trans hV0.le⟩
      · exact ⟨hu,hu0,(b0Vchart_neg (n := n) hu0).le.trans hlo,hup⟩
    · rintro ⟨hu,hu0,hlo,hup⟩
      by_cases hz : p.2 ≤ 0
      · exact Or.inl ⟨hu,hu0,hlo,hz⟩
      · exact Or.inr ⟨⟨hu,hu0⟩,(not_le.mp hz).le,hup⟩
  let Ω := Dm.piecewise Ωm Ωp
  let r := Dm.piecewise rm rp
  let φ := Dm.piecewise φm φp
  have heM : EqOn Ω Ωm Dm ∧ EqOn r rm Dm ∧ EqOn φ φm Dm :=
    ⟨fun _ h => piecewise_eq_of_mem _ _ _ h,fun _ h => piecewise_eq_of_mem _ _ _ h,
      fun _ h => piecewise_eq_of_mem _ _ _ h⟩
  have match0 {p : ℝ × ℝ} (hpm : p ∈ Dm) (hpp : p ∈ Dp) :
      Ωm p = Ωp p ∧ rm p = rp p ∧ φm p = φp p := by
    have hz : p.2 = 0 := le_antisymm hpm.2.2.2 hpp.2.1
    have he : p = (p.1,0) := Prod.ext rfl hz
    have hI : p.1 ∈ Ico uIn 0 := ⟨hpm.1,hpm.2.1⟩
    have hL := hl 0 (by omega) p.1 hI
    simp only [Function.iterate_zero_apply] at hL
    have hO := congrArg Real.exp hL
    rw [Real.exp_log (hm.2.2.2.2.2.1 _ (by simpa only [← he] using hpm)),
      Real.exp_log (hp.2.2.2.2.2.1 _ (by simpa only [← he] using hpp))] at hO
    rw [he]
    exact ⟨hO,hr 0 (by omega) p.1 hI,hφ 0 (by omega) p.1 hI⟩
  have heP : EqOn Ω Ωp Dp ∧ EqOn r rp Dp ∧ EqOn φ φp Dp := by
    have patch {f fm fp : ℝ × ℝ → ℝ} (hf : f = Dm.piecewise fm fp)
        (hc : ∀ p ∈ Dm, p ∈ Dp → fm p = fp p) : EqOn f fp Dp := by
      intro p hp
      rw [hf]
      by_cases hm : p ∈ Dm
      · rw [piecewise_eq_of_mem _ _ _ hm]; exact hc p hm hp
      · exact piecewise_eq_of_notMem _ _ _ hm
    exact ⟨patch rfl (fun _ hm hp => (match0 hm hp).1),
      patch rfl (fun _ hm hp => (match0 hm hp).2.1),
      patch rfl (fun _ hm hp => (match0 hm hp).2.2)⟩
  have collar (u : ℝ) (hu : u ∈ Ico uIn 0) :
      ∃ (u1 a : ℝ), u < u1 ∧ u1 < 0 ∧ a < 0 ∧
        (Ico uIn u1 ×ˢ Icc a 0 ⊆ Dm) ∧
        (Ico uIn u1 ×ˢ Icc 0 V0 ⊆ Dp) ∧
        (Ico uIn u1 ×ˢ Icc a V0 ∈ 𝓝[P] (u,0)) ∧
        (∀ t ∈ Ico uIn u1,
          Dm =ᶠ[𝓝 (t,0)] (Ico uIn u1 ×ˢ Icc a 0) ∧
          Dp =ᶠ[𝓝 (t,0)] (Ico uIn u1 ×ˢ Icc 0 V0)) := by
    obtain ⟨u1,hu1,h10⟩ := exists_between hu.2
    have hG : b0VGamma n u1 < 0 := b0Vchart_neg h10
    obtain ⟨a,hGa,ha⟩ := exists_between hG
    have subM : Ico uIn u1 ×ˢ Icc a 0 ⊆ Dm := by
      intro p hp
      have hp0 := hp.1.2.trans h10
      have hmono : b0VGamma n p.1 ≤ b0VGamma n u1 :=
        (b0Vchart_le_iff hn hp0 h10).2 hp.1.2.le
      exact ⟨hp.1.1,hp0,(hmono.trans hGa.le).trans hp.2.1,hp.2.2⟩
    have subP : Ico uIn u1 ×ˢ Icc 0 V0 ⊆ Dp :=
      fun p hp => ⟨⟨hp.1.1,hp.1.2.trans h10⟩,hp.2⟩
    refine ⟨u1,a,hu1,h10,ha,subM,subP,?_,?_⟩
    · filter_upwards [self_mem_nhdsWithin,
        (continuousAt_fst.eventually_lt continuousAt_const hu1).filter_mono nhdsWithin_le_nhds,
        (continuousAt_const.eventually_lt continuousAt_snd ha).filter_mono nhdsWithin_le_nhds]
        with p hp hpU hpV
      exact ⟨⟨hp.1,hpU⟩,hpV.le,hp.2.2.2⟩
    · intro t ht
      have huNear : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,0), p.1 < u1 :=
        continuousAt_fst.eventually_lt continuousAt_const ht.2
      have hvNear : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,0), a < p.2 :=
        continuousAt_const.eventually_lt continuousAt_snd ha
      constructor
      · filter_upwards [huNear,hvNear] with p hpU hpV
        apply propext
        exact ⟨fun hp => ⟨⟨hp.1,hpU⟩,hpV.le,hp.2.2.2⟩,fun hp => subM hp⟩
      · filter_upwards [huNear] with p hpU
        apply propext
        exact ⟨fun hp => ⟨⟨hp.1.1,hpU⟩,hp.2⟩,fun hp => subP hp⟩
  have localRegular (u : ℝ) (hu : u ∈ Ico uIn 0) :
      ContDiffWithinAt ℝ 3 Ω P (u,0) ∧
      ContDiffWithinAt ℝ 4 r P (u,0) ∧ ContDiffWithinAt ℝ 3 φ P (u,0) := by
    obtain ⟨u1,a,hu1,h10,ha,subM,subP,hNear,hLoc⟩ := collar u hu
    have hUI : uIn < u1 := hu.1.trans_lt hu1
    have hI : (Ico uIn u1).Nontrivial := by
      exact ⟨uIn,⟨le_rfl,hUI⟩,(uIn+u1)/2,⟨by linarith,by linarith⟩,by linarith⟩
    have hDM : UniqueDiffOn ℝ (Ico uIn u1 ×ˢ Icc a 0) :=
      (uniqueDiffOn_Ico uIn u1).prod (uniqueDiffOn_Icc ha)
    have hDP : UniqueDiffOn ℝ (Ico uIn u1 ×ˢ Icc 0 V0) :=
      (uniqueDiffOn_Ico uIn u1).prod (uniqueDiffOn_Icc hV0)
    have hmQ := Model2.isDoubleNullSolution_mono hm subM hDM
    have hpQ := Model2.isDoubleNullSolution_mono hp subP hDP
    have jets {fM fP : ℝ × ℝ → ℝ} {k : ℕ}
        (hj : ∀ j, j ≤ k → ∀ t ∈ Ico uIn 0,
          (partialV Dm)^[j] fM (t,0) = (partialV Dp)^[j] fP (t,0)) :
        ∀ j, j ≤ k → ∀ t ∈ Ico uIn u1,
          (partialV (Ico uIn u1 ×ˢ Icc a 0))^[j] fM (t,0) =
          (partialV (Ico uIn u1 ×ˢ Icc 0 V0))^[j] fP (t,0) := by
      intro j hjk t ht
      obtain ⟨hM,hP⟩ := hLoc t ht
      exact ((pure_domain_eventually hM j (EventuallyEq.rfl (f := fM))).self_of_nhds).symm.trans
        ((hj j hjk t ⟨ht.1,ht.2.trans h10⟩).trans
          (pure_domain_eventually hP j (EventuallyEq.rfl (f := fP))).self_of_nhds)
    obtain ⟨ΩQ,rQ,φQ,hQM,hQP,hQ⟩ := b0Sol_paste_closed_rectangles ordConnected_Ico hI ha hV0
      hmQ hpQ (jets hφ) (jets hl) (jets hr)
    have hQpoint : (u,0) ∈ Ico uIn u1 ×ˢ Icc a V0 := ⟨⟨hu.1,hu1⟩,ha.le,hV0.le⟩
    have eqPatch {f fm fp fq : ℝ × ℝ → ℝ} (hfm : EqOn f fm Dm) (hfp : EqOn f fp Dp)
        (hqm : EqOn fq fm (Ico uIn u1 ×ˢ Icc a 0))
        (hqp : EqOn fq fp (Ico uIn u1 ×ˢ Icc 0 V0)) :
        EqOn f fq (Ico uIn u1 ×ˢ Icc a V0) := by
      intro p hp
      by_cases hz : p.2 ≤ 0
      · have hm0 : p ∈ Ico uIn u1 ×ˢ Icc a 0 := ⟨hp.1,hp.2.1,hz⟩
        exact (hfm (subM hm0)).trans (hqm hm0).symm
      · have hp0 : p ∈ Ico uIn u1 ×ˢ Icc 0 V0 := ⟨hp.1,(not_le.mp hz).le,hp.2.2⟩
        exact (hfp (subP hp0)).trans (hqp hp0).symm
    exact ⟨((hQ.2.2.1.congr (eqPatch heM.1 heP.1 hQM.1 hQP.1)) (u,0) hQpoint).mono_of_mem_nhdsWithin hNear,
      ((hQ.2.2.2.1.congr (eqPatch heM.2.1 heP.2.1 hQM.2.1 hQP.2.1)) (u,0) hQpoint).mono_of_mem_nhdsWithin hNear,
      ((hQ.2.2.2.2.1.congr (eqPatch heM.2.2 heP.2.2 hQM.2.2 hQP.2.2)) (u,0) hQpoint).mono_of_mem_nhdsWithin hNear⟩
  have regular {f fm fp : ℝ × ℝ → ℝ} {k : ℕ}
      (hfm : EqOn f fm Dm) (hfp : EqOn f fp Dp)
      (hmc : ContDiffOn ℝ k fm Dm) (hpc : ContDiffOn ℝ k fp Dp)
      (hc : ∀ u ∈ Ico uIn 0, ContDiffWithinAt ℝ k f P (u,0)) : ContDiffOn ℝ k f P := by
    intro p hp
    rcases lt_trichotomy p.2 0 with hz | hz | hz
    · apply ((hmc.congr hfm) p ⟨hp.1,hp.2.1,hp.2.2.1,hz.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,
        (continuousAt_snd.eventually_lt continuousAt_const hz).filter_mono nhdsWithin_le_nhds]
        with q hq hqV
      exact ⟨hq.1,hq.2.1,hq.2.2.1,hqV.le⟩
    · have he : p = (p.1,0) := Prod.ext rfl hz
      rw [he]
      exact hc p.1 ⟨hp.1,hp.2.1⟩
    · apply ((hpc.congr hfp) p ⟨⟨hp.1,hp.2.1⟩,hz.le,hp.2.2.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,
        (continuousAt_const.eventually_lt continuousAt_snd hz).filter_mono nhdsWithin_le_nhds]
        with q hq hqV
      exact ⟨⟨hq.1,hq.2.1⟩,hqV.le,hq.2.2.2⟩
  refine ⟨Ω,r,φ,heM,heP,?_⟩
  change IsDoubleNullSolution 3 Λ P Ω r φ
  rw [← hUnion]
  apply glue_solution_of_field_agreement hm hp heM heP
  · rw [hUnion]
    exact regular heM.1 heP.1 hm.2.2.1 hp.2.2.1 (fun u hu => (localRegular u hu).1)
  · rw [hUnion]
    exact regular heM.2.1 heP.2.1 hm.2.2.2.1 hp.2.2.2.1 (fun u hu => (localRegular u hu).2.1)
  · rw [hUnion]
    exact regular heM.2.2 heP.2.2 hm.2.2.2.2.1 hp.2.2.2.2.1 (fun u hu => (localRegular u hu).2.2)

end CriticalCollapse.B0ChainA
