module

public import CriticalCollapse.Proofs.Cm232.Residual

@[expose] public section
namespace CriticalCollapse.Cm232
open Set Filter Topology

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(D51 L1966, L1984; L2019–2032): every point of the relatively open
auxiliary domain has a nondegenerate closed rectangular neighbourhood
inside that domain. Its u interval is a neighbourhood within the actual
u slice. No global continuation to the exterior rectangle is assumed. -/
theorem exists_local_rectangle {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {D : Set (ℝ × ℝ)}
    (hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc c d))
    {p : ℝ × ℝ} (hp : p ∈ D) :
    ∃ a' b' c' d' : ℝ, a' < b' ∧ c' < d' ∧
      Icc a' b' ⊆ Icc a b ∧ Icc c' d' ⊆ Icc c d ∧
      p ∈ Icc a' b' ×ˢ Icc c' d' ∧ Icc a' b' ×ˢ Icc c' d' ⊆ D ∧
      Icc a' b' ∈ 𝓝[{u : ℝ | (u,p.2) ∈ D}] p.1 := by
  obtain ⟨O,hO,hDO⟩ := hrel
  have hpO : p ∈ O := by rw [hDO] at hp; exact hp.1
  have hpR : p ∈ Icc a b ×ˢ Icc c d := by rw [hDO] at hp; exact hp.2
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp hO p hpO
  let e := η/2
  have he : 0 < e := by dsimp [e]; linarith
  have heη : e < η := by dsimp [e]; linarith
  let a' := max a (p.1-e)
  let b' := min b (p.1+e)
  let c' := max c (p.2-e)
  let d' := min d (p.2+e)
  have hab' : a' < b' := by
    dsimp [a',b']
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab,by linarith [hpR.1.1]⟩,⟨by linarith [hpR.1.2],by linarith⟩⟩
  have hcd' : c' < d' := by
    dsimp [c',d']
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hcd,by linarith [hpR.2.1]⟩,⟨by linarith [hpR.2.2],by linarith⟩⟩
  have hA : Icc a' b' ⊆ Icc a b := fun u hu =>
    ⟨(le_max_left _ _).trans hu.1,hu.2.trans (min_le_left _ _)⟩
  have hJ : Icc c' d' ⊆ Icc c d := fun v hv =>
    ⟨(le_max_left _ _).trans hv.1,hv.2.trans (min_le_left _ _)⟩
  have hpQ : p ∈ Icc a' b' ×ˢ Icc c' d' :=
    ⟨⟨max_le hpR.1.1 (by linarith),le_min hpR.1.2 (by linarith)⟩,
      ⟨max_le hpR.2.1 (by linarith),le_min hpR.2.2 (by linarith)⟩⟩
  have hQD : Icc a' b' ×ˢ Icc c' d' ⊆ D := by
    intro q hq
    rw [hDO]
    refine ⟨hball ?_,hA hq.1,hJ hq.2⟩
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
    have hu₁ := (le_max_right a (p.1-e)).trans hq.1.1
    have hu₂ := hq.1.2.trans (min_le_right b (p.1+e))
    have hv₁ := (le_max_right c (p.2-e)).trans hq.2.1
    have hv₂ := hq.2.2.trans (min_le_right d (p.2+e))
    constructor <;> apply abs_lt.mpr <;> constructor <;> linarith
  refine ⟨a',b',c',d',hab',hcd',hA,hJ,hpQ,hQD,?_⟩
  have hn : Ioo (p.1-e) (p.1+e) ∈ 𝓝[{u : ℝ | (u,p.2) ∈ D}] p.1 :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  apply mem_of_superset (inter_mem hn self_mem_nhdsWithin)
  intro u hu
  have huR : u ∈ Icc a b := by
    have hh := hu.2
    rw [hDO] at hh
    exact hh.2.1
  exact ⟨max_le huR.1 hu.1.1.le,le_min huR.2 hu.1.2.le⟩

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2019–2032, R-MIX): a normal-jet u derivative computed on a local
rectangle equals the derivative within the actual auxiliary u slice. -/
theorem mixedV_local_eq {A J : Set ℝ} {D : Set (ℝ × ℝ)}
    (hA : UniqueDiffOn ℝ A) (hQD : A ×ˢ J ⊆ D) {p : ℝ × ℝ}
    (hp : p ∈ A ×ˢ J) (hN : A ∈ 𝓝[{u : ℝ | (u,p.2) ∈ D}] p.1)
    {n : ℕ} {f : ℝ × ℝ → ℝ}
    (he : EqOn ((partialV (A ×ˢ J))^[n] f) ((partialV D)^[n] f) (A ×ˢ J))
    (hf : DifferentiableWithinAt ℝ
      (fun u => ((partialV (A ×ˢ J))^[n] f) (u,p.2)) A p.1) :
    mixedV {u : ℝ | (u,p.2) ∈ D} D n f p = mixedV A (A ×ˢ J) n f p := by
  have hd : HasDerivWithinAt
      (fun u => ((partialV D)^[n] f) (u,p.2)) (mixedV A (A ×ˢ J) n f p) A p.1 :=
    hf.hasDerivWithinAt.congr
      (fun u hu => (he (show (u,p.2) ∈ A ×ˢ J from ⟨hu,hp.2⟩)).symm) (he hp).symm
  have hunique : UniqueDiffWithinAt ℝ {u : ℝ | (u,p.2) ∈ D} p.1 :=
    (hA p.1 hp.1).mono (fun u hu => hQD ⟨hu,hp.2⟩)
  exact (hd.mono_of_mem_nhdsWithin hN).derivWithin hunique

end CriticalCollapse.Cm232
