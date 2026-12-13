module

public import CriticalCollapse.Proofs.Cm232.LocalDomain
public import CriticalCollapse.Proofs.Geom.BPastM

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set Filter Topology

/-- Graph node P52P-N: every point
of a relatively open b-past development has a compact characteristic
rectangle containing its entire causal past and a relative neighbourhood
of the point. This includes data edges and both corners. -/
theorem exists_past_rectangle_neighbourhood {a b T : ℝ} {D : Set (ℝ × ℝ)}
    (hab : a < b) (hT : 0 < T)
    (hrel : ∃ O, IsOpen O ∧ D=O ∩ (Icc a b ×ˢ Icc 0 T))
    (hpast : Geom.IsBPast (Icc a b ×ˢ Icc 0 T) D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    ∃ a' T' : ℝ, a ≤ a' ∧ a' < b ∧ 0 < T' ∧ T' ≤ T ∧
      p ∈ Icc a' b ×ˢ Icc 0 T' ∧ Icc a' b ×ˢ Icc 0 T' ⊆ D ∧
      Icc a' b ×ˢ Icc 0 T' ∈ 𝓝[D] p := by
  obtain ⟨O,hO,hDO⟩ := hrel
  have hpO : p ∈ O := by rw [hDO] at hp; exact hp.1
  have hpK := hpast.1 hp
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp hO p hpO
  let e := η/2
  have he : 0 < e := by dsimp [e]; linarith
  have heη : e < η := by dsimp [e]; linarith
  let a' := max a (p.1-e)
  let T' := min T (p.2+e)
  have ha'a : a ≤ a' := le_max_left _ _
  have ha'b : a' < b := by
    dsimp [a']
    exact max_lt hab (by linarith [hpK.1.2])
  have hT' : 0 < T' := by dsimp [T']; exact lt_min hT (by linarith [hpK.2.1])
  have hT'T : T' ≤ T := min_le_left _ _
  have hpQ : p ∈ Icc a' b ×ˢ Icc 0 T' :=
    ⟨⟨max_le hpK.1.1 (by linarith),hpK.1.2⟩,
      ⟨hpK.2.1,le_min hpK.2.2 (by linarith)⟩⟩
  have hcorner : (a',T') ∈ D := by
    rw [hDO]
    refine ⟨hball ?_,⟨ha'a,ha'b.le⟩,⟨hT'.le,hT'T⟩⟩
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
    have haa : p.1-e ≤ a' := le_max_right _ _
    have hTT : T' ≤ p.2+e := min_le_right _ _
    constructor <;> apply abs_lt.mpr <;> constructor <;> linarith [hpQ.1.1,hpQ.2.2]
  have hQD : Icc a' b ×ˢ Icc 0 T' ⊆ D := by
    intro q hq
    exact hpast.2 (a',T') hcorner q ⟨⟨ha'a.trans hq.1.1,hq.1.2⟩,
      ⟨hq.2.1,hq.2.2.trans hT'T⟩⟩ ⟨hq.1.1,hq.2.2⟩
  refine ⟨a',T',ha'a,ha'b,hT',hT'T,hpQ,hQD,?_⟩
  apply mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p he)) self_mem_nhdsWithin)
  intro q hq
  have hqK := hpast.1 hq.2
  have hdist := hq.1
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at hdist
  have hu := abs_lt.mp hdist.1
  have hV := abs_lt.mp hdist.2
  exact ⟨⟨max_le hqK.1.1 (by linarith),hqK.1.2⟩,
    ⟨hqK.2.1,le_min hqK.2.2 (by linarith)⟩⟩

end CriticalCollapse.ExtOwnerD
