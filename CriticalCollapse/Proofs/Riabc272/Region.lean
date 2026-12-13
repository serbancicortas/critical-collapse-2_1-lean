module

public import CriticalCollapse.Proofs.Ri211.Region
public import CriticalCollapse.Proofs.Geom.BPast

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Geom Ri211 CentreExt

/--: the compact target P_s is Region I cut off at v ≤ s.
The general-K region is the landed regionK with d=c². -/
noncomputable def regionCut (d K uIn s : ℝ) : Set (ℝ × ℝ) :=
  regionK d K uIn ∩ {p | p.2 ≤ s}

/-- Graph node RIA-BC, artificial-cone reduction:
the target lies in the mixed ambient domain for any nonnegative cone width. -/
theorem riaBc_cut_subset {d K uIn s η : ℝ} (hη : 0 ≤ η) :
    regionCut d K uIn s ⊆ kM uIn s (s+η) := by
  intro p hp
  exact ⟨hp.1.1,hp.1.2.2.1.trans hp.2,hp.1.2.2.1,hp.2.trans (le_add_of_nonneg_right hη)⟩

/-- Graph node RIA-BC, compact target: the strict u<0
clause can be removed after imposing v≤s<0, so P_s is closed and compact. -/
theorem riaBc_cut_compact {d K uIn s : ℝ} (hd : 0 ≤ d) (hs : s < 0) :
    IsCompact (regionCut d K uIn s) := by
  have he : regionCut d K uIn s = kM uIn s s ∩
      {p : ℝ × ℝ | p.2 ≤ -(K*|p.1|^(d+2))} := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1.1,hp.1.2.2.1.trans hp.2,hp.1.2.2.1,hp.2⟩,hp.1.2.2.2⟩
    · intro hp
      exact ⟨⟨hp.1.1,hp.1.2.1.trans_lt hs,hp.1.2.2.1,hp.2⟩,hp.1.2.2.2⟩
  have hex : 0 ≤ d+2 := by linarith
  rw [he]
  exact (isCompact_kM uIn s s).inter_right
    (isClosed_le continuous_snd (by fun_prop))

/-- Graph node RIA-BC, artificial-cone reduction (Fact B L31): every P_s is backward-past in its mixed ambient domain. -/
theorem riaBc_cut_past {d K uIn s η : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    (hη : 0 ≤ η) : IsBPast (kM uIn s (s+η)) (regionCut d K uIn s) := by
  refine ⟨riaBc_cut_subset hη,?_⟩
  intro p hp q hq hqp
  have htri : q ∈ centreTriangle p.1 p.2 := ⟨hqp.1,hq.2.2.1,hqp.2⟩
  exact ⟨riaEs_region_triangle hd hK hp.1 htri,hqp.2.trans hp.2⟩

/-- Graph node RIA-BC, exhaustion: every
Region I point lies strictly below a cutoff in [u_in/2,0). -/
theorem riaBc_cut_exhausts {d K uIn : ℝ} (hK : 0 < K) (hu : uIn < 0)
    {p : ℝ × ℝ} (hp : p ∈ regionK d K uIn) :
    ∃ s ∈ Ico (uIn/2) 0, p.2 < s ∧ p ∈ regionCut d K uIn s := by
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
  let s := max (uIn/2) (p.2/2)
  have hs : s < 0 := max_lt (by linarith) (by linarith)
  have hvs : p.2 < s := lt_of_lt_of_le (by linarith : p.2 < p.2/2) (le_max_right _ _)
  exact ⟨s,⟨le_max_left _ _,hs⟩,hvs,hp,hvs.le⟩

/-- Graph node RIA-BC, nested targets: increasing
the cutoff enlarges P_s. -/
theorem riaBc_cut_mono {d K uIn s t : ℝ} (hst : s ≤ t) :
    regionCut d K uIn s ⊆ regionCut d K uIn t :=
  fun _ hp => ⟨hp.1,hp.2.trans hst⟩

/-- Graph node RIA-BC, local exhaustion: the portion
v<s is relatively open in Region I and contained in P_s. -/
theorem riaBc_cut_open (d K uIn s : ℝ) :
    IsOpen {p : ℝ × ℝ | p.2 < s} ∧
      regionK d K uIn ∩ {p | p.2 < s} ⊆ regionCut d K uIn s :=
  ⟨isOpen_lt continuous_snd continuous_const,fun p hp => ⟨hp.1,(show p.2 < s from hp.2).le⟩⟩

end CriticalCollapse.Riabc272
