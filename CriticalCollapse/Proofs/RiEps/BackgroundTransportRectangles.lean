module

public import CriticalCollapse.Proofs.RiEps.GraphRectangles
public import CriticalCollapse.Proofs.Ri211.Region

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull Ri211

/-- RIE-HU U7–U8: interior points of each outgoing segment in a
background strip have closed transport rectangles. The construction
also applies at the initial cone, using nondegenerate right intervals. -/
theorem background_transport_rectangles {uIn d K u v : ℝ} (hd : 0 ≤ d)
    {O r f : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hdata : HasCenterData (regionK d K uIn) F O r f)
    (hp : (u,v) ∈ regionK d K uIn) :
    ∀ t ∈ Ioo u v, ∃ I J : Set ℝ,
      I.OrdConnected ∧ J.OrdConnected ∧ I.Nontrivial ∧
      u ∈ I ∧ t ∈ interior J ∧ I ×ˢ J ⊆ regionK d K uIn ∧
      ∀ q ∈ I ×ˢ J, r q ≠ 0 := by
  let b := u/2
  let h := fun x : ℝ => -(K*|x|^(d+2))
  have hu : u < 0 := hp.2.1
  have hub : u < b := by dsimp [b]; linarith only [hu]
  have hb : b < 0 := div_neg_of_neg_of_pos hu (by norm_num)
  have hh : Continuous h := (continuous_const.mul
    (continuous_abs.rpow_const (fun _ => Or.inr (by linarith only [hd] : 0 ≤ d+2)))).neg
  intro t ht
  obtain ⟨I,J,hI,hJ,hIn,huI,htJ,hsub,hsep⟩ :=
    graphStrip_closed_rectangle (hp.1.trans_lt hub) hh ⟨hp.1,hub.le⟩
      ht.1 (ht.2.trans_le hp.2.2.2)
  have hsub' : I ×ˢ J ⊆ regionK d K uIn := by
    intro q hq
    have hq' := hsub hq
    exact ⟨hq'.1,hq'.2.1.trans_lt hb,hq'.2.2.1,hq'.2.2.2⟩
  refine ⟨I,J,hI,hJ,hIn,huI,htJ,hsub',?_⟩
  intro q hq hr
  exact (hsep q hq).ne ((hdata.1 q (hsub' hq)).2.mp hr)

end CriticalCollapse.RiEps
