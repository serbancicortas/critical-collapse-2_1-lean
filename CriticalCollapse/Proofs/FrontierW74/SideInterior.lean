module

public import CriticalCollapse.Proofs.FrontierW74.OpenSideChart
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §3.4). A continuous,
strictly increasing outgoing chart carries an interior point of the
physical side to an interior point of its corrected image. -/
theorem rr64b2Sides_interiorInOutgoingChart {S : Set (ℝ × ℝ)} {J : Set ℝ} {g : ℝ → ℝ}
    (hRange : MapsTo Prod.snd S J) (hg : ContinuousOn g J) (hm : StrictMonoOn g J) :
    let F := fun p : ℝ × ℝ => (p.1,g p.2)
    MapsTo F (interior S) (interior (F '' S)) := by
  intro F p hp
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let l := p.2-δ/2
  let b := p.2+δ/2
  have hlb : l < b := by dsimp only [l,b]; linarith
  have hSub : Icc l b ⊆ J := by
    intro y hy
    have hy₁ : p.2-δ/2 ≤ y := hy.1
    have hy₂ : y ≤ p.2+δ/2 := hy.2
    have hyS : (p.1,y) ∈ S := interior_subset (hBall (by
      simp only [Metric.mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff]
      refine ⟨hδ,abs_lt.mpr ⟨?_,?_⟩⟩
      · exact (show -δ < -δ/2 by linarith).trans_le (by linarith only [hy₁])
      · exact (show y-p.2 ≤ δ/2 by linarith only [hy₂]).trans_lt (by linarith)))
    exact hRange hyS
  have hgl : g l < g p.2 := hm (hSub ⟨le_rfl,hlb.le⟩) (hRange (interior_subset hp))
    (by dsimp only [l]; linarith)
  have hgb : g p.2 < g b := hm (hRange (interior_subset hp)) (hSub ⟨hlb.le,le_rfl⟩)
    (by dsimp only [b]; linarith)
  let O := Metric.ball p.1 δ ×ˢ Ioo (g l) (g b)
  have hO : IsOpen O := Metric.isOpen_ball.prod isOpen_Ioo
  have hpO : F p ∈ O := ⟨Metric.mem_ball_self hδ,hgl,hgb⟩
  apply interior_maximal _ hO hpO
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  have hImage := (hg.mono hSub).image_Ioo_of_strictMonoOn hlb.le (hm.mono hSub)
  obtain ⟨y,hy,rfl⟩ : z ∈ g '' Ioo l b := hImage ▸ hz
  refine ⟨(x,y),interior_subset (hBall ?_),rfl⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨hx,?_⟩
  change dist y p.2 < δ
  rw [Real.dist_eq,abs_lt]
  have hy₁ : p.2-δ/2 < y := hy.1
  have hy₂ : y < p.2+δ/2 := hy.2
  exact ⟨by linarith only [hy₁,hδ],by linarith only [hy₂,hδ]⟩

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §3.4). Interior
accumulation on the physical side persists throughout its corrected
image, including the matching curve and the outgoing edge. -/
theorem rr64b2Sides_closureInteriorInOutgoingChart {S : Set (ℝ × ℝ)} {J : Set ℝ} {g : ℝ → ℝ}
    (hS : S ⊆ closure (interior S))
    (hRange : MapsTo Prod.snd S J) (hg : ContinuousOn g J) (hm : StrictMonoOn g J) :
    let F := fun p : ℝ × ℝ => (p.1,g p.2)
    F '' S ⊆ closure (interior (F '' S)) := by
  intro F q hq
  obtain ⟨p,hp,rfl⟩ := hq
  have hF : ContinuousOn F S := continuousOn_fst.prodMk (hg.comp continuousOn_snd hRange)
  exact ((hF p hp).mono interior_subset).mem_closure (hS hp)
    (rr64b2Sides_interiorInOutgoingChart hRange hg hm)

end CriticalCollapse.FrontierW74
