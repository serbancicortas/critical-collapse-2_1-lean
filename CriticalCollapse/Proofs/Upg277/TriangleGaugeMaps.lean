module

public import CriticalCollapse.Proofs.Upg277.DiagonalTensorBounds
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b

/-- Graph node C3-UPG(iv), actual diagonal triangle inclusion
(603–608): an increasing source chart with
centre value zero and the source reach inequality maps the whole
closed rho-t restart triangle into the centre-gauge triangle. -/
theorem c3Upg_diagonal_triangle_mapsTo {u b V δ : ℝ} {G Gi : ℝ → ℝ} {I I' : Set ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi I I') (hbox : Icc u b ⊆ I)
    (hG0 : G u=0) (hreach : G b ≤ V) (hVδ : V ≤ δ) :
    MapsTo (diagonalGaugeRhoT G) (rhoTDomain (centreTriangle u b)) (deltaJ 0 δ) := by
  intro q hq
  change u ≤ q.2-q.1 ∧ q.2-q.1 ≤ q.2+q.1 ∧ q.2+q.1 ≤ b at hq
  have hu : q.2-q.1 ∈ Icc u b := ⟨hq.1,hq.2.1.trans hq.2.2⟩
  have hv : q.2+q.1 ∈ Icc u b := ⟨hq.1.trans hq.2.1,hq.2.2⟩
  have hub : u ≤ b := hu.1.trans hu.2
  have hulo : 0 ≤ G (q.2-q.1) := by
    rw [← hG0]
    exact hG.strictMonoOn.monotoneOn (hbox ⟨le_rfl,hub⟩) (hbox hu) hu.1
  have hvhi : G (q.2+q.1) ≤ δ :=
    (hG.strictMonoOn.monotoneOn (hbox hv) (hbox ⟨hub,le_rfl⟩) hv.2).trans (hreach.trans hVδ)
  have huv : G (q.2-q.1) ≤ G (q.2+q.1) := hG.strictMonoOn.monotoneOn (hbox hu) (hbox hv) hq.2.1
  change 0 ≤ (G (q.2+q.1)-G (q.2-q.1))/2 ∧
    (G (q.2+q.1)-G (q.2-q.1))/2 ≤ δ/2 ∧
    0+(G (q.2+q.1)-G (q.2-q.1))/2 ≤ (G (q.2+q.1)+G (q.2-q.1))/2 ∧
    (G (q.2+q.1)+G (q.2-q.1))/2 ≤ 0+δ-(G (q.2+q.1)-G (q.2-q.1))/2
  exact ⟨by linarith only [huv],by linarith only [hulo,hvhi],by linarith only [hulo],by linarith only [hvhi]⟩

end CriticalCollapse.Upg277
