module

public import CriticalCollapse.Proofs.Spb235.Common

@[expose] public section

namespace CriticalCollapse.Spn249
open Set Filter Topology Geom

/-- Graph node SPB-R0#neighbourhood-monotone (step 2 (iii)).
Standing `Λ < 0 C³`: `D` a maximal classical `C³`
development. Hypotheses as in SPB-R0#small-r-point-near-q: `x ∈ D` with `D ∩ {u > u_x, v > v_x}`
trapped (SPB-TN: `∂_v r < 0` there), `q` with `q ≫ y'`, `σ > 0`, `δ`, and
`y' ∈ D` with `y' ≪ q`, `r(y') < δ`, `u_x < u_{y'}`, `max (v_x, u_q + σ/2) < v_{y'}`;
`N := {(u,v) : u_{y'} < u < u_q + σ/2, v > v_{y'}}`. Conclusion: `N` is open and contains `q`;
and for every `p ∈ D ∩ N` the segments `(u, v_{y'})`, `u_{y'} ≤ u ≤ u_p`, and `(u_p, v)`,
`v_{y'} ≤ v ≤ v_p`, lie in `P(p) ⊆ D`, `r` is non-increasing along the first (GT-08(b)) and along
the second (trapped), and `0 ≤ r(p) ≤ r(y') < δ`. (The source's hypotheses that `q` lies in `G`
and the `u_e`, `b_Γ` data are not needed here, so are omitted.) -/
theorem spbR0_neighbourhoodMonotone {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {x q y' : ℝ × ℝ} {σ δ : ℝ} (hσ : 0 < σ)
    (htrap : ∀ p ∈ D, x.1 < p.1 → x.2 < p.2 → partialV D r p < 0)
    (hy'D : y' ∈ D) (hy1 : y'.1 < q.1) (hy2 : y'.2 < q.2) (hry : r y' < δ)
    (hx1 : x.1 < y'.1) (hx2 : max x.2 (q.1 + σ / 2) < y'.2)
    {N : Set (ℝ × ℝ)} (hN : N = {p | y'.1 < p.1 ∧ p.1 < q.1 + σ / 2 ∧ y'.2 < p.2}) :
    IsOpen N ∧ q ∈ N ∧
    ∀ p ∈ D ∩ N,
      (∀ u ∈ Icc y'.1 p.1, ((u, y'.2) : ℝ × ℝ) ∈ pastBox rIn p ∧ ((u, y'.2) : ℝ × ℝ) ∈ D) ∧
      (∀ v ∈ Icc y'.2 p.2, ((p.1, v) : ℝ × ℝ) ∈ pastBox rIn p ∧ ((p.1, v) : ℝ × ℝ) ∈ D) ∧
      AntitoneOn (fun u => r (u, y'.2)) (Icc y'.1 p.1) ∧
      AntitoneOn (fun v => r (p.1, v)) (Icc y'.2 p.2) ∧
      0 ≤ r p ∧ r p ≤ r y' ∧ r p < δ := by
  have hd := hm.1
  have hx2' := max_lt_iff.1 hx2
  have hyT : y' ∈ domainOfDependence rIn := hd.2.1 hy'D
  refine ⟨?_, ?_, ?_⟩
  · rw [hN]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_const continuous_snd))
  · rw [hN]
    exact ⟨hy1, by linarith, hy2⟩
  · rintro p ⟨hpD, hpN⟩
    rw [hN] at hpN
    obtain ⟨hp1, hp2, hp3⟩ := hpN
    have hpT : p ∈ domainOfDependence rIn := hd.2.1 hpD
    have hup : p.1 < y'.2 := by linarith
    have hseg1 : ∀ u ∈ Icc y'.1 p.1, ((u, y'.2) : ℝ × ℝ) ∈ pastBox rIn p ∧
        ((u, y'.2) : ℝ × ℝ) ∈ D := by
      intro u hu
      have hT : ((u, y'.2) : ℝ × ℝ) ∈ domainOfDependence rIn :=
        ⟨le_trans hyT.1 hu.1, by simp only; linarith [hu.2], hyT.2.2⟩
      exact ⟨⟨hT, hu.2, hp3.le⟩, hd.2.2.2.1 p hpD _ hT hu.2 hp3.le⟩
    have hseg2 : ∀ v ∈ Icc y'.2 p.2, ((p.1, v) : ℝ × ℝ) ∈ pastBox rIn p ∧
        ((p.1, v) : ℝ × ℝ) ∈ D := by
      intro v hv
      have hT : ((p.1, v) : ℝ × ℝ) ∈ domainOfDependence rIn :=
        ⟨hpT.1, by simp only; linarith [hv.1], le_trans hv.2 hpT.2.2⟩
      exact ⟨⟨hT, le_rfl, hv.2⟩, hd.2.2.2.1 p hpD _ hT le_rfl hv.2⟩
    have hA1 : AntitoneOn (fun u => r (u, y'.2)) (Icc y'.1 p.1) :=
      Spb235.r_antitoneOn_u hd hΛ (fun s hs => (hseg1 s hs).2)
    have hA2 : AntitoneOn (fun v => r (p.1, v)) (Icc y'.2 p.2) :=
      Spb235.r_antitoneOn_v hd (fun t ht => (hseg2 t ht).2) (fun t ht =>
        (htrap _ (hseg2 t ht).2 (by simp only; linarith) (by simp only; linarith [ht.1])).le)
    have hr0 : 0 ≤ r p := (BpMon4.gt08_complete hd hΛ).2.2.1 p hpD |>.2.1
    have hle1 : r (p.1, y'.2) ≤ r y' :=
      hA1 ⟨le_rfl, hp1.le⟩ ⟨hp1.le, le_rfl⟩ hp1.le
    have hle2 : r p ≤ r (p.1, y'.2) :=
      hA2 ⟨le_rfl, hp3.le⟩ ⟨hp3.le, le_rfl⟩ hp3.le
    refine ⟨hseg1, hseg2, hA1, hA2, hr0, hle2.trans hle1, ?_⟩
    linarith
