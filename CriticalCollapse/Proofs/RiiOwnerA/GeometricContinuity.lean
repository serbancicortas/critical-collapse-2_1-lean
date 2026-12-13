module

public import CriticalCollapse.Proofs.Rii283.DifferenceRegularity
public import CriticalCollapse.Proofs.Rii283.CurveInputs
public import CriticalCollapse.Proofs.Mixed204.ExpFactor
public import CriticalCollapse.Proofs.Rii153.GammaSmooth
public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2): continuity of the frozen
approximate lapse on its entire Region II carrier. -/
theorem approximate_lapse_continuous {c Λ uIn : ℝ}
    (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) :
    ContinuousOn (gammaA c Λ) (regionII c Λ uIn) := by
  have hcn : c ≠ 0 := by intro h; simp [h] at hc
  have hmap : regionII c Λ uIn ⊆
      {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ p.1 ≤ RiiX2.curveU |Λ| (c ^ 2) p.2} := by
    intro p hp
    refine ⟨hp.2.1, hp.2.2.2, ?_⟩
    rw [← Mixed204.uCurve_eq_curveU hΛ.ne hc hp.2.2.2]
    exact (Riixi300.xi_vCurve_le_iff_le_uCurve hcn hΛ hp.2.1 hp.2.2.2).1 hp.2.2.1
  have H := (Rii153.riiGa_smooth (abs_pos.mpr hΛ.ne) hc hc1).continuousOn.mono hmap
  exact H.congr (fun p hp => Mixed204.gammaA_eq_rii (u := p.1) hΛ.ne hc hp.2.2.2)

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2, F-RIA-2 analogue): both
truncated geometric bootstrap functionals are continuous for the actual
solution. The truncation makes the denominator positive before sublevel bounds
are known. All derivatives are within the actual solution carrier D. -/
theorem geometric_bootstrap_functionals_continuous {c Λ uIn : ℝ}
    (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hSD : S ⊆ D) (hS : S ⊆ regionII c Λ uIn) :
    ContinuousOn (fun p => |p.1| ^ (-(2 - alphaC c) / 2) *
      (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ)) *
      |Ω2 p / max (partialV D r p) (1 / 8) - gammaA c Λ p|) S ∧
    ContinuousOn (fun p => |p.1| ^ (-(2 - alphaC c) / 2) *
      (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))⁻¹ *
      |partialV D r p - dvRA c Λ p|) S := by
  have hwU (a : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ a) S :=
    continuousOn_fst.abs.rpow_const (fun p hp => Or.inl (abs_ne_zero.mpr (hS hp).2.1.ne))
  have hwV (a : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.2| ^ a) S :=
    continuousOn_snd.abs.rpow_const (fun p hp => Or.inl (abs_ne_zero.mpr (hS hp).2.2.2.ne))
  have hrv := (contDiffOn_partialV (n := 2) hSol.2.2.2.1 hSol.2.1).continuousOn.mono hSD
  have hmax : ContinuousOn (fun p => max (partialV D r p) (1 / 8)) S := hrv.sup continuousOn_const
  have hmax0 (p : ℝ × ℝ) : max (partialV D r p) (1 / 8 : ℝ) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (le_max_right _ _)).ne'
  have hga := (approximate_lapse_continuous hc hc1 hΛ).mono hS
  have hda := Rii283.dvRA_contDiffOn.continuousOn.mono hS
  have hquot := (hSol.2.2.1.continuousOn.mono hSD).div hmax (fun p _ => hmax0 p)
  have hweight : ContinuousOn (fun p : ℝ × ℝ =>
      (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))⁻¹) S := by
    apply (continuousOn_const.add ((hwU _).mul (hwV _))).inv₀
    intro p hp
    exact (by positivity : (0 : ℝ) < 1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)).ne'
  exact ⟨((hwU _).mul (((hwV _).mul (hwU _)).add (continuousOn_fst.abs.pow 2))).mul
      (hquot.sub hga).abs,
    ((hwU _).mul hweight).mul (hrv.sub hda).abs⟩

end CriticalCollapse.RiiOwnerA
