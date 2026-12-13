module

public import CriticalCollapse.Proofs.Eps290.InteriorLapse
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.LocexRi184.Scaling

@[expose] public section
namespace CriticalCollapse.Eps290
open Set

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L788–795, L2311–2317, L2342): the source logarithmic lapse ODE
implies the quotient-lapse Raychaudhuri equation for one-dimensional cone data. -/
theorem coneLogGamma_derivative {a eps : ℝ} {r phi OmegaSq : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Ico a 0))
    (hOmega : ∀ x ∈ Ico a 0, 0 < OmegaSq x)
    (hrv : ∀ x ∈ Ico a 0, 0 < derivWithin r (Ico a 0) x)
    (hODE : ∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaSq t))
      (interiorLapseCoefficient a eps r phi x) (Ico a 0) x) :
    ∀ x ∈ Ico a 0,
      HasDerivWithinAt (fun t => Real.log (OmegaSq t / derivWithin r (Ico a 0) t))
        (r x * ((1 - eps) * derivWithin phi (Ico a 0) x)^2 / derivWithin r (Ico a 0) x)
          (Ico a 0) x := by
  have hI := uniqueDiffOn_Ico a 0
  have hrd : ContDiffOn ℝ 1 (derivWithin r (Ico a 0)) (Ico a 0) :=
    hr.derivWithin hI (by norm_num)
  intro x hx
  have hd := ((hrd.differentiableOn (by norm_num) x hx).hasDerivWithinAt).log (hrv x hx).ne'
  have heq : ∀ t ∈ Ico a 0,
      Real.log (OmegaSq t / derivWithin r (Ico a 0) t) =
        Real.log (OmegaSq t) - Real.log (derivWithin r (Ico a 0) t) :=
    fun t ht => Real.log_div (hOmega t ht).ne' (hrv t ht).ne'
  have h := ((hODE x hx).sub hd).congr heq (heq x hx)
  convert h using 1
  unfold interiorLapseCoefficient
  field_simp
  ring

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L2311–2317, L2342): actual positive lapse ODE solutions obey the
source scaling identity. A perturbed spacetime solution is not needed to
compute its characteristic-data lapse. -/
theorem gammaFormulaOnCEps_of_characteristicODEs {a eps : ℝ} (_ha : a < 0)
    {r phi OmegaSq OmegaEpsSq : ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (Ico a 0))
    (hOmega : ∀ x ∈ Ico a 0, 0 < OmegaSq x)
    (hOmegaEps : ∀ x ∈ Ico a 0, 0 < OmegaEpsSq x)
    (hrv : ∀ x ∈ Ico a 0, 0 < derivWithin r (Ico a 0) x)
    (hODE : ∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaSq t))
      (interiorLapseCoefficient a 0 r phi x) (Ico a 0) x)
    (hODEEps : ∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaEpsSq t))
      (interiorLapseCoefficient a eps r phi x) (Ico a 0) x)
    (hbase : OmegaSq a = 1) (hbaseEps : OmegaEpsSq a = 1)
    (hrbase : derivWithin r (Ico a 0) a = 1 / 2) :
    ∀ v ∈ Ico a 0,
      Real.log (OmegaEpsSq v / derivWithin r (Ico a 0) v) =
        (1 - eps)^2 * Real.log (OmegaSq v / derivWithin r (Ico a 0) v) +
          eps * (2 - eps) * Real.log 2 := by
  intro v hv
  let D : GammaCe.NonCollapsingConeTrace a v eps := {
    OmegaSq := OmegaSq
    OmegaEpsSq := OmegaEpsSq
    radius := r
    radiusEps := r
    dRadius := derivWithin r (Ico a 0)
    dRadiusEps := derivWithin r (Ico a 0)
    dPhi := derivWithin phi (Ico a 0)
    dPhiEps := fun x => (1 - eps) * derivWithin phi (Ico a 0) x
    hle := hv.1
    hOmegaPos := fun x hx => hOmega x ⟨hx.1, hx.2.trans_lt hv.2⟩
    hOmegaEpsPos := fun x hx => hOmegaEps x ⟨hx.1, hx.2.trans_lt hv.2⟩
    hdRadiusPos := fun x hx => hrv x ⟨hx.1, hx.2.trans_lt hv.2⟩
    hdRadiusEpsPos := fun x hx => hrv x ⟨hx.1, hx.2.trans_lt hv.2⟩
    hradius := fun _ _ => rfl
    hdRadius := fun _ _ => rfl
    hscale := fun _ _ => rfl
    hbase := fun x hx => by
      have hd := (coneLogGamma_derivative hr hOmega hrv hODE x ⟨hx.1, hx.2.trans_lt hv.2⟩).mono
        (fun (t : ℝ) (ht : t ∈ Icc a v) => ⟨ht.1, ht.2.trans_lt hv.2⟩)
      simpa only [sub_zero, one_mul] using hd
    hperturbed := fun x hx =>
      (coneLogGamma_derivative hr hOmegaEps hrv hODEEps x ⟨hx.1, hx.2.trans_lt hv.2⟩).mono
        (fun (t : ℝ) (ht : t ∈ Icc a v) => ⟨ht.1, ht.2.trans_lt hv.2⟩)
    hOmegaVertex := hbase
    hOmegaEpsVertex := hbaseEps
    hdRadiusVertex := hrbase }
  exact GammaCe.gammaFormulaOnCEps_actual D v ⟨hv.1, le_rfl⟩

/-- Graph node P:region-i-epsilon-proposition#difference-with-gar-on-c-eps
(source L2509–2512): all three differences directly for characteristic data
whose lapses solve the prescribed ODEs. Radius/scalar data are precisely
the assignments of Definition 6.1; no future-solution regularity is assumed. -/
theorem differenceWithGarOnCEps_of_characteristicODEs {a eps c : ℝ} (ha : a < 0)
    {r phi OmegaSq OmegaEpsSq : ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (Ico a 0))
    (hOmega : ∀ x ∈ Ico a 0, 0 < OmegaSq x)
    (hOmegaEps : ∀ x ∈ Ico a 0, 0 < OmegaEpsSq x)
    (hrv : ∀ x ∈ Ico a 0, 0 < derivWithin r (Ico a 0) x)
    (hODE : ∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaSq t))
      (interiorLapseCoefficient a 0 r phi x) (Ico a 0) x)
    (hODEEps : ∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaEpsSq t))
      (interiorLapseCoefficient a eps r phi x) (Ico a 0) x)
    (hbase : OmegaSq a = 1) (hbaseEps : OmegaEpsSq a = 1)
    (hrbase : derivWithin r (Ico a 0) a = 1 / 2) :
    ∀ v ∈ Ico a 0,
      r v - garfinkleR (a, v) = r v - garfinkleR (a, v) ∧
      Real.log (OmegaEpsSq v / derivWithin r (Ico a 0) v) -
        Real.log (garfinkleGamma ((1 - eps) * c) (a, v)) =
        (1 - eps)^2 * (Real.log (OmegaSq v / derivWithin r (Ico a 0) v) -
          Real.log (garfinkleGamma c (a, v))) ∧
      (1 - eps) * phi v - garfinklePhi ((1 - eps) * c) (a, v) =
        (1 - eps) * (phi v - garfinklePhi c (a, v)) := by
  intro v hv
  have hp : (a, v) ∈ garfinkleDomain := ⟨hv.1, hv.2⟩
  obtain ⟨_, hg, hphe⟩ := LocexRi184.regionIEpsilonProposition_garfinkleCScaling c eps (a, v) hp
  have hgpos : 0 < garfinkleGamma c (a, v) := by
    rw [LocexRi184.garfinkleGamma_eq c hp]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  have hlogg : Real.log (garfinkleGamma ((1 - eps) * c) (a, v)) =
      eps * (2 - eps) * Real.log 2 + (1 - eps)^2 * Real.log (garfinkleGamma c (a, v)) := by
    rw [hg, Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (Real.rpow_pos_of_pos hgpos _).ne', Real.log_rpow (by norm_num), Real.log_rpow hgpos]
  have hlog := gammaFormulaOnCEps_of_characteristicODEs ha hr hOmega hOmegaEps hrv hODE hODEEps
    hbase hbaseEps hrbase v hv
  refine ⟨rfl, ?_, ?_⟩
  · rw [hlog, hlogg]
    ring
  · rw [hphe]
    ring

end CriticalCollapse.Eps290
