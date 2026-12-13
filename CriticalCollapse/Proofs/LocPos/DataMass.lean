module

public import CriticalCollapse.Proofs.Gt06b.GT06
public import CriticalCollapse.Proofs.Elem.DataMass

@[expose] public section

namespace CriticalCollapse.LocPos

open Set MeasureTheory

/-- Graph node MG-DATA-MASS: the incoming radius partial
on the initial cone is obtained by integrating the radius wave equation. -/
theorem mgDataMass_conePartialU {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {v : ℝ} (hv : v ∈ Icc 0 (2 * R)) :
    partialU D r (0, v) = -1 / 2 - |Λ| *
      ∫ s in (0 : ℝ)..(v / 2), Elem.dataOmega2 R φd s * s := by
  have hs := h.2.2.2.2.2.1
  have huniq := hs.2.1
  have hr : ContDiffOn ℝ 2 r D :=
    hs.2.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)
  have hru : ContDiffOn ℝ 1 (partialU D r) D :=
    DoubleNull.contDiffOn_partialU (n := 1) hr huniq
  have hseg : ∀ s ∈ Icc 0 (2 * R), (0, s) ∈ D :=
    fun s hs => h.2.2.2.2.1 ⟨rfl, hs.1, hs.2⟩
  have hcorner : partialU D r (0, 0) = -1 / 2 := by
    have hc := BPIds2.gt04_centre_firstOrder
      (BPIds2.gt04_regularCentre_of_isDevelopment h)
      (hseg 0 ⟨le_rfl, by linarith [h.1]⟩)
    have hv0 := Gt06b.gt06_coneRadiusDerivative h
      (show (0 : ℝ) ∈ Icc 0 (2 * R) from ⟨le_rfl, by linarith [h.1]⟩)
    linarith [hc.1]
  let f : ℝ → ℝ := fun s => partialU D r (0, s)
  let g : ℝ → ℝ := fun s => Λ / 4 * Ω2 (0, s) * s
  have hf : ContDiffOn ℝ 1 f (Icc 0 (2 * R)) :=
    hru.comp (contDiffOn_const.prodMk contDiffOn_id) hseg
  have hg : ContinuousOn g (Icc 0 (2 * R)) := by
    have hΩ := hs.2.2.1.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hseg
    exact (continuousOn_const.mul hΩ).mul continuousOn_id
  have hderiv : ∀ s ∈ Ioo 0 v, HasDerivAt f (g s) s := by
    intro s hs'
    have hsi : s ∈ Icc 0 (2 * R) := ⟨hs'.1.le, hs'.2.le.trans hv.2⟩
    have hd := ((hf s hsi).differentiableWithinAt (by norm_num)).hasDerivWithinAt
    have htrace := Gt06b.gt06_partialV_eq_derivWithin_trace
      (uniqueDiffOn_Icc (by linarith [h.1]) s hsi) hru hsi hseg
    have hcomm := DoubleNull.partialU_partialV_comm hr huniq (hseg s hsi)
      (DoubleNull.mem_closure_interior_of_isDevelopment h (hseg s hsi))
    have hwr := (hs.2.2.2.2.2.2 (0, s) (hseg s hsi)).2.1
    have hrad := (Gt06b.gt06_coneRadiusAndScalar h (p := (0, s)) ⟨rfl, hsi.1, hsi.2⟩).1
    have hdval : derivWithin f (Icc 0 (2 * R)) s = g s := by
      rw [← htrace, ← hcomm]
      dsimp [g]
      rw [hrad] at hwr
      nlinarith [hwr]
    rw [hdval] at hd
    exact hd.hasDerivAt (Icc_mem_nhds hs'.1 (hs'.2.trans_le hv.2))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1
    (hf.continuousOn.mono (Icc_subset_Icc le_rfl hv.2)) hderiv
    ((hg.mono (by simpa [uIcc_of_le hv.1] using
      (Icc_subset_Icc (a₁ := (0 : ℝ)) le_rfl hv.2))).intervalIntegrable)
  have hchange : (∫ s in (0 : ℝ)..v, g s) = Λ *
      ∫ s in (0 : ℝ)..(v / 2), Elem.dataOmega2 R φd s * s := by
    have hc := intervalIntegral.integral_comp_mul_right (f := g)
      (a := 0) (b := v / 2) (c := 2) (by norm_num)
    rw [show (0 : ℝ) * 2 = 0 by ring, show v / 2 * 2 = v by ring] at hc
    have hc' : (∫ s in (0 : ℝ)..(v / 2), g (s * 2)) =
        (1 / 2) * ∫ s in (0 : ℝ)..v, g s := by
      simpa only [smul_eq_mul, one_div] using hc
    calc
      _ = ∫ s in (0 : ℝ)..(v / 2), 2 * g (s * 2) := by
        rw [intervalIntegral.integral_const_mul, hc']; ring
      _ = ∫ s in (0 : ℝ)..(v / 2), Λ * (Elem.dataOmega2 R φd s * s) := by
        apply intervalIntegral.integral_congr
        intro s hs'
        have hsi : s * 2 ∈ Icc 0 (2 * R) := by
          rw [uIcc_of_le (by linarith [hv.1])] at hs'
          constructor <;> nlinarith [hs'.1, hs'.2, hv.2]
        have hΩ := Gt06b.gt06_coneOmegaFormula h hsi
        dsimp [g]
        rw [hΩ]
        simp only [show s * 2 / 2 = s by ring]
        unfold Elem.dataOmega2
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  rw [hchange] at hint
  dsimp [f] at hint
  rw [hcorner] at hint
  rw [abs_of_neg hΛ]
  linarith

/-- Graph node MG-DATA-MASS: every development has the
forced cone lapse, incoming radius derivative, and data mass, including both endpoints. -/
theorem mgDataMass {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (_hφd : ContDiffOn ℝ 3 φd (Icc 0 R))
    (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {v : ℝ} (hv : v ∈ Icc 0 (2 * R)) :
    Ω2 (0, v) = Elem.dataOmega2 R φd (v / 2) ∧
    partialU D r (0, v) = -1 / 2 - |Λ| *
      ∫ s in (0 : ℝ)..(v / 2), Elem.dataOmega2 R φd s * s ∧
    hawkingMass Λ D Ω2 r (0, v) = Elem.dataMass Λ R φd (v / 2) := by
  have hΩ := Gt06b.gt06_coneOmegaFormula h hv
  change Ω2 (0, v) = Elem.dataOmega2 R φd (v / 2) at hΩ
  have hu := mgDataMass_conePartialU hΛ h hv
  refine ⟨hΩ, hu, ?_⟩
  have hr := (Gt06b.gt06_coneRadiusAndScalar h (p := (0, v)) ⟨rfl, hv.1, hv.2⟩).1
  have hv' := Gt06b.gt06_coneRadiusDerivative h hv
  unfold hawkingMass Elem.dataMass
  rw [hΩ, hu, hv', hr, abs_of_neg hΛ]
  ring

end CriticalCollapse.LocPos
