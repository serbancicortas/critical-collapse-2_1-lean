module

public import CriticalCollapse.Proofs.Mgh1o297.CutoffFubini
public import CriticalCollapse.Proofs.Mgp282.ScalarCalculus
public import CriticalCollapse.Proofs.Mgp282.Wave

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSI-SOURCE#sharp`, H4MG-CLOSE L187–188: the exact
third-radial-jet formula for γ̄∂r³φ in terms of Ψ and its first radial jet,
proved from B1 and its classical radial derivative on the off-centre chart. -/
theorem source_third_jet_offCentre {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    let S := deltaP a \ centerLine
    let U := BondiS210.bondiImage D r S
    let X := BondiS210.bondiX D r φ S
    let w := BondiS210.bondiW D r φ S
    let gb := BondiS210.bondiGamBar D r S
    let ps := psi U w
    ∀ q ∈ U,
      gb q * partialV U (partialV U X) q =
        2 * q.2 ^ (-3 / 2 : ℝ) * partialV U ps q -
        4 * q.2 ^ (-5 / 2 : ℝ) * ps q -
        2 * (w q - gb q * X q) / q.2 ^ 2 -
        partialV U (partialV U gb) q * X q -
        2 * partialV U gb q * partialV U X q := by
  dsimp only
  let S := deltaP a \ centerLine
  let U := BondiS210.bondiImage D r S
  let X := BondiS210.bondiX D r φ S
  let w := BondiS210.bondiW D r φ S
  let gb := BondiS210.bondiGamBar D r S
  have hSU := Mixed204.deltaT_uniqueDiffOn ha
  have hU := BondiS210.bondiImage_uniqueDiffOn hΛ hd hSU hDp (deltaP_past (R := R)) hv
  obtain ⟨_,hX,hXr,_,hw,hwr,_,_,_,hgb,_,_⟩ :=
    BondiS210.mgW3vBondiForms hΛ hd hf hDp (deltaP_past (R := R)) hv hSU
  have hg2 := (mgPsiRegStepA_geometry hΛ hd hDp (deltaP_past (R := R)) hv hSU).1
  have hgr := (DoubleNull.contDiffOn_partialV (n := 1) hg2 hU).differentiableOn (by norm_num)
  have hφsource : ContDiffOn ℝ 2 φ S :=
    (hd.2.2.2.2.2.1.2.2.2.2.1.of_le (by exact_mod_cast hd.2.2.2.2.2.1.1)).mono (fun p hp => hDp hp.1)
  have hXu : ∀ q ∈ U, partialU U X q = partialV U w q :=
    bondi_partials_commute hΛ hd hDp (deltaP_past (R := R)) hv hSU hφsource
  have hr : ∀ q ∈ U, 0 < q.2 := by
    rintro _ ⟨p,hp,rfl⟩
    have hz := hd.2.2.2.2.2.2.1 p (hDp hp.1)
    exact lt_of_le_of_ne hz.1 (fun he => hp.2 (hz.2.mp he.symm))
  have hWave : ∀ q ∈ U, 2 * q.2 * partialV U w q + w q -
      (gb q * X q + q.2 * partialV U gb q * X q + q.2 * gb q * partialV U X q) = 0 := by
    intro q hq
    have hb := Mgp282.bondi_wave hΛ hd hSU hDp (deltaP_past (R := R)) hv q hq (hr q hq)
    rw [hXu q hq,radial_flux (hU q hq) (hgb.1 q hq) (hX.1 q hq)] at hb
    have hn := (hr q hq).ne'
    field_simp at hb
    nlinarith only [hb]
  have hrad := wave_radialDerivative hU hgb.1 hgr hX.1 hXr.1 hw.1 hwr.1 hWave
  intro q hq
  have hR := hrad q hq
  have hW := hWave q hq
  rw [psi_partialV (hU q hq) (hwr.1 q hq)]
  dsimp only [psi]
  have hp1 : q.2 ^ (-3 / 2 : ℝ) * q.2 ^ (1 / 2 : ℝ) = (q.2)⁻¹ := by
    rw [← Real.rpow_add (hr q hq)]; norm_num [Real.rpow_neg_one]
  have hp2 : q.2 ^ (-3 / 2 : ℝ) * q.2 ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add (hr q hq)]; norm_num [Real.rpow_neg_one]
  have hp3 : q.2 ^ (-5 / 2 : ℝ) * q.2 ^ (3 / 2 : ℝ) = (q.2)⁻¹ := by
    rw [← Real.rpow_add (hr q hq)]; norm_num [Real.rpow_neg_one]
  have hn := (hr q hq).ne'
  calc
    _ = 2 * partialV U (partialV U w) q - partialV U w q / q.2 -
        2 * (w q - gb q * X q) / q.2 ^ 2 -
        partialV U (partialV U gb) q * X q -
        2 * partialV U gb q * partialV U X q := by
      dsimp only [U,gb,X,w,S] at hR hW ⊢
      field_simp at hR hW ⊢
      linear_combination -q.2 * hR + 2 * hW
    _ = _ := by
      simp only [mul_add]
      have hh1 := hp1
      have hh2 := hp2
      have hh3 := hp3
      calc
        _ = 2 * (q.2 ^ (-3 / 2 : ℝ) * q.2 ^ (1 / 2 : ℝ)) * (3 / 2 * partialV U w q) +
            2 * (q.2 ^ (-3 / 2 : ℝ) * q.2 ^ (3 / 2 : ℝ)) * partialV U (partialV U w) q -
            4 * (q.2 ^ (-5 / 2 : ℝ) * q.2 ^ (3 / 2 : ℝ)) * partialV U w q -
            2 * (w q - gb q * X q) / q.2 ^ 2 -
            partialV U (partialV U gb) q * X q -
            2 * partialV U gb q * partialV U X q := by rw [hh1,hh2,hh3]; ring
        _ = _ := by ring

end CriticalCollapse.MgEndB
