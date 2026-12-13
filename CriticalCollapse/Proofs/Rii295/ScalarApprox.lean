module

public import Mathlib
public import CriticalCollapse.Proofs.Rii295.SourceCarriers
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.CurveC
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.ThetaA
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.RiiAux.DominatedIntervals
public import CriticalCollapse.Proofs.Rii153.RiiGa
public import CriticalCollapse.Proofs.RiiGa164.RiiGa
public import CriticalCollapse.Proofs.Mixed204.ExpFactor
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

/-!
# Scalar field approximation for `ℛ^II`

Graph node `P:main-proposition-region-ii#scalar-field-approximation-definition`
(`source/amendments/main-2026-12-04.tex`, L.1427–1438) and the pending definition-characterization
obligation `CriticalCollapse.phiACharacterization` (`Section4/PhiACharacterization.lean`).

Reuses the frozen Section 4 carriers `CriticalCollapse.thetaA`, `CriticalCollapse.phiA`, `CriticalCollapse.dvRA`, `uCurve`, `vCurve`, `CriticalCollapse.gammaA`,
`regionII`, `HasCurveCData` and the frozen within-domain derivatives `partialU`/`partialV`,
imports their source-restricted interfaces and derivative aliases from `SourceCarriers`, proves
`phiACharacterization`, and establishes the full `ContDiffOn ℝ 1` regularity and PDE/ODE
properties of `θ_a` and `φ_a` on `ℛ^II` from the landed `data-on-curve-C` trace.
-/

namespace CriticalCollapse.Rii295

open Set MeasureTheory Filter Topology
open scoped ContDiff

private lemma vCurve_neg_of_neg {c Λ u : ℝ} (hΛ : Λ < 0) (hu : u < 0) :
    vCurve c Λ u < 0 := by
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  unfold vCurve
  exact neg_neg_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))

private lemma uCurve_neg_of_neg {c Λ v : ℝ} (hc : 0 < c) (hΛ : Λ < 0) (hv : v < 0) :
    uCurve c Λ v < 0 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  rw [Mixed204.uCurve_eq_curveU hΛ.ne hc2 hv]
  exact RiiX2.curveU_neg (abs_pos.mpr hΛ.ne) hv

private lemma uCurve_mono_Iio (c Λ : ℝ) (hc : 0 < c) (hΛ : Λ < 0) :
    MonotoneOn (uCurve c Λ) (Iio 0) := by
  intro v₁ hv₁ v₂ hv₂ hle
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  have hp : 0 < 1 / (c ^ 2 + 2) := by positivity
  rw [Riid288.uCurve_eq hc2 hΛ, Riid288.uCurve_eq hc2 hΛ, neg_le_neg_iff]
  have habs : |v₂| ≤ |v₁| := by
    rw [abs_of_neg hv₁, abs_of_neg hv₂]
    linarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) habs hp.le) (Real.rpow_nonneg hK.le _)

private lemma continuous_uCurve (c Λ : ℝ) (hc : 0 < c) : Continuous (uCurve c Λ) := by
  have hα : 0 < alphaC c := by unfold alphaC; positivity
  have hexp : 0 ≤ c ^ 2 / (c ^ 2 + alphaC c) := by positivity
  unfold uCurve
  exact (continuous_const.mul ((Real.continuous_rpow_const hexp).comp continuous_abs)).neg

private lemma gammaA_continuousOn_and_pos (c : ℝ) (hc : 0 < c) (Λ : ℝ) (hΛ : Λ < 0) :
    let D_sub : Set (ℝ × ℝ) := {p | p.1 < 0 ∧ p.2 < 0 ∧ p.1 ≤ uCurve c Λ p.2}
    ContinuousOn (CriticalCollapse.gammaA c Λ) D_sub ∧ ∀ p ∈ D_sub, 0 < CriticalCollapse.gammaA c Λ p := by
  intro D_sub
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  let β := 2 - alphaC c
  let k : ℝ → ℝ := fun t => |t| ^ (c ^ 2 + 1) * Real.exp (|t| ^ β / β)
  let F : ℝ → ℝ := fun x => ∫ t in (-1 : ℝ)..x, k t
  have hk_cont : ContinuousOn k (Iio 0) := by
    have ha : ContinuousOn (fun t : ℝ => |t|) (Iio 0) := continuous_abs.continuousOn
    have hnz : ∀ t ∈ Iio (0 : ℝ), |t| ≠ 0 := fun t ht => abs_ne_zero.mpr ht.ne
    exact (ha.rpow_const (fun t ht => Or.inl (hnz t ht))).mul
      (((ha.rpow_const (fun t ht => Or.inl (hnz t ht))).div_const β).rexp)
  have hk_int : ∀ x y : ℝ, x < 0 → y < 0 → IntervalIntegrable k volume x y := by
    intro x y hx hy
    have hsub : uIcc x y ⊆ Iio 0 := fun _ ht => ht.2.trans_lt (max_lt hx hy)
    exact (hk_cont.mono hsub).intervalIntegrable
  have hF_cont : ContinuousOn F (Iio 0) := by
    intro x hx
    have hd : HasDerivAt F (k x) x :=
      intervalIntegral.integral_hasDerivAt_right (hk_int (-1) x (by norm_num) hx)
        (hk_cont.stronglyMeasurableAtFilter isOpen_Iio x hx)
        ((hk_cont x hx).continuousAt (Iio_mem_nhds hx))
    exact hd.continuousAt.continuousWithinAt
  let invG : ℝ × ℝ → ℝ := fun p =>
    (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2)) *
        Real.exp ((|uCurve c Λ p.2| ^ β - |p.1| ^ β) / β) -
      |Λ| / 4 * (|p.1| ^ (-c ^ 2) * Real.exp (-|p.1| ^ β / β) * (F p.1 - F (uCurve c Λ p.2)))
  have hinvG_eq : ∀ p ∈ D_sub, (CriticalCollapse.gammaA c Λ p)⁻¹ = invG p := by
    intro p hp
    have hs : uCurve c Λ p.2 < 0 := uCurve_neg_of_neg hc hΛ hp.2.1
    have hint1 : (∫ t in uCurve c Λ p.2..p.1,
        |t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2) * Real.exp ((|t| ^ β - |p.1| ^ β) / β)) =
        |p.1| ^ (-c ^ 2) * Real.exp (-|p.1| ^ β / β) *
          (∫ t in uCurve c Λ p.2..p.1, k t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have he : Real.exp ((|t| ^ β - |p.1| ^ β) / β) =
          Real.exp (-|p.1| ^ β / β) * Real.exp (|t| ^ β / β) := by
        rw [← Real.exp_add]
        congr 1; ring
      rw [he, Real.rpow_neg (abs_nonneg p.1)]
      dsimp [k]
      ring
    have hint2 : (∫ t in uCurve c Λ p.2..p.1, k t) = F p.1 - F (uCurve c Λ p.2) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hk_int (-1) (uCurve c Λ p.2) (by norm_num) hs)
        (hk_int (uCurve c Λ p.2) p.1 hs hp.1)
      dsimp [F]
      linarith
    simp only [CriticalCollapse.gammaA, inv_inv]
    change _ - |Λ| / 4 * (∫ t in uCurve c Λ p.2..p.1,
        |t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2) * Real.exp ((|t| ^ β - |p.1| ^ β) / β)) = _
    rw [hint1, hint2]
  have hinvG_pos : ∀ p ∈ D_sub, 0 < invG p := by
    intro p hp
    have hs : uCurve c Λ p.2 < 0 := uCurve_neg_of_neg hc hΛ hp.2.1
    have hdiff : F p.1 - F (uCurve c Λ p.2) ≤ 0 := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hk_int (-1) p.1 (by norm_num) hp.1)
        (hk_int p.1 (uCurve c Λ p.2) hp.1 hs)
      have hnonneg : 0 ≤ ∫ t in p.1..uCurve c Λ p.2, k t :=
        intervalIntegral.integral_nonneg hp.2.2 fun t _ => by
          dsimp [k]; positivity
      dsimp [F]
      linarith
    have hterm1 : 0 < (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2)) *
        Real.exp ((|uCurve c Λ p.2| ^ β - |p.1| ^ β) / β) := by
      refine mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
          (Real.rpow_pos_of_pos (abs_pos.mpr hp.1.ne) _))) (Real.exp_pos _)
    have hterm2 : |Λ| / 4 * (|p.1| ^ (-c ^ 2) * Real.exp (-|p.1| ^ β / β) *
        (F p.1 - F (uCurve c Λ p.2))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff)
    dsimp [invG]
    linarith
  have hinvG_cont : ContinuousOn invG D_sub := by
    have ha1 : ContinuousOn (fun p : ℝ × ℝ => |p.1|) D_sub :=
      (continuous_abs.comp continuous_fst).continuousOn
    have ha2 : ContinuousOn (fun p : ℝ × ℝ => |p.2|) D_sub :=
      (continuous_abs.comp continuous_snd).continuousOn
    have hn1 : ∀ p ∈ D_sub, |p.1| ≠ 0 := fun p hp => abs_ne_zero.mpr hp.1.ne
    have hs : ContinuousOn (fun p : ℝ × ℝ => uCurve c Λ p.2) D_sub :=
      ((continuous_uCurve c Λ hc).comp continuous_snd).continuousOn
    have has : ContinuousOn (fun p : ℝ × ℝ => |uCurve c Λ p.2|) D_sub :=
      continuous_abs.continuousOn.comp hs (fun _ _ => mem_univ _)
    have hns : ∀ p ∈ D_sub, |uCurve c Λ p.2| ≠ 0 := fun p hp =>
      abs_ne_zero.mpr (uCurve_neg_of_neg hc hΛ hp.2.1).ne
    have hF1 : ContinuousOn (fun p : ℝ × ℝ => F p.1) D_sub :=
      hF_cont.comp continuousOn_fst (fun _ hp => hp.1)
    have hF2 : ContinuousOn (fun p : ℝ × ℝ => F (uCurve c Λ p.2)) D_sub :=
      hF_cont.comp hs (fun _ hp => uCurve_neg_of_neg hc hΛ hp.2.1)
    have hpow1 : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ (c ^ 2)) D_sub :=
      ha1.rpow_const (fun _ _ => Or.inr hc2.le)
    have hpow2 : ContinuousOn (fun p : ℝ × ℝ => |p.2| ^ (c ^ 2)) D_sub :=
      ha2.rpow_const (fun _ _ => Or.inr hc2.le)
    have hpow1_ne : ∀ p ∈ D_sub, |p.1| ^ (c ^ 2) ≠ 0 := fun p hp =>
      (Real.rpow_pos_of_pos (abs_pos.mpr hp.1.ne) _).ne'
    have hpow1_neg : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ (-c ^ 2)) D_sub :=
      ha1.rpow_const (fun p hp => Or.inl (hn1 p hp))
    have hpow1_β : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ β) D_sub :=
      ha1.rpow_const (fun p hp => Or.inl (hn1 p hp))
    have hpows_β : ContinuousOn (fun p : ℝ × ℝ => |uCurve c Λ p.2| ^ β) D_sub :=
      has.rpow_const (fun p hp => Or.inl (hns p hp))
    exact ((continuousOn_const.mul (hpow2.div hpow1 hpow1_ne)).mul
      (((hpows_β.sub hpow1_β).div_const β).rexp)).sub
      (continuousOn_const.mul ((hpow1_neg.mul (((hpow1_β.neg).div_const β).rexp)).mul (hF1.sub hF2)))
  refine ⟨?_, ?_⟩
  · have hgam_eq : EqOn (CriticalCollapse.gammaA c Λ) (fun p => (invG p)⁻¹) D_sub := by
      intro p hp
      change CriticalCollapse.gammaA c Λ p = (invG p)⁻¹
      rw [← hinvG_eq p hp, inv_inv]
    exact (hinvG_cont.inv₀ (fun p hp => (hinvG_pos p hp).ne')).congr hgam_eq
  · intro p hp
    have hpos : 0 < (invG p)⁻¹ := inv_pos.mpr (hinvG_pos p hp)
    rwa [← hinvG_eq p hp, inv_inv] at hpos

private lemma thetaA_continuousOn_slice (c : ℝ) (hc : 0 < c) (Λ : ℝ) (hΛ : Λ < 0)
    (θC : ℝ → ℝ) (u : ℝ) (hu : u < 0) (hθ : ContinuousOn θC (Ico (vCurve c Λ u) 0)) :
    ContinuousOn (fun v' => CriticalCollapse.thetaA c Λ θC (u, v')) (Ico (vCurve c Λ u) 0) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  obtain ⟨hgamC, _⟩ := gammaA_continuousOn_and_pos c hc Λ hΛ
  let D_sub : Set (ℝ × ℝ) := {p | p.1 < 0 ∧ p.2 < 0 ∧ p.1 ≤ uCurve c Λ p.2}
  intro v₀ hv₀
  let b := v₀ / 2
  have hvb : v₀ < b := by dsimp [b]; linarith [hv₀.2]
  have hb0 : b < 0 := by dsimp [b]; linarith [hv₀.2]
  have huv_le : ∀ v' ∈ Icc (vCurve c Λ u) b, u ≤ uCurve c Λ v' := by
    intro v' hv'
    have hvc : vCurve c Λ u < 0 := vCurve_neg_of_neg hΛ hu
    have hv'0 : v' < 0 := hv'.2.trans_lt hb0
    rw [← Riid288.uCurve_vCurve hc2 hΛ hu]
    exact uCurve_mono_Iio c Λ hc hΛ hvc hv'0 hv'.1
  let S : Set (ℝ × ℝ) := {u} ×ˢ Icc (vCurve c Λ u) b
  let lo : ℝ × ℝ → ℝ := Prod.fst
  let hi : ℝ × ℝ → ℝ := fun p => uCurve c Λ p.2
  let g : ℝ × (ℝ × ℝ) → ℝ := fun q => |Λ| / 4 * |q.1| * CriticalCollapse.gammaA c Λ (q.1, q.2.2)
  have hmap : ∀ q ∈ RiiAux.intervalIncidence S lo hi, (q.1, q.2.2) ∈ D_sub := by
    intro q hq
    have hqS := hq.1
    have hqt := hq.2
    have hq1 : q.2.1 = u := hqS.1
    have hq2 : q.2.2 ∈ Icc (vCurve c Λ u) b := hqS.2
    have hv'0 : q.2.2 < 0 := hq2.2.trans_lt hb0
    have hqhi : q.1 < uCurve c Λ q.2.2 := hqt.2
    exact ⟨lt_trans hqhi (uCurve_neg_of_neg hc hΛ hv'0), hv'0, hqhi.le⟩
  have hg_cont : ContinuousOn g (RiiAux.intervalIncidence S lo hi) := by
    have h1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => |Λ| / 4 * |q.1|)
        (RiiAux.intervalIncidence S lo hi) :=
      (continuous_const.mul (continuous_abs.comp continuous_fst)).continuousOn
    have h2 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => CriticalCollapse.gammaA c Λ (q.1, q.2.2))
        (RiiAux.intervalIncidence S lo hi) :=
      hgamC.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn hmap
    exact h1.mul h2
  let K : Set (ℝ × ℝ) :=
    {r | r.2 ∈ Icc (vCurve c Λ u) b ∧ r.1 ∈ Icc u (uCurve c Λ r.2)}
  have hK_sub : K ⊆ D_sub := by
    intro r hr
    have hv'0 : r.2 < 0 := hr.1.2.trans_lt hb0
    exact ⟨hr.2.2.trans_lt (uCurve_neg_of_neg hc hΛ hv'0), hv'0, hr.2.2⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {r : ℝ × ℝ | r.2 ∈ Icc (vCurve c Λ u) b} :=
      isClosed_Icc.preimage continuous_snd
    have h2 : IsClosed {r : ℝ × ℝ | u ≤ r.1} := isClosed_Ici.preimage continuous_fst
    have h3 : IsClosed {r : ℝ × ℝ | r.1 ≤ uCurve c Λ r.2} :=
      isClosed_le continuous_fst ((continuous_uCurve c Λ hc).comp continuous_snd)
    exact h1.inter (h2.inter h3)
  have hK_bdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_Icc u (uCurve c Λ b) |>.prod
      (Metric.isBounded_Icc (vCurve c Λ u) b)).subset ?_
    intro r hr
    have hv'0 : r.2 < 0 := hr.1.2.trans_lt hb0
    refine ⟨⟨hr.2.1, hr.2.2.trans (uCurve_mono_Iio c Λ hc hΛ hv'0 hb0 hr.1.2)⟩, hr.1⟩
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_cont : ContinuousOn (fun r : ℝ × ℝ => |Λ| / 4 * |r.1| * CriticalCollapse.gammaA c Λ r) K :=
    ((continuous_const.mul (continuous_abs.comp continuous_fst)).continuousOn).mul
      (hgamC.mono hK_sub)
  have hM_ex : ∃ M : ℝ, ∀ r ∈ K, ‖|Λ| / 4 * |r.1| * CriticalCollapse.gammaA c Λ r‖ ≤ M := by
    by_cases hne : K.Nonempty
    · obtain ⟨r₀, _, hr₀⟩ := hK_compact.exists_isMaxOn hne hK_cont.norm
      exact ⟨‖|Λ| / 4 * |r₀.1| * CriticalCollapse.gammaA c Λ r₀‖, fun r hr => hr₀ hr⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun r hr => by simp [hne] at hr⟩
  obtain ⟨M, hM⟩ := hM_ex
  have hint_cont : ContinuousOn (fun p : ℝ × ℝ => ∫ t in lo p..hi p, g (t, p)) S := by
    refine RiiAux.riiLdom_movingIntervals (L := u) (R := uCurve c Λ b)
      (bound := fun _ => M) continuous_fst.continuousOn
      ((continuous_uCurve c Λ hc).comp continuous_snd).continuousOn hg_cont ?_ ?_
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    · intro p hp
      have hpv : p.2 < 0 := hp.2.2.trans_lt hb0
      have hp1 : lo p = u := hp.1
      refine ⟨hp1 ▸ le_rfl, ?_, uCurve_mono_Iio c Λ hc hΛ hpv hb0 hp.2.2⟩
      rw [hp1]
      exact huv_le p.2 hp.2
    · intro p hp t ht
      have hp1 : lo p = u := hp.1
      exact hM (t, p.2) ⟨hp.2, (hp1 ▸ ht.1).le, ht.2.le⟩
  have hv_cont : ContinuousOn (fun v' => ∫ u' in uCurve c Λ v'..u,
      |Λ| / 4 * |u'| * CriticalCollapse.gammaA c Λ (u', v')) (Icc (vCurve c Λ u) b) := by
    have hcomp := hint_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun v' hv' => ⟨rfl, hv'⟩)
    have hneg := hcomp.neg
    refine hneg.congr fun v' _ => ?_
    change (∫ u' in uCurve c Λ v'..u, |Λ| / 4 * |u'| * CriticalCollapse.gammaA c Λ (u', v')) =
      -(∫ t in u..uCurve c Λ v', |Λ| / 4 * |t| * CriticalCollapse.gammaA c Λ (t, (u, v').2))
    exact intervalIntegral.integral_symm u (uCurve c Λ v')
  have hθ_icc : ContinuousOn (fun v' => CriticalCollapse.thetaA c Λ θC (u, v')) (Icc (vCurve c Λ u) b) := by
    unfold CriticalCollapse.thetaA
    exact (hθ.mono (fun v' hv' => ⟨hv'.1, hv'.2.trans_lt hb0⟩)).mul hv_cont.rexp
  have hmem : Icc (vCurve c Λ u) b ∈ 𝓝[Ico (vCurve c Λ u) 0] v₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Iio b, isOpen_Iio, hvb, fun v' hv' => ⟨hv'.2.1, hv'.1.le⟩⟩
  exact (hθ_icc.continuousWithinAt ⟨hv₀.1, hvb.le⟩).mono_of_mem_nhdsWithin hmem

/-- **Characterization of `φ_a`** (arXiv v1 L.1490–1492, `def of phi a`):
the integrated form `CriticalCollapse.phiA` is the unique solution of `∂_v φ_a = θ_a (∂_v r)_a / √r_a`,
`φ_a(u, v_𝒞(u)) = φ_𝒞(u)` on `[v_𝒞(u), 0)` (exact statement of
`CriticalCollapse/Section4/PhiACharacterization.lean`). -/
theorem phiACharacterization (c : ℝ) (hc : 0 < c) (Λ : ℝ) (hΛ : Λ < 0) (θC φC : ℝ → ℝ)
    (u : ℝ) (hu : u < 0) (hθ : ContinuousOn θC (Set.Ico (vCurve c Λ u) 0)) :
    CriticalCollapse.phiA c Λ θC φC (u, vCurve c Λ u) = φC u ∧
      (∀ v ∈ Set.Ico (vCurve c Λ u) 0,
        HasDerivWithinAt (fun v' => CriticalCollapse.phiA c Λ θC φC (u, v'))
          (CriticalCollapse.thetaA c Λ θC (u, v) * CriticalCollapse.dvRA c Λ (u, v) / Real.sqrt (-u / 2))
          (Set.Ici (vCurve c Λ u)) v) ∧
      ∀ g : ℝ → ℝ, g (vCurve c Λ u) = φC u →
        (∀ v ∈ Set.Ico (vCurve c Λ u) 0,
          HasDerivWithinAt g (CriticalCollapse.thetaA c Λ θC (u, v) * CriticalCollapse.dvRA c Λ (u, v) / Real.sqrt (-u / 2))
            (Set.Ici (vCurve c Λ u)) v) →
        ∀ v ∈ Set.Ico (vCurve c Λ u) 0, g v = CriticalCollapse.phiA c Λ θC φC (u, v) := by
  let v₀ := vCurve c Λ u
  let F : ℝ → ℝ := fun v' => CriticalCollapse.thetaA c Λ θC (u, v') * CriticalCollapse.dvRA c Λ (u, v') / Real.sqrt (-u / 2)
  have hF_cont : ContinuousOn F (Ico v₀ 0) := by
    have hth := thetaA_continuousOn_slice c hc Λ hΛ θC u hu hθ
    have hnz : ∀ v' ∈ Ico v₀ 0, |v'| ≠ 0 := fun v' hv' => abs_ne_zero.mpr hv'.2.ne
    have hdvr : ContinuousOn (fun v' => CriticalCollapse.dvRA c Λ (u, v')) (Ico v₀ 0) := by
      have habsv : ContinuousOn (fun v' : ℝ => |v'| ^ (-c ^ 2)) (Ico v₀ 0) :=
        (continuous_abs.continuousOn).rpow_const (fun v' hv' => Or.inl (hnz v' hv'))
      change ContinuousOn (fun v' : ℝ => 1 / 2 + 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) *
          (|Λ| / (c ^ 2 + 2)) * |v'| ^ (-c ^ 2) * |u| ^ (c ^ 2 + 2)) (Ico v₀ 0)
      exact continuousOn_const.add ((continuousOn_const.mul habsv).mul continuousOn_const)
    exact (hth.mul hdvr).div_const _
  have hderiv : ∀ v ∈ Ico v₀ 0,
      HasDerivWithinAt (fun v' => CriticalCollapse.phiA c Λ θC φC (u, v')) (F v) (Ici v₀) v := by
    intro v hv
    let b := v / 2
    have hvb : v < b := by dsimp [b]; linarith [hv.2]
    have hb0 : b < 0 := by dsimp [b]; linarith [hv.2]
    have : Fact (v ∈ Icc v₀ b) := ⟨⟨hv.1, hvb.le⟩⟩
    have hF_icc : ContinuousOn F (Icc v₀ b) := hF_cont.mono (fun t ht => ⟨ht.1, ht.2.trans_lt hb0⟩)
    have hint : IntervalIntegrable F volume v₀ v :=
      ((hF_icc.mono (Icc_subset_Icc le_rfl hvb.le)).intervalIntegrable_of_Icc hv.1).mono_set
        (by rw [uIcc_of_le hv.1])
    have hsm : StronglyMeasurableAtFilter F (𝓝[Icc v₀ b] v) volume :=
      hF_icc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc v
    have hi := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc v₀ b) (t := Icc v₀ b)
      hint hsm (hF_icc v ⟨hv.1, hvb.le⟩)
    have hmem : Icc v₀ b ∈ 𝓝[Ici v₀] v := by
      rw [mem_nhdsWithin]
      exact ⟨Iio b, isOpen_Iio, hvb, fun t ht => ⟨ht.2, ht.1.le⟩⟩
    exact (hi.const_add (φC u)).mono_of_mem_nhdsWithin hmem
  refine ⟨by simp [CriticalCollapse.phiA], hderiv, ?_⟩
  intro g hg0 hgderiv v hv
  rcases eq_or_lt_of_le hv.1 with rfl | hlt
  · simp [hg0, CriticalCollapse.phiA]
  have hsub : Icc v₀ v ⊆ Ici v₀ := fun t ht => ht.1
  have hzero : ∀ t ∈ Icc v₀ v,
      HasFDerivWithinAt (fun s => g s - CriticalCollapse.phiA c Λ θC φC (u, s))
        (0 : ℝ →L[ℝ] ℝ) (Icc v₀ v) t := by
    intro t ht
    have ht' : t ∈ Ico v₀ 0 := ⟨ht.1, ht.2.trans_lt hv.2⟩
    have hd := (((hgderiv t ht').sub (hderiv t ht')).mono hsub).congr_deriv (sub_self (F t))
    have hd' : HasDerivWithinAt (fun s => g s - CriticalCollapse.phiA c Λ θC φC (u, s)) 0 (Icc v₀ v) t := hd
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at hd'
    simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hd'
  have hconst := (convex_Icc v₀ v).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hzero t ht).differentiableWithinAt)
    (fun t ht => (hzero t ht).fderivWithin (uniqueDiffOn_Icc hlt t ht))
    ⟨hv.1, le_rfl⟩ ⟨le_rfl, hv.1⟩
  have h0 : CriticalCollapse.phiA c Λ θC φC (u, v₀) = φC u := by
    dsimp [CriticalCollapse.phiA, v₀]
    rw [intervalIntegral.integral_same, add_zero]
  linarith [hconst, hg0, h0]

/-- Graph node P:main-proposition-region-ii#scalar-field-approximation-definition
(arXiv v1 L.1486–1488): on `ℛ^II` for `0 < c² < 1` and `Λ < 0`, `CriticalCollapse.thetaA` has the closed-form
`sourceG` quotient representation `θ_a(u, v) = θ_𝒞(v) * G(u_𝒞(v), v) / G(u, v)`
(from `Mixed204.expFactor_slice` / `Rii153.approxGammaA_logDerivative`). -/
lemma thetaA_eq_sourceG_ratio_arbitraryC {c Λ uIn : ℝ} (hc : 0 < c)
    (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (θC : ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) :
    CriticalCollapse.thetaA c Λ θC p = θC p.2 *
      (RiiX2.sourceG |Λ| (c ^ 2) (fun _ => 0) p.2 (uCurve c Λ p.2) /
        RiiX2.sourceG |Λ| (c ^ 2) (fun _ => 0) p.2 p.1) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hv : p.2 < 0 := hp.2.2.2
  have hu : p.1 ≤ RiiX2.curveU |Λ| (c ^ 2) p.2 :=
    ((CompRem183.mem_regionII_iff hΛ hc2 hv).1 hp).2
  set s := RiiX2.curveU |Λ| (c ^ 2) p.2
  set G := RiiX2.sourceG |Λ| (c ^ 2) (fun _ => 0) p.2
  have hs : s < 0 := RiiX2.curveU_neg hL hv
  have hGpos : ∀ t ≤ s, 0 < G t := fun t ht => RiiX2.riiR42b_sourceG_pos hL hc2 hv ht
  have hIcc : uIcc s p.1 = Icc p.1 s := uIcc_of_ge hu
  have hlog : ∀ t ∈ uIcc s p.1, HasDerivAt (fun t => Real.log (G t))
      (Λ / 4 * Rii153.gammaA |Λ| (c ^ 2) (t, p.2) * |t|) t := by
    intro t ht
    rw [hIcc] at ht
    exact Rii153.approxGammaA_logDerivative hΛ hc2 hc1 hv ht.2
  have hcont : ContinuousOn (fun t => Λ / 4 * Rii153.gammaA |Λ| (c ^ 2) (t, p.2) * |t|)
      (uIcc s p.1) := by
    have hsm := (Rii153.riiGa_smooth hL hc2 hc1).continuousOn
    have hmap : MapsTo (fun t : ℝ => (t, p.2)) (uIcc s p.1)
        {q : ℝ × ℝ | q.1 < 0 ∧ q.2 < 0 ∧ q.1 ≤ RiiX2.curveU |Λ| (c ^ 2) q.2} := by
      intro t ht
      rw [hIcc] at ht
      exact ⟨ht.2.trans_lt hs, hv, ht.2⟩
    exact (continuousOn_const.mul (hsm.comp (Continuous.continuousOn (by fun_prop)) hmap)).mul
      continuous_abs.continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hcont.intervalIntegrable
  have hint : (∫ u' in uCurve c Λ p.2..p.1, |Λ| / 4 * |u'| * CriticalCollapse.gammaA c Λ (u', p.2)) =
      Real.log (G s) - Real.log (G p.1) := by
    rw [Mixed204.uCurve_eq_curveU hΛ.ne hc2 hv]
    have hfun : (fun u' => |Λ| / 4 * |u'| * CriticalCollapse.gammaA c Λ (u', p.2)) =
        fun u' => -(Λ / 4 * Rii153.gammaA |Λ| (c ^ 2) (u', p.2) * |u'|) := by
      funext u'
      rw [Mixed204.gammaA_eq_rii hΛ.ne hc2 hv, abs_of_neg hΛ]
      ring
    rw [hfun, intervalIntegral.integral_neg, hFTC]
    ring
  unfold CriticalCollapse.thetaA
  rw [hint, Real.exp_sub, Real.exp_log (hGpos s le_rfl), Real.exp_log (hGpos p.1 hu),
    Mixed204.uCurve_eq_curveU hΛ.ne hc2 hv]

private lemma sourceG_contDiffOn_open {Λ q : ℝ} (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => RiiX2.sourceG |Λ| q (fun _ => 0) p.2 p.1)
      {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} := by
  let L := |Λ|
  have hL : 0 < L := abs_pos.mpr hΛ.ne
  let β := 2 - RiiX2.regionAlpha q
  have hβ : 0 < β := sub_pos.mpr (RiiX2.regionAlpha_lt_two hq hq1)
  have hK : 0 < RiiX2.curveK L q := RiiX2.curveK_pos hL
  let k : ℝ → ℝ := fun u => |u| ^ (q + 1) * Real.exp (|u| ^ β / β)
  let F : ℝ → ℝ := fun u => ∫ t in (-1 : ℝ)..u, k t
  have hkc : Continuous k :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ q + 1)).comp continuous_abs).mul
      ((((Real.continuous_rpow_const hβ.le).comp continuous_abs).div_const _).rexp)
  have hFd (u : ℝ) : HasDerivAt F (k u) u :=
    intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable (-1) u)
      (hkc.stronglyMeasurableAtFilter _ _) hkc.continuousAt
  have ha : ContDiffOn ℝ ∞ (fun u : ℝ => |u|) (Iio 0) :=
    contDiffOn_id.neg.congr (fun u hu => abs_of_neg hu)
  have hne : ∀ u ∈ Iio (0 : ℝ), |u| ≠ 0 := fun u hu => abs_ne_zero.mpr hu.ne
  have hk : ContDiffOn ℝ ∞ k (Iio 0) :=
    (ha.rpow_const_of_ne hne).mul (((ha.rpow_const_of_ne hne).div_const β).exp)
  have hF : ContDiffOn ℝ ∞ F (Iio 0) := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).2
    exact ⟨fun u _ => (hFd u).differentiableAt.differentiableWithinAt,
      hk.congr (fun u _ => (hFd u).deriv)⟩
  have hcurve : ContDiffOn ℝ ∞ (RiiX2.curveU L q) (Iio 0) :=
    (((ha.div_const (RiiX2.curveK L q)).rpow_const_of_ne
      (fun u hu => div_ne_zero (hne u hu) hK.ne')).neg)
  let O : Set (ℝ × ℝ) := {p | p.1 < 0 ∧ p.2 < 0}
  have hV : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => |p.2|) O :=
    ha.comp contDiffOn_snd (fun _ hp => hp.2)
  have hnV : ∀ p ∈ O, |p.2| ≠ 0 := fun _ hp => abs_ne_zero.mpr hp.2.ne
  have hS : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => RiiX2.curveU L q p.2) O :=
    hcurve.comp contDiffOn_snd (fun _ hp => hp.2)
  have hSn : ∀ p ∈ O, RiiX2.curveU L q p.2 < 0 := fun _ hp => RiiX2.curveU_neg hL hp.2
  have hAS : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => |RiiX2.curveU L q p.2|) O :=
    ha.comp hS hSn
  have hnS : ∀ p ∈ O, |RiiX2.curveU L q p.2| ≠ 0 := fun p hp => abs_ne_zero.mpr (hSn p hp).ne
  have hFU : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1) O :=
    hF.comp contDiffOn_fst (fun _ hp => hp.1)
  have hFS : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F (RiiX2.curveU L q p.2)) O :=
    hF.comp hS hSn
  have ht : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      (4 : ℝ) ^ (2 * q - 1 / 2) * |p.2| ^ q * Real.exp (|RiiX2.curveU L q p.2| ^ β / β) -
        L / 4 * (F p.1 - F (RiiX2.curveU L q p.2))) O :=
    ((contDiffOn_const.mul (hV.rpow_const_of_ne hnV)).mul
      (((hAS.rpow_const_of_ne hnS).div_const β).exp)).sub
        (contDiffOn_const.mul (hFU.sub hFS))
  refine ht.congr fun p _ => ?_
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hkc.intervalIntegrable (μ := volume) (-1) (RiiX2.curveU L q p.2))
    (hkc.intervalIntegrable (μ := volume) (RiiX2.curveU L q p.2) p.1)
  have he : (∫ t in RiiX2.curveU L q p.2..p.1, k t) = F p.1 - F (RiiX2.curveU L q p.2) := by
    dsimp [F]; linarith
  simp only [RiiX2.sourceG, RiiX2.solutionKernel, RiiX2.errorPrimitive,
    intervalIntegral.integral_zero, add_zero]
  change _ - L / 4 * (∫ t in RiiX2.curveU L q p.2..p.1, k t) = _
  rw [he]

private lemma vCurve_eq_paperCurve_sa {c Λ u : ℝ} (hc : c ≠ 0) (hu : u < 0) :
    vCurve c Λ u = XiOde.paperCurve Λ c u := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
    unfold alphaC
    field_simp [hc2.ne']
    ring
  unfold vCurve XiOde.paperCurve XiOde.sourceCurve zC
  rw [hexp, abs_of_neg hu]
  ring

private lemma regionII_uniqueDiffOn_sa {c Λ uIn : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) :
    UniqueDiffOn ℝ (regionII c Λ uIn) := by
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hEq : regionII c Λ uIn = XiOde.regionII uIn (XiOde.paperCurve Λ c) := by
    ext ⟨u, v⟩
    simp only [regionII, XiOde.regionII, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨huIn, hu0, hvlo, hv0⟩
      refine ⟨⟨huIn, hu0⟩, ?_, hv0⟩
      change vCurve c Λ u ≤ v at hvlo
      rwa [← vCurve_eq_paperCurve_sa hc hu0]
    · rintro ⟨⟨huIn, hu0⟩, hvlo, hv0⟩
      refine ⟨huIn, hu0, ?_, hv0⟩
      change vCurve c Λ u ≤ v
      rwa [vCurve_eq_paperCurve_sa hc hu0]
  rw [hEq]
  exact (Rii153.sourceRegionII_calculus uIn Λ c hΛ).1

/-- Graph node P:main-proposition-region-ii#scalar-field-approximation-definition:
regularity, curve-`𝒞` value, and truncated transport equation for `CriticalCollapse.thetaA` on `ℛ^II`
(arXiv v1 L.1486–1488). -/
theorem thetaA_contDiffOn_and_transport_arbitraryC {c Λ uIn : ℝ} (hc : 0 < c)
    (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (θC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0)) :
    let R := regionII c Λ uIn
    ContDiffOn ℝ 1 (CriticalCollapse.thetaA c Λ θC) R ∧
    (∀ p ∈ R, p.2 = vCurve c Λ p.1 → CriticalCollapse.thetaA c Λ θC p = θC p.2) ∧
    (∀ p ∈ R, partialU R (CriticalCollapse.thetaA c Λ θC) p =
      -(Λ / 2) * (-p.1 / 2) * CriticalCollapse.gammaA c Λ p * CriticalCollapse.thetaA c Λ θC p) := by
  let R := regionII c Λ uIn
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hcne : c ≠ 0 := hc.ne'
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hG_sm := sourceG_contDiffOn_open hΛ hc2 hc1
  let G : ℝ × ℝ → ℝ := fun p => RiiX2.sourceG |Λ| (c ^ 2) (fun _ => 0) p.2 p.1
  let G₀ : ℝ → ℝ := fun v => RiiX2.sourceG |Λ| (c ^ 2) (fun _ => 0) v (RiiX2.curveU |Λ| (c ^ 2) v)
  have hR_sub_O : R ⊆ {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} := fun p hp => ⟨hp.2.1, hp.2.2.2⟩
  have hR_snd : MapsTo Prod.snd R (Ico (vCurve c Λ uIn) 0) := by
    intro p hp
    have hvc : vCurve c Λ uIn ≤ vCurve c Λ p.1 := by
      have hle : |p.1| ≤ |uIn| := by
        rw [abs_of_neg hp.2.1, abs_of_neg (hp.1.trans_lt hp.2.1)]
        linarith [hp.1]
      unfold vCurve
      have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
        unfold alphaC; field_simp [hc2.ne']; ring
      rw [hexp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hle (by positivity)) (by positivity)
    exact ⟨hvc.trans hp.2.2.1, hp.2.2.2⟩
  have hGpos : ∀ p ∈ R, 0 < G p := fun p hp =>
    RiiX2.riiR42b_sourceG_pos hL hc2 hp.2.2.2 ((CompRem183.mem_regionII_iff hΛ hc2 hp.2.2.2).1 hp).2
  have hG₀_sm : ContDiffOn ℝ ∞ G₀ (Iio 0) := by
    have ha : ContDiffOn ℝ ∞ (fun v : ℝ => |v|) (Iio 0) :=
      contDiffOn_id.neg.congr (fun v hv => abs_of_neg hv)
    have hne : ∀ v ∈ Iio (0 : ℝ), |v| ≠ 0 := fun v hv => abs_ne_zero.mpr hv.ne
    have hK : 0 < RiiX2.curveK |Λ| (c ^ 2) := RiiX2.curveK_pos hL
    have hcu : ContDiffOn ℝ ∞ (RiiX2.curveU |Λ| (c ^ 2)) (Iio 0) :=
      (((ha.div_const (RiiX2.curveK |Λ| (c ^ 2))).rpow_const_of_ne
        (fun v hv => div_ne_zero (hne v hv) hK.ne')).neg)
    have hmap : MapsTo (fun v : ℝ => (RiiX2.curveU |Λ| (c ^ 2) v, v)) (Iio 0)
        {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} :=
      fun v hv => ⟨RiiX2.curveU_neg hL hv, hv⟩
    exact hG_sm.comp (hcu.prodMk contDiffOn_id) hmap
  have hG_sm1 : ContDiffOn ℝ 1 G {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} := hG_sm.of_le (by simp)
  have hG₀_sm1 : ContDiffOn ℝ 1 G₀ (Iio 0) := hG₀_sm.of_le (by simp)
  have hθa_eq : EqOn (CriticalCollapse.thetaA c Λ θC) (fun p => θC p.2 * (G₀ p.2 / G p)) R := by
    intro p hp
    rw [thetaA_eq_sourceG_ratio_arbitraryC hc hc1 hΛ θC hp,
      Mixed204.uCurve_eq_curveU hΛ.ne hc2 hp.2.2.2]
  have hθa_sm : ContDiffOn ℝ 1 (CriticalCollapse.thetaA c Λ θC) R := by
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => θC p.2) R := hθ.comp contDiffOn_snd hR_snd
    have h2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => G₀ p.2) R :=
      hG₀_sm1.comp contDiffOn_snd (fun p hp => hp.2.2.2)
    have h3 : ContDiffOn ℝ 1 G R := hG_sm1.comp contDiffOn_id hR_sub_O
    exact (h1.mul (h2.div h3 (fun p hp => (hGpos p hp).ne'))).congr hθa_eq
  refine ⟨hθa_sm, ?_, ?_⟩
  · intro p hp hpC
    have huc : uCurve c Λ p.2 = p.1 := by rw [hpC]; exact Riid288.uCurve_vCurve hc2 hΛ hp.2.1
    unfold CriticalCollapse.thetaA
    rw [huc, intervalIntegral.integral_same, Real.exp_zero, mul_one]
  · intro p hp
    have hR_diff : UniqueDiffOn ℝ R := regionII_uniqueDiffOn_sa hcne hΛ
    have hD := hR_diff p hp
    have hc1_diff : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => θC q.2 * G₀ q.2) R p := by
      have h1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => θC q.2 * G₀ q.2) R :=
        (hθ.comp contDiffOn_snd hR_snd).mul
          (hG₀_sm1.comp contDiffOn_snd (fun q hq => hq.2.2.2))
      exact (h1.differentiableOn (by norm_num)) p hp
    have hGinv_diff : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => (G q)⁻¹) R p := by
      have h1 : ContDiffOn ℝ 1 G R := hG_sm1.comp contDiffOn_id hR_sub_O
      exact ((h1.differentiableOn (by norm_num)) p hp).inv (hGpos p hp).ne'
    have hθ_prod : EqOn (CriticalCollapse.thetaA c Λ θC) (fun q => (θC q.2 * G₀ q.2) * (G q)⁻¹) R := by
      intro q hq
      have h := hθa_eq hq
      dsimp only at h ⊢
      rw [h, mul_div_assoc', div_eq_mul_inv]
    rw [DoubleNull.partialU_congr hθ_prod hp, DoubleNull.partialU_mul hD hc1_diff hGinv_diff]
    have hc1_u : partialU R (fun q : ℝ × ℝ => θC q.2 * G₀ q.2) p = 0 := by
      let φ₂ : ℝ → ℝ := fun v => θC v * G₀ v
      have hφ₂ : DifferentiableWithinAt ℝ φ₂ (Ico (vCurve c Λ uIn) 0) p.2 :=
        ((hθ.mul (hG₀_sm1.mono (fun v hv => hv.2))).differentiableOn
          (by norm_num)) p.2 (hR_snd hp)
      have hc := hφ₂.hasFDerivWithinAt.comp p
        (hasFDerivWithinAt_snd (p := p) (s := R)) hR_snd
      have hdrv := hc.fderivWithin hD
      have hdrv' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) hdrv
      simpa [partialU, φ₂, Function.comp_def] using hdrv'
    have hG_at : HasFDerivAt G (fderiv ℝ G p) p := by
      have hO : {q : ℝ × ℝ | q.1 < 0 ∧ q.2 < 0} ∈ 𝓝 p :=
        (isOpen_lt continuous_fst continuous_const |>.inter
          (isOpen_lt continuous_snd continuous_const)).mem_nhds (hR_sub_O hp)
      exact ((hG_sm1.differentiableOn (by norm_num) p (hR_sub_O hp)).differentiableAt hO).hasFDerivAt
    have hG_u : partialU R G p = Λ / 4 * CriticalCollapse.gammaA c Λ p * |p.1| * G p := by
      have hline : HasDerivAt (fun t => G (t, p.2)) (fderiv ℝ G p (1, 0)) p.1 := by
        have := hG_at.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
        simpa only [Function.comp_def, Prod.mk.eta, id_eq] using! this
      have hlogG := Rii153.approxGammaA_logDerivative hΛ hc2 hc1 hp.2.2.2
        ((CompRem183.mem_regionII_iff hΛ hc2 hp.2.2.2).1 hp).2
      have hG_deriv : HasDerivAt (fun t => G (t, p.2))
          (Λ / 4 * Rii153.gammaA |Λ| (c ^ 2) p * |p.1| * G p) p.1 := by
        have hexp : (fun t => G (t, p.2)) =ᶠ[𝓝 p.1]
            fun t => Real.exp (Real.log (G (t, p.2))) := by
          have hcont : ContinuousAt (fun t => G (t, p.2)) p.1 := hline.continuousAt
          filter_upwards [hcont.eventually (lt_mem_nhds (hGpos p hp))] with t ht
          exact (Real.exp_log ht).symm
        have hd := hlogG.exp.congr_of_eventuallyEq hexp
        rw [Real.exp_log (hGpos p hp)] at hd
        simpa only [G, mul_comm (G p), mul_assoc] using hd
      have hfderiv_eq : fderiv ℝ G p (1, 0) = partialU R G p := by
        rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hG_at.hasFDerivWithinAt hD]
      rw [← hfderiv_eq, hline.unique hG_deriv, Mixed204.gammaA_eq_rii hΛ.ne hc2 hp.2.2.2]
    have hGinv_u : partialU R (fun q => (G q)⁻¹) p = -(G p)⁻¹ ^ 2 * partialU R G p := by
      have h1 : ContDiffOn ℝ 1 G R := hG_sm1.comp contDiffOn_id hR_sub_O
      have hd := (hasFDerivAt_inv' (hGpos p hp).ne').comp_hasFDerivWithinAt p
        ((h1.differentiableOn (by norm_num)) p hp).hasFDerivWithinAt
      have hv' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) (hd.fderivWithin hD)
      simpa [partialU, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using hv'
    rw [hc1_u, zero_mul, zero_add, hGinv_u, hG_u]
    have hθ_eq := hθa_eq hp
    dsimp only at hθ_eq
    have hu_abs : |p.1| = -p.1 := abs_of_neg hp.2.1
    rw [hu_abs]
    have hGne : G p ≠ 0 := (hGpos p hp).ne'
    calc
      θC p.2 * G₀ p.2 * (-(G p)⁻¹ ^ 2 * (Λ / 4 * CriticalCollapse.gammaA c Λ p * -p.1 * G p))
          = -(Λ / 2) * (-p.1 / 2) * CriticalCollapse.gammaA c Λ p * (θC p.2 * (G₀ p.2 / G p)) := by
            field_simp [hGne]; ring
      _ = -(Λ / 2) * (-p.1 / 2) * CriticalCollapse.gammaA c Λ p * CriticalCollapse.thetaA c Λ θC p := by rw [← hθ_eq]

private noncomputable def c1LeftExt (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < a then f a + derivWithin f (Ico a 0) a * (t - a) else f t

private lemma c1LeftExt_contDiffOn {a : ℝ} (ha : a < 0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ico a 0)) :
    ContDiffOn ℝ 1 (c1LeftExt a f) (Iio 0) ∧ EqOn (c1LeftExt a f) f (Ico a 0) := by
  have heq : EqOn (c1LeftExt a f) f (Ico a 0) := fun t ht => by
    simp only [c1LeftExt, ite_eq_right_iff]
    intro hlt
    exact False.elim ((not_lt_of_ge ht.1) hlt)
  let d₀ := derivWithin f (Ico a 0) a
  let f' : ℝ → ℝ := fun t => if t < a then d₀ else derivWithin f (Ico a 0) t
  have hf_deriv : ∀ t ∈ Ico a 0, HasDerivWithinAt f (derivWithin f (Ico a 0) t) (Ico a 0) t :=
    fun t ht => ((hf.differentiableOn (by norm_num)) t ht).hasDerivWithinAt
  have hdc_right : ContinuousOn (derivWithin f (Ico a 0)) (Ico a 0) :=
    (hf.continuousOn_fderivWithin (uniqueDiffOn_Ico a 0) le_rfl).clm_apply continuousOn_const
  have hf'_cont : ContinuousOn f' (Iio 0) := by
    intro t ht
    rcases lt_trichotomy t a with hlt | hteq | hgt
    · have hev : f' =ᶠ[𝓝[Iio 0] t] fun _ => d₀ := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
        have hs' : s < a := hs
        simp [f', hs']
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [f', hlt])
    · subst hteq
      have hc_left : ContinuousWithinAt f' (Iic t ∩ Iio 0) t := by
        have he : EqOn f' (fun _ => d₀) (Iic t ∩ Iio 0) := by
          intro s hs
          rcases eq_or_lt_of_le hs.1 with rfl | hs_lt
          · simp [f', d₀]
          · simp [f', hs_lt]
        exact continuousWithinAt_const.congr he (by simp [f', d₀])
      have hc_right : ContinuousWithinAt f' (Ico t 0) t := by
        have he : EqOn f' (derivWithin f (Ico t 0)) (Ico t 0) := fun s hs => by
          simp [f', not_lt_of_ge hs.1]
        exact (hdc_right t ⟨le_rfl, ha⟩).congr he (by simp [f', d₀])
      have hmem : (Iic t ∩ Iio 0) ∪ Ico t 0 = Iio 0 := by
        ext s
        simp only [mem_union, mem_inter_iff, mem_Iic, mem_Iio, mem_Ico]
        constructor
        · rintro (⟨_, hs0⟩ | ⟨_, hs0⟩) <;> exact hs0
        · intro hs0
          rcases le_or_gt t s with h | h
          · exact Or.inr ⟨h, hs0⟩
          · exact Or.inl ⟨h.le, hs0⟩
      rw [← hmem]
      exact hc_left.union hc_right
    · have hmem : Ico a 0 ∈ 𝓝[Iio 0] t :=
        nhdsWithin_le_nhds (Ico_mem_nhds hgt ht)
      have hc := (hdc_right t ⟨hgt.le, ht⟩).mono_of_mem_nhdsWithin hmem
      refine hc.congr_of_eventuallyEq ?_ (by simp [f', not_lt_of_gt hgt])
      filter_upwards [hmem] with s hs
      simp [f', not_lt_of_ge hs.1]
  have hderiv : ∀ t ∈ Iio 0, HasDerivAt (c1LeftExt a f) (f' t) t := by
    intro t ht
    rcases lt_trichotomy t a with hlt | hteq | hgt
    · have hlin : HasDerivAt (fun s => f a + d₀ * (s - a)) d₀ t := by
        have h1 := ((hasDerivAt_id t).sub_const a).const_mul d₀
        simpa using h1.const_add (f a)
      have hev : (fun s => f a + d₀ * (s - a)) =ᶠ[𝓝 t] c1LeftExt a f := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        have hs' : s < a := hs
        simp [c1LeftExt, hs', d₀]
      simpa [f', hlt] using hlin.congr_of_eventuallyEq hev.symm
    · subst hteq
      have hleft : HasDerivWithinAt (c1LeftExt t f) d₀ (Iic t) t := by
        have hlin : HasDerivWithinAt (fun s => f t + d₀ * (s - t)) d₀ (Iic t) t := by
          have h1 := (((hasDerivAt_id t).sub_const t).const_mul d₀).hasDerivWithinAt (s := Iic t)
          simpa using h1.const_add (f t)
        refine hlin.congr_of_mem (fun s hs => ?_) le_rfl
        rcases eq_or_lt_of_le hs with rfl | hs_lt
        · simp [c1LeftExt]
        · dsimp [c1LeftExt, d₀]
          simp [hs_lt]
      have hright : HasDerivWithinAt (c1LeftExt t f) d₀ (Ici t) t := by
        have hr := hf_deriv t ⟨le_rfl, ha⟩
        have hmem : Ico t 0 ∈ 𝓝[Ici t] t := by
          rw [mem_nhdsWithin]
          exact ⟨Iio 0, isOpen_Iio, ha, fun s hs => ⟨hs.2, hs.1⟩⟩
        have hr' := hr.mono_of_mem_nhdsWithin hmem
        refine hr'.congr_of_eventuallyEq ?_ (by simp [c1LeftExt])
        filter_upwards [hmem] with s hs
        exact heq hs
      have hfull := hleft.union hright
      rw [Iic_union_Ici] at hfull
      simpa [f', d₀, hasDerivWithinAt_univ] using hfull
    · have hmem : Ico a 0 ∈ 𝓝 t := Ico_mem_nhds hgt ht
      have hr := (hf_deriv t ⟨hgt.le, ht⟩).hasDerivAt hmem
      have hev : f =ᶠ[𝓝 t] c1LeftExt a f := by
        filter_upwards [hmem] with s hs
        exact (heq hs).symm
      simpa [f', not_lt_of_gt hgt] using hr.congr_of_eventuallyEq hev.symm
  refine ⟨?_, heq⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin isOpen_Iio.uniqueDiffOn]
  refine ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hf'_cont.congr (fun t ht =>
    (hderiv t ht).hasDerivWithinAt.derivWithin (isOpen_Iio.uniqueDiffWithinAt ht))

/-- Graph node P:main-proposition-region-ii#scalar-field-approximation-definition:
`ContDiffOn ℝ 1` regularity and exact within-domain `∂_v` equation for `CriticalCollapse.phiA` on `ℛ^II`
(arXiv v1 L.1490–1496). -/
theorem phiA_contDiffOn_and_partialV_arbitraryC {c Λ uIn : ℝ} (hc : 0 < c)
    (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (huIn : uIn < 0)
    (θC φC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφ : ContDiffOn ℝ 1 φC (Ico uIn 0)) :
    let R := regionII c Λ uIn
    ContDiffOn ℝ 1 (CriticalCollapse.phiA c Λ θC φC) R ∧
    (∀ p, ∀ hp : p ∈ R, dvPhiA c Λ uIn θC φC ⟨p, hp⟩ =
      CriticalCollapse.thetaA c Λ θC p * CriticalCollapse.dvRA c Λ p / Real.sqrt (-p.1 / 2)) := by
  let R := regionII c Λ uIn
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hcne : c ≠ 0 := hc.ne'
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hvc_uIn : vCurve c Λ uIn < 0 := vCurve_neg_of_neg hΛ huIn
  obtain ⟨hθE_sm, hθE_eq⟩ := c1LeftExt_contDiffOn hvc_uIn hθ
  obtain ⟨hφE_sm, hφE_eq⟩ := c1LeftExt_contDiffOn huIn hφ
  let θE := c1LeftExt (vCurve c Λ uIn) θC
  let φE := c1LeftExt uIn φC
  let G : ℝ × ℝ → ℝ := fun p => RiiX2.sourceG |Λ| (c ^ 2) (fun _ => 0) p.2 p.1
  let G₀ : ℝ → ℝ := fun v => RiiX2.sourceG |Λ| (c ^ 2) (fun _ => 0) v (RiiX2.curveU |Λ| (c ^ 2) v)
  let O₀ : Set (ℝ × ℝ) := {p | p.1 < 0 ∧ p.2 < 0}
  have hO₀ : IsOpen O₀ :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)
  have hG_sm := sourceG_contDiffOn_open hΛ hc2 hc1
  have hG_sm1 : ContDiffOn ℝ 1 G O₀ := hG_sm.of_le (by simp)
  let O_G : Set (ℝ × ℝ) := {q | q.1 < 0 ∧ q.2 < 0 ∧ 0 < G q}
  have hO_G : IsOpen O_G := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hq0 : q ∈ O₀ := ⟨hq.1, hq.2.1⟩
    have hG_at : ContinuousAt G q :=
      (hG_sm1.continuousOn q hq0).continuousAt (hO₀.mem_nhds hq0)
    have hmem := Filter.inter_mem (hO₀.mem_nhds hq0) (hG_at.eventually (lt_mem_nhds hq.2.2))
    filter_upwards [hmem] with r hr
    exact ⟨hr.1.1, hr.1.2, hr.2⟩
  have hG₀_sm : ContDiffOn ℝ 1 G₀ (Iio 0) := by
    have ha : ContDiffOn ℝ ∞ (fun v : ℝ => |v|) (Iio 0) :=
      contDiffOn_id.neg.congr (fun v hv => abs_of_neg hv)
    have hne : ∀ v ∈ Iio (0 : ℝ), |v| ≠ 0 := fun v hv => abs_ne_zero.mpr hv.ne
    have hK : 0 < RiiX2.curveK |Λ| (c ^ 2) := RiiX2.curveK_pos hL
    have hcu : ContDiffOn ℝ ∞ (RiiX2.curveU |Λ| (c ^ 2)) (Iio 0) :=
      (((ha.div_const (RiiX2.curveK |Λ| (c ^ 2))).rpow_const_of_ne
        (fun v hv => div_ne_zero (hne v hv) hK.ne')).neg)
    have hmap : MapsTo (fun v : ℝ => (RiiX2.curveU |Λ| (c ^ 2) v, v)) (Iio 0) O₀ :=
      fun v hv => ⟨RiiX2.curveU_neg hL hv, hv⟩
    exact (hG_sm.comp (hcu.prodMk contDiffOn_id) hmap).of_le (by simp)
  let qExt : ℝ × ℝ → ℝ := fun q => θE q.2 * (G₀ q.2 / G q) * CriticalCollapse.dvRA c Λ q / Real.sqrt (-q.1 / 2)
  have hqExt_sm : ContDiffOn ℝ 1 qExt O_G := by
    have h1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => θE q.2) O_G :=
      hθE_sm.comp contDiffOn_snd (fun _ hq => hq.2.1)
    have h2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => G₀ q.2) O_G :=
      hG₀_sm.comp contDiffOn_snd (fun _ hq => hq.2.1)
    have h3 : ContDiffOn ℝ 1 G O_G := hG_sm1.mono (fun _ hq => ⟨hq.1, hq.2.1⟩)
    have h4 : ContDiffOn ℝ 1 (CriticalCollapse.dvRA c Λ) O_G := by
      have ha1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => |q.1|) O_G :=
        contDiffOn_fst.neg.congr (fun q hq => abs_of_neg hq.1)
      have ha2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => |q.2|) O_G :=
        contDiffOn_snd.neg.congr (fun q hq => abs_of_neg hq.2.1)
      have hn1 : ∀ q ∈ O_G, |q.1| ≠ 0 := fun _ hq => abs_ne_zero.mpr hq.1.ne
      have hn2 : ∀ q ∈ O_G, |q.2| ≠ 0 := fun _ hq => abs_ne_zero.mpr hq.2.1.ne
      unfold CriticalCollapse.dvRA
      exact contDiffOn_const.add
        ((contDiffOn_const.mul (ha2.rpow_const_of_ne hn2)).mul (ha1.rpow_const_of_ne hn1))
    have h5 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Real.sqrt (-q.1 / 2)) O_G :=
      (contDiffOn_fst.neg.div_const 2).sqrt (fun _ hq => by linarith [hq.1])
    exact ((h1.mul (h2.div h3 (fun _ hq => hq.2.2.ne'))).mul h4).div h5
      (fun _ hq => (Real.sqrt_pos.mpr (by linarith [hq.1])).ne')
  have hqExt_eq : EqOn qExt (fun q => CriticalCollapse.thetaA c Λ θC q * CriticalCollapse.dvRA c Λ q / Real.sqrt (-q.1 / 2)) R := by
    intro q hq
    have hvc : vCurve c Λ uIn ≤ q.2 := by
      have hle : |q.1| ≤ |uIn| := by
        rw [abs_of_neg hq.2.1, abs_of_neg (hq.1.trans_lt hq.2.1)]
        linarith [hq.1]
      have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
        unfold alphaC; field_simp [hc2.ne']; ring
      have hvc_le : vCurve c Λ uIn ≤ vCurve c Λ q.1 := by
        unfold vCurve
        rw [hexp, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hle (by positivity)) (by positivity)
      exact hvc_le.trans hq.2.2.1
    have hθ_eq : θE q.2 = θC q.2 := hθE_eq ⟨hvc, hq.2.2.2⟩
    have hθa := thetaA_eq_sourceG_ratio_arbitraryC hc hc1 hΛ θC hq
    rw [Mixed204.uCurve_eq_curveU hΛ.ne hc2 hq.2.2.2] at hθa
    dsimp only [qExt]
    rw [hθ_eq, ← hθa]
  have hvc_sm : ContDiffOn ℝ 1 (vCurve c Λ) (Iio 0) := by
    have hpc : ContDiffOn ℝ 1 (XiOde.paperCurve Λ c) (Iio 0) :=
      (XiOde.sourceCurve_C1 _ c).mono (fun _ ht => ht)
    exact hpc.congr (fun t ht => vCurve_eq_paperCurve_sa hcne ht)
  have hvc_cont : Continuous (vCurve c Λ) := by
    have hαc : 0 < alphaC c := by unfold alphaC; positivity
    have hα : 0 ≤ 1 + alphaC c / c ^ 2 := by positivity
    unfold vCurve
    exact (continuous_const.mul ((Real.continuous_rpow_const hα).comp continuous_abs)).neg
  let P : ℝ × ℝ → ℝ → ℝ × ℝ := fun p s => (p.1, vCurve c Λ p.1 + s * (p.2 - vCurve c Λ p.1))
  have hP_cont : Continuous (fun x : (ℝ × ℝ) × ℝ => P x.1 x.2) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((hvc_cont.comp (continuous_fst.comp continuous_fst)).add
        (continuous_snd.mul ((continuous_snd.comp continuous_fst).sub
          (hvc_cont.comp (continuous_fst.comp continuous_fst)))))
  have hR_phi : ContDiffOn ℝ 1 (CriticalCollapse.phiA c Λ θC φC) R := by
    apply contDiffOn_of_locally_contDiffOn
    intro p₀ hp₀
    let U₀ : Set ((ℝ × ℝ) × ℝ) := {x | x.1.1 < 0 ∧ P x.1 x.2 ∈ O_G}
    have hU₀_open : IsOpen U₀ :=
      (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const).inter
        (hO_G.preimage hP_cont)
    have hsub_tube : ∀ s ∈ Icc (0 : ℝ) 1, (p₀, s) ∈ U₀ := by
      intro s hs
      have hP_mem : P p₀ s ∈ R := by
        refine ⟨hp₀.1, hp₀.2.1, ?_, ?_⟩
        · change vCurve c Λ p₀.1 ≤ vCurve c Λ p₀.1 + s * (p₀.2 - vCurve c Λ p₀.1)
          have hnn : 0 ≤ p₀.2 - vCurve c Λ p₀.1 := sub_nonneg.mpr hp₀.2.2.1
          nlinarith [hs.1]
        · change vCurve c Λ p₀.1 + s * (p₀.2 - vCurve c Λ p₀.1) < 0
          have hle : vCurve c Λ p₀.1 + s * (p₀.2 - vCurve c Λ p₀.1) ≤ p₀.2 := by
            have hnn : 0 ≤ p₀.2 - vCurve c Λ p₀.1 := sub_nonneg.mpr hp₀.2.2.1
            nlinarith [hs.2]
          exact hle.trans_lt hp₀.2.2.2
      have hG_p : 0 < G (P p₀ s) :=
        RiiX2.riiR42b_sourceG_pos hL hc2 hP_mem.2.2.2
          ((CompRem183.mem_regionII_iff hΛ hc2 hP_mem.2.2.2).1 hP_mem).2
      exact ⟨hp₀.2.1, hP_mem.2.1, hP_mem.2.2.2, hG_p⟩
    have h_cover : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p₀ ∈ U ∧
        ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, (p, s) ∈ U₀ := by
      have hfam : ∀ s ∈ Icc (0 : ℝ) 1, ∃ u v : Set _,
          IsOpen u ∧ IsOpen v ∧ p₀ ∈ u ∧ s ∈ v ∧ u ×ˢ v ⊆ U₀ := by
        intro s hs
        exact isOpen_prod_iff.mp hU₀_open p₀ s (hsub_tube s hs)
      choose u v hu hv hpu hsv huv using fun s (hs : s ∈ Icc (0 : ℝ) 1) => hfam s hs
      have hIcc : Icc (0 : ℝ) 1 ⊆ ⋃ s : Icc (0 : ℝ) 1, v s.1 s.2 := fun s hs =>
        mem_iUnion.mpr ⟨⟨s, hs⟩, hsv s hs⟩
      obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover (fun s : Icc (0 : ℝ) 1 => v s.1 s.2)
        (fun s => hv s.1 s.2) hIcc
      refine ⟨⋂ s ∈ t, u s.1 s.2, isOpen_biInter_finset (fun s _ => hu s.1 s.2),
        mem_iInter₂.mpr (fun s _ => hpu s.1 s.2), fun p hp s hs => ?_⟩
      obtain ⟨i, hit, hsi⟩ := mem_iUnion₂.mp (ht hs)
      exact huv i.1 i.2 ⟨mem_iInter₂.mp hp i hit, hsi⟩
    obtain ⟨U, hU_open, hp₀U, hU_sub⟩ := h_cover
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀U
    let r₀ := δ / 2
    have hr₀ : 0 < r₀ := half_pos hδ
    let B := Metric.ball p₀ r₀
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hCB_sub : Metric.closedBall p₀ r₀ ⊆ Metric.ball p₀ δ :=
      Metric.closedBall_subset_ball (half_lt_self hδ)
    let DP : ℝ × ℝ → ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p s =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((1 - s) * deriv (vCurve c Λ) p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          s • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let DΨ : ℝ × ℝ → ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p s =>
      (fderiv ℝ qExt (P p s)).comp (DP p s)
    have hqExt_fderiv : ContinuousOn (fderiv ℝ qExt) O_G := by
      have hfd := hqExt_sm.continuousOn_fderivWithin hO_G.uniqueDiffOn le_rfl
      refine hfd.congr fun q hq => ?_
      rw [fderivWithin_of_isOpen hO_G hq]
    have hvc_deriv_cont : ContinuousOn (deriv (vCurve c Λ)) (Iio 0) := by
      have hdc : ContinuousOn (derivWithin (vCurve c Λ) (Iio 0)) (Iio 0) :=
        (hvc_sm.continuousOn_fderivWithin isOpen_Iio.uniqueDiffOn le_rfl).clm_apply continuousOn_const
      refine hdc.congr fun t ht => ?_
      rw [derivWithin_of_isOpen isOpen_Iio ht]
    have hDΨ_cont : ContinuousOn (fun x : (ℝ × ℝ) × ℝ => DΨ x.1 x.2)
        (Metric.closedBall p₀ r₀ ×ˢ Icc (0 : ℝ) 1) := by
      have hDΨ_eq : ∀ x : (ℝ × ℝ) × ℝ, DΨ x.1 x.2 =
          (fderiv ℝ qExt (P x.1 x.2) (1, 0) +
            (1 - x.2) * deriv (vCurve c Λ) x.1.1 * fderiv ℝ qExt (P x.1 x.2) (0, 1)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (x.2 * fderiv ℝ qExt (P x.1 x.2) (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        rintro ⟨p, s⟩
        rw [ContinuousLinearMap.ext_iff]
        rintro ⟨v₁, v₂⟩
        have h1 : DP p s (v₁, v₂) = v₁ • (1, 0) +
            ((1 - s) * deriv (vCurve c Λ) p.1 * v₁ + s * v₂) • (0, 1) := by
          ext <;> simp [DP]
        change fderiv ℝ qExt (P p s) (DP p s (v₁, v₂)) =
          (fderiv ℝ qExt (P p s) (1, 0) +
            (1 - s) * deriv (vCurve c Λ) p.1 * fderiv ℝ qExt (P p s) (0, 1)) * v₁ +
          (s * fderiv ℝ qExt (P p s) (0, 1)) * v₂
        rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hmap_O : MapsTo (fun x : (ℝ × ℝ) × ℝ => P x.1 x.2)
          (Metric.closedBall p₀ r₀ ×ˢ Icc (0 : ℝ) 1) O_G :=
        fun x hx => (hU_sub x.1 (hball_sub (hCB_sub hx.1)) x.2 hx.2).2
      have hmap_Iio : MapsTo (fun x : (ℝ × ℝ) × ℝ => x.1.1)
          (Metric.closedBall p₀ r₀ ×ˢ Icc (0 : ℝ) 1) (Iio 0) :=
        fun x hx => (hU_sub x.1 (hball_sub (hCB_sub hx.1)) 0 ⟨le_rfl, zero_le_one⟩).1
      have h1 : ContinuousOn (fun x : (ℝ × ℝ) × ℝ => fderiv ℝ qExt (P x.1 x.2))
          (Metric.closedBall p₀ r₀ ×ˢ Icc (0 : ℝ) 1) :=
        hqExt_fderiv.comp hP_cont.continuousOn hmap_O
      have h10 : ContinuousOn (fun x : (ℝ × ℝ) × ℝ => fderiv ℝ qExt (P x.1 x.2) (1, 0))
          (Metric.closedBall p₀ r₀ ×ˢ Icc (0 : ℝ) 1) := h1.clm_apply continuousOn_const
      have h01 : ContinuousOn (fun x : (ℝ × ℝ) × ℝ => fderiv ℝ qExt (P x.1 x.2) (0, 1))
          (Metric.closedBall p₀ r₀ ×ˢ Icc (0 : ℝ) 1) := h1.clm_apply continuousOn_const
      have hd : ContinuousOn (fun x : (ℝ × ℝ) × ℝ => deriv (vCurve c Λ) x.1.1)
          (Metric.closedBall p₀ r₀ ×ˢ Icc (0 : ℝ) 1) :=
        hvc_deriv_cont.comp (continuous_fst.comp continuous_fst).continuousOn hmap_Iio
      have hc : ContinuousOn (fun x : (ℝ × ℝ) × ℝ =>
          (fderiv ℝ qExt (P x.1 x.2) (1, 0) +
            (1 - x.2) * deriv (vCurve c Λ) x.1.1 * fderiv ℝ qExt (P x.1 x.2) (0, 1)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (x.2 * fderiv ℝ qExt (P x.1 x.2) (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (Metric.closedBall p₀ r₀ ×ˢ Icc (0 : ℝ) 1) :=
        (((h10.add (((continuousOn_const.sub continuousOn_snd).mul hd).mul h01)).smul
          continuousOn_const)).add ((continuousOn_snd.mul h01).smul continuousOn_const)
      exact hc.congr (fun x _ => hDΨ_eq x)
    have hK_compact : IsCompact (Metric.closedBall p₀ r₀ ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall p₀ r₀).prod isCompact_Icc
    obtain ⟨Bnd, hBnd⟩ := hK_compact.exists_bound_of_continuousOn hDΨ_cont
    let I_ext : ℝ × ℝ → ℝ := fun p => ∫ s in (0 : ℝ)..1, qExt (P p s)
    let I'_ext : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p => ∫ s in (0 : ℝ)..1, DΨ p s
    have hq_cont_B : ∀ q ∈ B, ContinuousOn (fun s => qExt (P q s)) (Icc 0 1) := by
      intro q hqB
      refine hqExt_sm.continuousOn.comp
        (hP_cont.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ _ => mem_univ _)) (fun s hs => ?_)
      exact (hU_sub q (hball_sub (hCB_sub (Metric.ball_subset_closedBall hqB))) s hs).2
    have hD_cont_B : ∀ q ∈ B, ContinuousOn (fun s => DΨ q s) (Icc 0 1) := by
      intro q hqB
      exact hDΨ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs => ⟨Metric.ball_subset_closedBall hqB, hs⟩)
    have hI_fderiv : ∀ p ∈ B, HasFDerivAt I_ext (I'_ext p) p := by
      intro p hpB
      have hp_mem : B ∈ 𝓝 p := hB_open.mem_nhds hpB
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (μ := volume) (bound := fun _ => Bnd) (F := fun q s => qExt (P q s))
        (F' := DΨ) hp_mem ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hp_mem] with q hqB
        rw [uIoc_of_le zero_le_one]
        exact ((hq_cont_B q hqB).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · exact ((hq_cont_B p hpB).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      · rw [uIoc_of_le zero_le_one]
        exact ((hD_cont_B p hpB).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [] with s hs q hqB
        rw [uIoc_of_le zero_le_one] at hs
        exact hBnd (q, s) ⟨Metric.ball_subset_closedBall hqB, Ioc_subset_Icc_self hs⟩
      · filter_upwards [] with s hs q hqB
        rw [uIoc_of_le zero_le_one] at hs
        have hq0 : (q, s) ∈ U₀ := hU_sub q (hball_sub (hCB_sub (Metric.ball_subset_closedBall hqB)))
          s (Ioc_subset_Icc_self hs)
        have hP_fd : HasFDerivAt (fun r : ℝ × ℝ => P r s) (DP q s) q := by
          have hvc_d : HasDerivAt (vCurve c Λ) (deriv (vCurve c Λ) q.1) q.1 := by
            have hd := (((hvc_sm.differentiableOn (by norm_num)) q.1 hq0.1).hasDerivWithinAt).hasDerivAt
              (Iio_mem_nhds hq0.1)
            rwa [derivWithin_of_isOpen isOpen_Iio hq0.1] at hd
          have hvc_fd : HasFDerivAt (fun r : ℝ × ℝ => vCurve c Λ r.1)
              (deriv (vCurve c Λ) q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
            hvc_d.comp_hasFDerivAt q hasFDerivAt_fst
          have hlin : HasFDerivAt (fun r : ℝ × ℝ => vCurve c Λ r.1 + s * (r.2 - vCurve c Λ r.1))
              (((1 - s) * deriv (vCurve c Λ) q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                s • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
            have hsub := hasFDerivAt_snd.sub hvc_fd
            have hm := hsub.const_smul s
            have hadd := hvc_fd.add hm
            convert hadd using 1
            rw [ContinuousLinearMap.ext_iff]
            rintro ⟨v₁, v₂⟩
            change ((1 - s) * deriv (vCurve c Λ) q.1) * v₁ + s * v₂ =
              deriv (vCurve c Λ) q.1 * v₁ + s * (v₂ - deriv (vCurve c Λ) q.1 * v₁)
            ring
          exact hasFDerivAt_fst.prodMk hlin
        have hqExt_fd : HasFDerivAt qExt (fderiv ℝ qExt (P q s)) (P q s) :=
          (((hqExt_sm.differentiableOn (by norm_num) (P q s) hq0.2).differentiableAt
            (hO_G.mem_nhds hq0.2))).hasFDerivAt
        exact hqExt_fd.comp q hP_fd
    have hI'_cont : ContinuousOn I'_ext B := by
      intro p hpB
      refine ContinuousAt.continuousWithinAt ?_
      have hp_mem : B ∈ 𝓝 p := hB_open.mem_nhds hpB
      refine intervalIntegral.continuousAt_of_dominated_interval (μ := volume)
        (bound := fun _ => Bnd) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hp_mem] with q hqB
        rw [uIoc_of_le zero_le_one]
        exact ((hD_cont_B q hqB).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [hp_mem] with q hqB
        filter_upwards [] with s hs
        rw [uIoc_of_le zero_le_one] at hs
        exact hBnd (q, s) ⟨Metric.ball_subset_closedBall hqB, Ioc_subset_Icc_self hs⟩
      · filter_upwards [] with s hs
        rw [uIoc_of_le zero_le_one] at hs
        have hslice : ContinuousOn (fun q : ℝ × ℝ => DΨ q s) B :=
          hDΨ_cont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun q hqB => ⟨Metric.ball_subset_closedBall hqB, Ioc_subset_Icc_self hs⟩)
        exact (hslice p hpB).continuousAt hp_mem
    have hI_sm : ContDiffOn ℝ 1 I_ext B := by
      change ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) I_ext B
      apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        (𝕜 := ℝ) (f := I_ext) (s := B) (n := 0) hB_open.uniqueDiffOn).mpr
      refine ⟨by simp, I'_ext, contDiffOn_zero.mpr hI'_cont,
        fun p hp => (hI_fderiv p hp).hasFDerivWithinAt⟩
    have hphiExt_sm : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ => φE p.1 + (p.2 - vCurve c Λ p.1) * I_ext p) B := by
      have hB_sub_neg : ∀ p ∈ B, p.1 < 0 := fun p hpB =>
        (hU_sub p (hball_sub (hCB_sub (Metric.ball_subset_closedBall hpB))) 0 ⟨le_rfl, zero_le_one⟩).1
      have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => φE p.1) B :=
        hφE_sm.comp contDiffOn_fst hB_sub_neg
      have h2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.2 - vCurve c Λ p.1) B :=
        contDiffOn_snd.sub (hvc_sm.comp contDiffOn_fst hB_sub_neg)
      exact h1.add (h2.mul hI_sm)
    have hphi_eq : EqOn (fun p : ℝ × ℝ => φE p.1 + (p.2 - vCurve c Λ p.1) * I_ext p)
        (CriticalCollapse.phiA c Λ θC φC) (R ∩ B) := by
      intro p ⟨hpR, hpB⟩
      have hφ_eq : φE p.1 = φC p.1 := hφE_eq ⟨hpR.1, hpR.2.1⟩
      have hcomp : (p.2 - vCurve c Λ p.1) * I_ext p =
          ∫ v' in vCurve c Λ p.1..p.2, CriticalCollapse.thetaA c Λ θC (p.1, v') * CriticalCollapse.dvRA c Λ (p.1, v') /
            Real.sqrt (-p.1 / 2) := by
        have hI_eq : I_ext p = ∫ s in (0 : ℝ)..1,
            (CriticalCollapse.thetaA c Λ θC (P p s) * CriticalCollapse.dvRA c Λ (P p s) / Real.sqrt (-p.1 / 2)) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le zero_le_one] at hs
          have hP_mem : P p s ∈ R := by
            refine ⟨hpR.1, hpR.2.1, ?_, ?_⟩
            · change vCurve c Λ p.1 ≤ vCurve c Λ p.1 + s * (p.2 - vCurve c Λ p.1)
              have hnn : 0 ≤ p.2 - vCurve c Λ p.1 := sub_nonneg.mpr hpR.2.2.1
              nlinarith [hs.1]
            · change vCurve c Λ p.1 + s * (p.2 - vCurve c Λ p.1) < 0
              have hle : vCurve c Λ p.1 + s * (p.2 - vCurve c Λ p.1) ≤ p.2 := by
                have hnn : 0 ≤ p.2 - vCurve c Λ p.1 := sub_nonneg.mpr hpR.2.2.1
                nlinarith [hs.2]
              exact hle.trans_lt hpR.2.2.2
          exact hqExt_eq hP_mem
        rw [hI_eq]
        by_cases hdiff : p.2 - vCurve c Λ p.1 = 0
        · have he : p.2 = vCurve c Λ p.1 := sub_eq_zero.mp hdiff
          simp [he]
        · have hsub := intervalIntegral.integral_comp_mul_add
            (fun v' => CriticalCollapse.thetaA c Λ θC (p.1, v') * CriticalCollapse.dvRA c Λ (p.1, v') / Real.sqrt (-p.1 / 2))
            hdiff (vCurve c Λ p.1) (a := (0 : ℝ)) (b := 1)
          simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
          -- `hsub` is `∫ s in 0..1, f ((p.2 - v_C) * s + v_C) = (p.2 - v_C)⁻¹ * ∫ v' in v_C..p.2, f v'`
          have hcomm : (∫ s in (0 : ℝ)..1, CriticalCollapse.thetaA c Λ θC (P p s) * CriticalCollapse.dvRA c Λ (P p s) /
              Real.sqrt (-p.1 / 2)) =
              ∫ s in (0 : ℝ)..1, CriticalCollapse.thetaA c Λ θC (p.1, (p.2 - vCurve c Λ p.1) * s + vCurve c Λ p.1) *
                CriticalCollapse.dvRA c Λ (p.1, (p.2 - vCurve c Λ p.1) * s + vCurve c Λ p.1) /
                Real.sqrt (-p.1 / 2) := by
            refine intervalIntegral.integral_congr fun s _ => ?_
            simp only [P, mul_comm s (p.2 - vCurve c Λ p.1), add_comm (vCurve c Λ p.1)]
          rw [hcomm, hsub]
          field_simp [hdiff]
      dsimp only
      rw [hφ_eq, hcomp]
      rfl
    exact ⟨B, hB_open, Metric.mem_ball_self hr₀, (hphiExt_sm.mono inter_subset_right).congr hphi_eq.symm⟩
  refine ⟨hR_phi, fun p hp => ?_⟩
  have hR_diff : UniqueDiffOn ℝ R := regionII_uniqueDiffOn_sa hcne hΛ
  have hφa_diff : DifferentiableWithinAt ℝ (CriticalCollapse.phiA c Λ θC φC) R p :=
    (hR_phi.differentiableOn (by norm_num)) p hp
  have hmap : MapsTo (fun v' : ℝ => (p.1, v')) (Ico (vCurve c Λ p.1) 0) R :=
    fun v' hv' => ⟨hp.1, hp.2.1, hv'.1, hv'.2⟩
  have hline_fd : HasDerivWithinAt (fun v' => CriticalCollapse.phiA c Λ θC φC (p.1, v'))
      (dvPhiA c Λ uIn θC φC ⟨p, hp⟩) (Ico (vCurve c Λ p.1) 0) p.2 := by
    have hcomp := hφa_diff.hasFDerivWithinAt.comp_hasDerivWithinAt p.2
      ((hasDerivWithinAt_const p.2 (Ico (vCurve c Λ p.1) 0) p.1).prodMk
        (hasDerivWithinAt_id p.2 (Ico (vCurve c Λ p.1) 0))) hmap
    simpa only [Function.comp_def, id_eq, dvPhiA, partialV] using hcomp
  have hchar := (phiACharacterization c hc Λ hΛ θC φC p.1 hp.2.1
    (hθ.continuousOn.mono (fun v' hv' => by
      have hvc_le : vCurve c Λ uIn ≤ vCurve c Λ p.1 := by
        have hle : |p.1| ≤ |uIn| := by
          rw [abs_of_neg hp.2.1, abs_of_neg (hp.1.trans_lt hp.2.1)]
          linarith [hp.1]
        have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
          unfold alphaC; field_simp [hc2.ne']; ring
        unfold vCurve
        rw [hexp, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hle (by positivity)) (by positivity)
      exact ⟨hvc_le.trans hv'.1, hv'.2⟩))).2.1 p.2 ⟨hp.2.2.1, hp.2.2.2⟩
  have hline_char := hchar.mono (fun _ ht => ht.1 : Ico (vCurve c Λ p.1) 0 ⊆ Ici (vCurve c Λ p.1))
  have hu_ico : UniqueDiffWithinAt ℝ (Ico (vCurve c Λ p.1) 0) p.2 :=
    uniqueDiffOn_Ico (vCurve c Λ p.1) 0 p.2 ⟨hp.2.2.1, hp.2.2.2⟩
  exact (hline_fd.derivWithin hu_ico).symm.trans (hline_char.derivWithin hu_ico)

/-- Graph node P:main-proposition-region-ii#scalar-field-approximation-definition
(arXiv v1 L.1486–1497): canonical specialization of the real-parameter theorem. -/
lemma thetaA_eq_sourceG_ratio {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ} (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (θC : ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) :
    CriticalCollapse.thetaA c Λ θC p = θC p.2 *
      (RiiX2.sourceG |Λ| (c ^ 2) (fun _ => 0) p.2 (uCurve c Λ p.2) /
        RiiX2.sourceG |Λ| (c ^ 2) (fun _ => 0) p.2 p.1) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : c ^ 2 < 1 := by rw [hcn]; exact (div_lt_one (by linarith)).2 (by linarith)
  exact thetaA_eq_sourceG_ratio_arbitraryC hc hc1 hΛ θC hp

/-- Graph node P:main-proposition-region-ii#scalar-field-approximation-definition
(arXiv v1 L.1486–1497): canonical specialization of the real-parameter theorem. -/
theorem thetaA_contDiffOn_and_transport {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ} (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (θC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0)) :
    let R := regionII c Λ uIn
    ContDiffOn ℝ 1 (CriticalCollapse.thetaA c Λ θC) R ∧
    (∀ p ∈ R, p.2 = vCurve c Λ p.1 → CriticalCollapse.thetaA c Λ θC p = θC p.2) ∧
    (∀ p ∈ R, partialU R (CriticalCollapse.thetaA c Λ θC) p =
      -(Λ / 2) * (-p.1 / 2) * CriticalCollapse.gammaA c Λ p * CriticalCollapse.thetaA c Λ θC p) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : c ^ 2 < 1 := by rw [hcn]; exact (div_lt_one (by linarith)).2 (by linarith)
  exact thetaA_contDiffOn_and_transport_arbitraryC hc hc1 hΛ θC hθ

/-- Graph node P:main-proposition-region-ii#scalar-field-approximation-definition
(arXiv v1 L.1486–1497): canonical specialization of the real-parameter theorem. -/
theorem phiA_contDiffOn_and_partialV {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ} (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (huIn : uIn < 0)
    (θC φC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφ : ContDiffOn ℝ 1 φC (Ico uIn 0)) :
    let R := regionII c Λ uIn
    ContDiffOn ℝ 1 (CriticalCollapse.phiA c Λ θC φC) R ∧
    (∀ p, ∀ hp : p ∈ R, dvPhiA c Λ uIn θC φC ⟨p, hp⟩ =
      CriticalCollapse.thetaA c Λ θC p * CriticalCollapse.dvRA c Λ p / Real.sqrt (-p.1 / 2)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : c ^ 2 < 1 := by rw [hcn]; exact (div_lt_one (by linarith)).2 (by linarith)
  exact phiA_contDiffOn_and_partialV_arbitraryC hc hc1 hΛ huIn θC φC hθ hφ

/-- Graph node `P:main-proposition-region-ii#scalar-field-approximation-definition`
(arXiv v1 L.1486–1497): for `n ≥ 4`, `Λ < 0`, `c > 0` with `c² = (2n - 1)/(2n)`, for `|u_in|`
sufficiently small in terms of `c, |Λ|`, the `C^∞` Region I solution `(Ω², r, φ)` of
`data-on-curve-C` induces `C¹` traces `θ_𝒞` on `[v_𝒞(u_in), 0)` and `φ_𝒞` on `[u_in, 0)` such
that on `ℛ^II = regionII c Λ u_in`:
1. `CriticalCollapse.thetaA c Λ θ_𝒞` is `C¹` on `ℛ^II`, equals `θ_𝒞` on `𝒞`, and solves the truncated
   `∂_u θ_a = -(Λ/2) (-u/2) γ_a θ_a` transport equation;
2. `CriticalCollapse.phiA c Λ θ_𝒞 φ_𝒞` satisfies `phiACharacterization` (initial value on `𝒞`,
   `HasDerivWithinAt` in `v`, uniqueness) and is `C¹` on `ℛ^II`;
3. `dvPhiA` and `duPhiA` are the within-`ℛ^II` partial derivatives of `CriticalCollapse.phiA`, and
   `dvPhiA c Λ uIn θ_𝒞 φ_𝒞 ⟨p, hp⟩ = CriticalCollapse.thetaA c Λ θ_𝒞 p * CriticalCollapse.dvRA c Λ p / √(-p.1 / 2)` for all `p ∈ ℛ^II`. -/
theorem scalarFieldApproximationDefinition (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc : 0 < c) (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    ∃ U > 0, ∃ A > 0, ∀ uIn ∈ Ico (-U) 0,
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let R := regionII c Λ uIn
        let θC : ℝ → ℝ := fun v =>
          Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
            partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω2 r φ) ∧
        HasCenterData RI (phiCenterLog c) Ω2 r φ ∧
        HasCurveCData c Λ uIn RI A Ω2 r φ ∧
        ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0) ∧
        ContDiffOn ℝ 1 φC (Ico uIn 0) ∧
        ContDiffOn ℝ 1 (CriticalCollapse.thetaA c Λ θC) R ∧
        (∀ p ∈ R, p.2 = vCurve c Λ p.1 → CriticalCollapse.thetaA c Λ θC p = θC p.2) ∧
        (∀ p ∈ R, partialU R (CriticalCollapse.thetaA c Λ θC) p =
          -(Λ / 2) * (-p.1 / 2) * CriticalCollapse.gammaA c Λ p * CriticalCollapse.thetaA c Λ θC p) ∧
        (∀ u ∈ Ico uIn 0,
          CriticalCollapse.phiA c Λ θC φC (u, vCurve c Λ u) = φC u ∧
          (∀ v ∈ Ico (vCurve c Λ u) 0,
            HasDerivWithinAt (fun v' => CriticalCollapse.phiA c Λ θC φC (u, v'))
              (CriticalCollapse.thetaA c Λ θC (u, v) * CriticalCollapse.dvRA c Λ (u, v) / Real.sqrt (-u / 2))
              (Ici (vCurve c Λ u)) v) ∧
          ∀ g : ℝ → ℝ, g (vCurve c Λ u) = φC u →
            (∀ v ∈ Ico (vCurve c Λ u) 0,
              HasDerivWithinAt g
                (CriticalCollapse.thetaA c Λ θC (u, v) * CriticalCollapse.dvRA c Λ (u, v) / Real.sqrt (-u / 2))
                (Ici (vCurve c Λ u)) v) →
            ∀ v ∈ Ico (vCurve c Λ u) 0, g v = CriticalCollapse.phiA c Λ θC φC (u, v)) ∧
        ContDiffOn ℝ 1 (CriticalCollapse.phiA c Λ θC φC) R ∧
        (∀ p, ∀ hp : p ∈ R, dvPhiA c Λ uIn θC φC ⟨p, hp⟩ =
          CriticalCollapse.thetaA c Λ θC p * CriticalCollapse.dvRA c Λ p / Real.sqrt (-p.1 / 2)) ∧
        (∀ p, ∀ hp : p ∈ R, dvPhiA c Λ uIn θC φC ⟨p, hp⟩ = partialV R (CriticalCollapse.phiA c Λ θC φC) p ∧
          duPhiA c Λ uIn θC φC ⟨p, hp⟩ = partialU R (CriticalCollapse.phiA c Λ θC φC) p) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : 3 / 4 ≤ c ^ 2 := by
    rw [hcn, le_div_iff₀ (by positivity)]
    linarith
  have hc2 : c ^ 2 < 1 := by rw [hcn]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hc0 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hα : 0 < 2 - alphaC c := by
    unfold alphaC
    nlinarith [mul_pos (show 0 < 1 - c ^ 2 by linarith) (show 0 < c ^ 2 + 2 by positivity)]
  obtain ⟨U₀, hU₀, A, hA, hC⟩ := Riid288.mainPropositionRegionII_dataOnCurveC Λ hΛ c hc1 hc2
  let UB := Riabc272.bootstrapThreshold Λ (c ^ 2) (Riid288.curveK c Λ)
  have hUB : 0 < UB := Riabc272.riaBc_threshold_positive hΛ hc1 hc2 (Riid288.curveK_pos c hΛ)
  let U₁ := (1 / (4 * A)) ^ (1 / (2 - alphaC c))
  let U₂ := (1 / (8 * A)) ^ (1 / 2 : ℝ)
  have hU₁ : 0 < U₁ := Real.rpow_pos_of_pos (by positivity) _
  have hU₂ : 0 < U₂ := Real.rpow_pos_of_pos (by positivity) _
  let U := min U₀ (min UB (min U₁ U₂))
  refine ⟨U, lt_min hU₀ (lt_min hUB (lt_min hU₁ hU₂)), A, hA, fun uIn huIn => ?_⟩
  have huIn₀ : uIn ∈ Ico (-U₀) 0 :=
    ⟨by linarith [huIn.1, min_le_left U₀ (min UB (min U₁ U₂))], huIn.2⟩
  have huIn_B : uIn ∈ Ico (-UB) 0 :=
    ⟨by linarith [huIn.1, min_le_right U₀ (min UB (min U₁ U₂)),
      min_le_left UB (min U₁ U₂)], huIn.2⟩
  obtain ⟨Ω2, r, φ, hsol, hctr, hdata⟩ := hC uIn huIn₀
  refine ⟨Ω2, r, φ, hsol, hctr, hdata, ?_⟩
  let RI := regionI c Λ uIn
  let R := regionII c Λ uIn
  let θC : ℝ → ℝ := fun v =>
    Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
      partialV RI r (uCurve c Λ v, v)
  let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
  have hr_sol := hsol 3 (by norm_num)
  have hRI_diff : UniqueDiffOn ℝ RI := hr_sol.2.1
  have hr_sm3 : ContDiffOn ℝ 3 r RI := hr_sol.2.2.2.1.of_le (by norm_cast)
  have hφ_sm3 : ContDiffOn ℝ 3 φ RI := hr_sol.2.2.2.2.1
  have hrv_sm : ContDiffOn ℝ 1 (partialV RI r) RI :=
    (DoubleNull.contDiffOn_partialV (n := 2) hr_sm3 hRI_diff).of_le (by norm_num)
  have hφv_sm : ContDiffOn ℝ 1 (partialV RI φ) RI :=
    DoubleNull.contDiffOn_partialV (n := 1) (hφ_sm3.of_le (by norm_num)) hRI_diff
  have hr_sm1 : ContDiffOn ℝ 1 r RI := hr_sm3.of_le (by norm_num)
  have hφ_sm1 : ContDiffOn ℝ 1 φ RI := hφ_sm3.of_le (by norm_num)
  have hvc_sm : ContDiffOn ℝ 1 (vCurve c Λ) (Iio 0) := by
    have hpc : ContDiffOn ℝ 1 (XiOde.paperCurve Λ c) (Iio 0) :=
      (XiOde.sourceCurve_C1 _ c).mono (fun _ ht => ht)
    exact hpc.congr (fun t ht => vCurve_eq_paperCurve_sa hc.ne' ht)
  have huc_sm : ContDiffOn ℝ 1 (uCurve c Λ) (Iio 0) := by
    have ha : ContDiffOn ℝ ∞ (fun v : ℝ => |v|) (Iio 0) :=
      contDiffOn_id.neg.congr (fun v hv => abs_of_neg hv)
    have hne : ∀ v ∈ Iio (0 : ℝ), |v| ≠ 0 := fun v hv => abs_ne_zero.mpr hv.ne
    have hK : 0 < RiiX2.curveK |Λ| (c ^ 2) := RiiX2.curveK_pos (abs_pos.mpr hΛ.ne)
    have hcu : ContDiffOn ℝ 1 (RiiX2.curveU |Λ| (c ^ 2)) (Iio 0) :=
      ((((ha.div_const (RiiX2.curveK |Λ| (c ^ 2))).rpow_const_of_ne
        (fun v hv => div_ne_zero (hne v hv) hK.ne')).neg)).of_le (by simp)
    exact hcu.congr (fun v hv => Mixed204.uCurve_eq_curveU hΛ.ne hc0 hv)
  have h_curve_mem : ∀ p ∈ curveC c Λ uIn,
      p ∈ RI ∧ 0 < r p ∧ partialV RI r p ≠ 0 := by
    intro p hp
    obtain ⟨_, _, _, hYhalf, _, hv0, hpRI, _⟩ := Riid288.curveC_mem_regionI hΛ hc1 hc2 huIn_B hp
    obtain ⟨_, _, _, _, hr_err, _, hdvr_err, _⟩ := hdata p hp
    have hp_abs_le : |p.1| ≤ U := by
      rw [abs_of_neg hp.2.1]
      linarith [hp.1, huIn.1]
    have hU1_le : U ≤ U₁ :=
      (min_le_right U₀ _).trans ((min_le_right UB _).trans (min_le_left U₁ U₂))
    have hU2_le : U ≤ U₂ :=
      (min_le_right U₀ _).trans ((min_le_right UB _).trans (min_le_right U₁ U₂))
    have hdvr_pos : 0 < partialV RI r p := by
      have h1 : |p.1| ^ (2 - alphaC c) ≤ 1 / (4 * A) := by
        calc
          |p.1| ^ (2 - alphaC c) ≤ U₁ ^ (2 - alphaC c) :=
            Real.rpow_le_rpow (abs_nonneg _) (hp_abs_le.trans hU1_le) hα.le
          _ = 1 / (4 * A) := by
            dsimp [U₁]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
      have h2 : A * |p.1| ^ (2 - alphaC c) ≤ 1 / 4 := by
        calc
          A * |p.1| ^ (2 - alphaC c) ≤ A * (1 / (4 * A)) :=
            mul_le_mul_of_nonneg_left h1 hA.le
          _ = 1 / 4 := by field_simp [hA.ne']
      linarith [(abs_le.mp hdvr_err).1]
    have hr_pos : 0 < r p := by
      have hup : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
      have h1 : |p.1| ^ 2 ≤ 1 / (8 * A) := by
        have hle : |p.1| ≤ U₂ := hp_abs_le.trans hU2_le
        calc
          |p.1| ^ (2 : ℕ) = |p.1| ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
          _ ≤ U₂ ^ (2 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) hle (by positivity)
          _ = 1 / (8 * A) := by
            dsimp [U₂]
            rw [← Real.rpow_mul (by positivity)]
            norm_num
      have h2 : A * |p.1| ^ 3 ≤ |p.1| / 8 := by
        calc
          A * |p.1| ^ 3 = (A * |p.1| ^ 2) * |p.1| := by ring
          _ ≤ (A * (1 / (8 * A))) * |p.1| := by gcongr
          _ = |p.1| / 8 := by field_simp [hA.ne']
      have hmid : |p.1| / 4 ≤ (p.2 - p.1) / 2 := by
        have hv_abs : -p.2 ≤ (-p.1) / 2 := by
          rw [← abs_of_neg hv0, ← abs_of_neg hp.2.1]
          exact hYhalf
        rw [abs_of_neg hp.2.1]
        linarith
      linarith [(abs_le.mp hr_err).1]
    exact ⟨hpRI, hr_pos, hdvr_pos.ne'⟩
  have hθC_sm : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0) := by
    have hmap : MapsTo (fun v : ℝ => (uCurve c Λ v, v)) (Ico (vCurve c Λ uIn) 0) RI := by
      intro v hv
      have hpC : (uCurve c Λ v, v) ∈ curveC c Λ uIn :=
        (Riid288.mem_curveC_iff_uCurve hc0 hΛ huIn.2).2 ⟨hv, rfl⟩
      exact (h_curve_mem _ hpC).1
    have huc_ico : ContDiffOn ℝ 1 (uCurve c Λ) (Ico (vCurve c Λ uIn) 0) :=
      huc_sm.mono (fun _ hv => hv.2)
    have hpair : ContDiffOn ℝ 1 (fun v : ℝ => (uCurve c Λ v, v)) (Ico (vCurve c Λ uIn) 0) :=
      huc_ico.prodMk contDiffOn_id
    have hr_comp : ContDiffOn ℝ 1 (fun v : ℝ => r (uCurve c Λ v, v)) (Ico (vCurve c Λ uIn) 0) :=
      hr_sm1.comp hpair hmap
    have hr_pos : ∀ v ∈ Ico (vCurve c Λ uIn) 0, r (uCurve c Λ v, v) ≠ 0 := by
      intro v hv
      have hpC : (uCurve c Λ v, v) ∈ curveC c Λ uIn :=
        (Riid288.mem_curveC_iff_uCurve hc0 hΛ huIn.2).2 ⟨hv, rfl⟩
      exact (h_curve_mem _ hpC).2.1.ne'
    have hrv_ne : ∀ v ∈ Ico (vCurve c Λ uIn) 0, partialV RI r (uCurve c Λ v, v) ≠ 0 := by
      intro v hv
      have hpC : (uCurve c Λ v, v) ∈ curveC c Λ uIn :=
        (Riid288.mem_curveC_iff_uCurve hc0 hΛ huIn.2).2 ⟨hv, rfl⟩
      exact (h_curve_mem _ hpC).2.2
    exact ((hr_comp.sqrt hr_pos).mul (hφv_sm.comp hpair hmap)).div
      (hrv_sm.comp hpair hmap) hrv_ne
  have hφC_sm : ContDiffOn ℝ 1 φC (Ico uIn 0) := by
    have hmap : MapsTo (fun u : ℝ => (u, vCurve c Λ u)) (Ico uIn 0) RI := by
      intro u hu
      have hpC : (u, vCurve c Λ u) ∈ curveC c Λ uIn :=
        Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩
      exact (h_curve_mem _ hpC).1
    have hvc_ico : ContDiffOn ℝ 1 (vCurve c Λ) (Ico uIn 0) := hvc_sm.mono (fun _ hu => hu.2)
    exact hφ_sm1.comp (contDiffOn_id.prodMk hvc_ico) hmap
  obtain ⟨hθa_sm, hθa_C, hθa_tr⟩ := thetaA_contDiffOn_and_transport hn hc hcn hΛ θC hθC_sm
  obtain ⟨hφa_sm, hφa_dv⟩ := phiA_contDiffOn_and_partialV hn hc hcn hΛ huIn.2 θC φC hθC_sm hφC_sm
  refine ⟨hθC_sm, hφC_sm, hθa_sm, hθa_C, hθa_tr, ?_, hφa_sm, hφa_dv, fun p _ => ⟨rfl, rfl⟩⟩
  intro u hu
  have hvc_le : vCurve c Λ uIn ≤ vCurve c Λ u := by
    have hle : |u| ≤ |uIn| := by
      rw [abs_of_neg hu.2, abs_of_neg huIn.2]
      linarith [hu.1]
    have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
      unfold alphaC; field_simp [hc0.ne']; ring
    unfold vCurve
    rw [hexp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hle (by positivity)) (by positivity)
  exact phiACharacterization c hc Λ hΛ θC φC u hu.2
    (hθC_sm.continuousOn.mono (fun v hv => ⟨hvc_le.trans hv.1, hv.2⟩))

end CriticalCollapse.Rii295


