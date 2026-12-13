module

public import CriticalCollapse.Proofs.BdFam.RadiusClosure
public import CriticalCollapse.Proofs.BdFam.ScalarClosure
public import CriticalCollapse.Proofs.BdFam.IncomingNphi
public import CriticalCollapse.Proofs.BdFam.SourceGbar

@[expose] public section

namespace CriticalCollapse.BdFam.C2

open Set Gt36 BdBondi MeasureTheory intervalIntegral Source

/-- Graph node BD-R, quantitative step of BDFAM-CLOSE section 2.1(i)–(ii).
The maximum of |r|/|u| is taken only for the fixed closed rectangle and then
absorbed. Its resulting bound depends on the boundary constants alone. -/
theorem radius_uniform_upper {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {Lambda uIn uEnd wEnd a CB G0 CO : ℝ}
    (hsol : IsDoubleNullSolution 2 Lambda D Omega2 r phi)
    (hi : D ⊆ closure (interior D))
    (hu : uIn ≤ uEnd) (huEnd : uEnd < 0) (huIn : |uIn| ≤ 1) (hw : wEnd ≤ 0)
    (hDomain : Icc uIn uEnd ×ˢ Icc wEnd 0 ⊆ D)
    (ha : 0 ≤ a) (hCB : 0 ≤ CB) (hG0 : 0 ≤ G0) (hCO : 0 ≤ CO)
    (hOutgoing : ∀ w ∈ Icc wEnd 0, |r (uEnd, w)| ≤ CB * |uEnd|)
    (hIncoming : ∀ u ∈ Icc uIn uEnd, |partialU D r (u, wEnd)| ≤ G0)
    (hLapse : ∀ p ∈ Icc uIn uEnd ×ˢ Icc wEnd 0,
      |Omega2 p| ≤ CO * |p.1| ^ a)
    (hsmall : |Lambda| * CO * |wEnd| ≤ 1) :
    ∀ p ∈ Icc uIn uEnd ×ˢ Icc wEnd 0,
      |r p| ≤ (2 * (CB + G0)) * |p.1| := by
  let S := Icc uIn uEnd ×ˢ Icc wEnd 0
  have hneg : ∀ u ∈ Icc uIn uEnd, u < 0 := fun u hu => hu.2.trans_lt huEnd
  have hU : ∀ u ∈ Icc uIn uEnd, 0 < |u| ∧ |u| ≤ 1 := by
    intro u huI
    refine ⟨abs_pos.mpr (hneg u huI).ne, ?_⟩
    rw [abs_of_neg (hneg u huI)]
    rw [abs_of_neg (hu.trans_lt huEnd)] at huIn
    linarith [huI.1]
  have hr1 : ContDiffOn ℝ 1 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hg1 : ContDiffOn ℝ 1 (bondiGammabar D r) D :=
    contDiffOn_const.mul ((Calc.contDiffOn_partialU hsol.2.1 hsol.2.2.2.1).of_le (by norm_num))
  have hcont : ContinuousOn (fun p : ℝ × ℝ => |r p| / |p.1|) S :=
    (hr1.continuousOn.mono hDomain).abs.div continuous_fst.continuousOn.abs
      (fun p hp => (hU p.1 hp.1).1.ne')
  obtain ⟨pm, hpm, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show S.Nonempty from ⟨(uEnd, 0), ⟨⟨hu, le_rfl⟩, ⟨hw, le_rfl⟩⟩⟩) hcont
  let rho := |r pm| / |pm.1|
  have hrho : 0 ≤ rho := div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsup : ∀ p ∈ S, |r p| ≤ rho * |p.1| := by
    intro p hp
    exact (div_le_iff₀ (hU p.1 hp.1).1).mp (hmax hp)
  have hgamma : ∀ p ∈ S, |bondiGammabar D r p| ≤
      2 * G0 + |Lambda| * CO * |wEnd| * rho := by
    intro p hp
    have hvar := chart_variation_V hp.2.1 hsol.2.1
      (fun w hw => hDomain ⟨hp.1, ⟨hw.1, hw.2.trans hp.2.2⟩⟩) hg1
      (M := |Lambda| * CO * rho) (by
        intro w hwI
        have hpt : (p.1, w) ∈ S := ⟨hp.1, hwI.1, hwI.2.trans hp.2.2⟩
        rw [BdBondi.bdBondi_gammabar_w hsol (hDomain hpt) (hi (hDomain hpt)), abs_mul, abs_mul,
          abs_neg]
        calc
          _ ≤ |Lambda| * (CO * |p.1| ^ a) * (rho * |p.1|) := by
            gcongr
            · exact hLapse _ hpt
            · exact hsup _ hpt
          _ = |Lambda| * CO * rho * (|p.1| ^ a * |p.1|) := by ring
          _ ≤ |Lambda| * CO * rho * (1 * 1) := by
            gcongr
            · exact Real.rpow_le_one (abs_nonneg _) (hU _ hp.1).2 ha
            · exact (hU _ hp.1).2
          _ = _ := by ring)
    have hstart : |bondiGammabar D r (p.1, wEnd)| ≤ 2 * G0 := by
      simpa only [bondiGammabar, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
        mul_le_mul_of_nonneg_left (hIncoming p.1 hp.1) (by norm_num : (0 : ℝ) ≤ 2)
    have hlen : p.2 - wEnd ≤ |wEnd| := by rw [abs_of_nonpos hw]; linarith [hp.2.2]
    calc
      _ ≤ |bondiGammabar D r (p.1, wEnd)| +
        |bondiGammabar D r p - bondiGammabar D r (p.1, wEnd)| := by
          simpa only [add_sub_cancel] using
            abs_add_le (bondiGammabar D r (p.1, wEnd))
              (bondiGammabar D r p - bondiGammabar D r (p.1, wEnd))
      _ ≤ 2 * G0 + |wEnd| * (|Lambda| * CO * rho) :=
        add_le_add hstart (hvar.trans (mul_le_mul_of_nonneg_right hlen (by positivity)))
      _ = _ := by ring
  have hbound : ∀ p ∈ S, |r p| ≤
      (CB + G0 + |Lambda| * CO * |wEnd| * rho / 2) * |p.1| := by
    intro p hp
    have hvar := chart_variation_U hp.1.2 hsol.2.1
      (fun u huI => hDomain ⟨⟨hp.1.1.trans huI.1, huI.2⟩, hp.2⟩) hr1
      (M := G0 + |Lambda| * CO * |wEnd| * rho / 2) (by
        intro u huI
        have hg := hgamma (u, p.2) ⟨⟨hp.1.1.trans huI.1, huI.2⟩, hp.2⟩
        simp only [bondiGammabar, abs_mul, abs_neg,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hg
        linarith)
    have hEnd : |uEnd| ≤ |p.1| := by
      rw [abs_of_neg huEnd, abs_of_neg (hneg _ hp.1)]; linarith [hp.1.2]
    have hlen : uEnd - p.1 ≤ |p.1| := by rw [abs_of_neg (hneg _ hp.1)]; linarith
    calc
      _ ≤ |r (uEnd, p.2)| + |r (uEnd, p.2) - r p| := by
        simpa only [sub_sub_cancel] using abs_sub (r (uEnd, p.2)) (r (uEnd, p.2) - r p)
      _ ≤ CB * |uEnd| + (uEnd - p.1) *
        (G0 + |Lambda| * CO * |wEnd| * rho / 2) := add_le_add (hOutgoing _ hp.2) hvar
      _ ≤ CB * |p.1| + |p.1| * (G0 + |Lambda| * CO * |wEnd| * rho / 2) := by gcongr
      _ = _ := by ring
  have hclose : rho ≤ CB + G0 + |Lambda| * CO * |wEnd| * rho / 2 :=
    (div_le_iff₀ (hU pm.1 hpm.1).1).mpr (hbound pm hpm)
  have hcoeff := mul_le_mul_of_nonneg_right hsmall hrho
  have hfinal : rho ≤ 2 * (CB + G0) := by nlinarith
  intro p hp
  exact (hsup p hp).trans (mul_le_mul_of_nonneg_right hfinal (abs_nonneg _))

/-- Graph node BD-R, lower bound from BDFAM-CLOSE section 2.1(iii):
positive outgoing radius derivative propagates the strip-1 lower bound. -/
theorem radius_lower_from_boundary {D : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ} {u wEnd w C1 : ℝ}
    (hw : wEnd ≤ w) (hD : UniqueDiffOn ℝ D)
    (hDomain : ∀ x ∈ Icc wEnd w, (u, x) ∈ D)
    (hr : ContDiffOn ℝ 1 r D)
    (hvr : ∀ x ∈ Icc wEnd w, 0 ≤ partialV D r (u, x))
    (hIncoming : C1⁻¹ * |u| ≤ r (u, wEnd)) :
    C1⁻¹ * |u| ≤ r (u, w) := by
  have h := chart_slice_REG hw hD hDomain hr
  have heq := integral_eq_sub_of_hasDeriv_right_of_le hw h.1 h.2.1 h.2.2
  have hnon := integral_nonneg hw hvr (μ := volume)
  rw [heq] at hnon
  linarith

/-- Graph node BD-R, uniform radius comparison in BDFAM-CLOSE section 2.1.
All radius constants are computed from the incoming and outgoing boundary
data. No supremum constant occurs among the hypotheses. -/
theorem radius_uniform_comparison {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {Lambda uIn uEnd wEnd a CB G0 CO C1 : ℝ}
    (hsol : IsDoubleNullSolution 2 Lambda D Omega2 r phi)
    (hi : D ⊆ closure (interior D))
    (hu : uIn ≤ uEnd) (huEnd : uEnd < 0) (huIn : |uIn| ≤ 1) (hw : wEnd ≤ 0)
    (hDomain : Icc uIn uEnd ×ˢ Icc wEnd 0 ⊆ D)
    (ha : 0 ≤ a) (hCB : 0 ≤ CB) (hG0 : 0 ≤ G0) (hCO : 0 ≤ CO) (hC1 : 0 < C1)
    (hOutgoing : ∀ w ∈ Icc wEnd 0, |r (uEnd, w)| ≤ CB * |uEnd|)
    (hIncoming : ∀ u ∈ Icc uIn uEnd,
      C1⁻¹ * |u| ≤ r (u, wEnd) ∧ |partialU D r (u, wEnd)| ≤ G0)
    (hLapse : ∀ p ∈ Icc uIn uEnd ×ˢ Icc wEnd 0,
      |Omega2 p| ≤ CO * |p.1| ^ a)
    (hvr : ∀ p ∈ Icc uIn uEnd ×ˢ Icc wEnd 0, 0 ≤ partialV D r p)
    (hsmall : |Lambda| * CO * |wEnd| ≤ 1) :
    ∀ p ∈ Icc uIn uEnd ×ˢ Icc wEnd 0,
      (max C1 (2 * (CB + G0)))⁻¹ * |p.1| ≤ r p ∧
      r p ≤ max C1 (2 * (CB + G0)) * |p.1| := by
  have hupper := radius_uniform_upper hsol hi hu huEnd huIn hw hDomain ha hCB hG0 hCO
    hOutgoing (fun u hu => (hIncoming u hu).2) hLapse hsmall
  have hInv : (max C1 (2 * (CB + G0)))⁻¹ ≤ C1⁻¹ :=
    (inv_le_inv₀ (hC1.trans_le (le_max_left _ _)) hC1).2 (le_max_left _ _)
  intro p hp
  refine ⟨?_, (le_abs_self _).trans ((hupper p hp).trans ?_)⟩
  · apply (mul_le_mul_of_nonneg_right hInv (abs_nonneg _)).trans
    exact radius_lower_from_boundary hp.2.1 hsol.2.1
      (fun w hw => hDomain ⟨hp.1, hw.1, hw.2.trans hp.2.2⟩)
      (hsol.2.2.2.1.of_le (by norm_num))
      (fun w hw => hvr _ ⟨hp.1, hw.1, hw.2.trans hp.2.2⟩) (hIncoming _ hp.1).1
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- Graph node BD-R, threshold step of BDFAM-CLOSE section 2.1(ii).
The landed BD-SMALL cutoff and BD-V remove epsilon and the initial cone
from the radius comparison constant and from its threshold. These are the
primitive boundary/G0 projections of the source transport argument. -/
theorem bdR_uniform_from_boundary_bounds {J : Type*} {n : ℕ} (hn : 0 < n)
    {D : J → Set (ℝ × ℝ)} {Omega2 r phi : J → ℝ × ℝ → ℝ}
    {uIn uEnd wEnd V eps : J → ℝ} {Lambda a CB G0 CO C1 KV kappa : ℝ}
    (hsol : ∀ j, IsDoubleNullSolution 2 Lambda (D j) (Omega2 j) (r j) (phi j))
    (hi : ∀ j, D j ⊆ closure (interior (D j)))
    (hu : ∀ j, uIn j ≤ uEnd j ∧ uEnd j < 0 ∧ |uIn j| ≤ 1)
    (hw : ∀ j, wEnd j ≤ 0)
    (hDomain : ∀ j, Icc (uIn j) (uEnd j) ×ˢ Icc (wEnd j) 0 ⊆ D j)
    (ha : 0 ≤ a) (hCB : 0 ≤ CB) (hG0 : 0 ≤ G0) (hCO : 0 ≤ CO)
    (hC1 : 0 < C1) (hkappa : 0 ≤ kappa)
    (hOutgoing : ∀ j w, w ∈ Icc (wEnd j) 0 → |r j (uEnd j, w)| ≤ CB * |uEnd j|)
    (hIncoming : ∀ j u, u ∈ Icc (uIn j) (uEnd j) →
      C1⁻¹ * |u| ≤ r j (u, wEnd j) ∧ |partialU (D j) (r j) (u, wEnd j)| ≤ G0)
    (hLapse : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (wEnd j) 0 →
      |Omega2 j p| ≤ CO * |p.1| ^ a)
    (hvr : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (wEnd j) 0 →
      0 ≤ partialV (D j) (r j) p)
    (hBDV : ∀ j,
      |V j| ≤ KV * |Elem.uEps (eps j)| ^ (1 / (n : ℝ)) ∧
      |V j| ^ n ≤ 2 * KV ^ n * |Elem.uEps (eps j)| ^ ((a + 2) / 2) ∧
      |V j| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps (eps j)| ^ (a + 2) ∧
      |wEnd j| ≤ kappa * |V j|) :
    ∃ Cr epsR : ℝ, 0 < Cr ∧ 0 < epsR ∧ ∀ j,
      0 < eps j → eps j ≤ epsR →
      ∀ p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (wEnd j) 0,
        Cr⁻¹ * |p.1| ≤ r j p ∧ r j p ≤ Cr * |p.1| := by
  let M := max 1 (|Lambda| * CO * kappa * KV)
  have hM : 1 ≤ M := le_max_left _ _
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcut := BdSmall2.bdSmall_supremum (by positivity : 0 < 1 / (n : ℝ)) hM
  refine ⟨max C1 (2 * (CB + G0)), min 1 (BdSmall2.epsBarSup (1 / (n : ℝ)) M),
    hC1.trans_le (le_max_left _ _), lt_min (by norm_num) hcut.1, ?_⟩
  intro j heps hsmall
  have heps1 : eps j ≤ 1 := hsmall.trans (min_le_left _ _)
  have hcutj := hcut.2.2 (eps j) heps (hsmall.trans (min_le_right _ _))
  have hsmallj : |Lambda| * CO * |wEnd j| ≤ 1 := by
    calc
      _ ≤ |Lambda| * CO * (kappa * |V j|) := by gcongr; exact (hBDV j).2.2.2
      _ ≤ |Lambda| * CO * (kappa * (KV * |Elem.uEps (eps j)| ^ (1 / (n : ℝ)))) := by
        gcongr; exact (hBDV j).1
      _ = (|Lambda| * CO * kappa * KV) * |Elem.uEps (eps j)| ^ (1 / (n : ℝ)) := by ring
      _ ≤ M * |Elem.uEps (eps j)| ^ (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ eps j := hcutj
      _ ≤ 1 := heps1
  exact radius_uniform_comparison (hsol j) (hi j) (hu j).1 (hu j).2.1 (hu j).2.2
    (hw j) (hDomain j) ha hCB hG0 hCO hC1 (hOutgoing j) (hIncoming j) (hLapse j)
    (hvr j) hsmallj


/-- Graph nodes BD-NPHI and BD-AT0, S2-C0 transport step
(BDFAM-CLOSE section 2.1(iv)): the wave equation gives the square-root
radius integrating factor, with frozen derivatives on a closed chart. -/
theorem scalar_integrating_factor_REG {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {Lambda u a b : ℝ}
    (hsol : IsDoubleNullSolution 2 Lambda D Omega2 r phi)
    (hab : a ≤ b)
    (hDomain : ∀ x ∈ Icc a b, (u, x) ∈ D ∧ (u, x) ∈ closure (interior D))
    (hr : ∀ x ∈ Icc a b, 0 < r (u, x)) :
    ContinuousOn (fun x => Real.sqrt (r (u, x)) * partialU D phi (u, x)) (Icc a b) ∧
    (∀ x ∈ Ioo a b, HasDerivWithinAt
      (fun y => Real.sqrt (r (u, y)) * partialU D phi (u, y))
      (-(partialU D r (u, x) * partialV D phi (u, x)) / (2 * Real.sqrt (r (u, x))))
      (Ioi x) x) ∧
    IntervalIntegrable
      (fun x => -(partialU D r (u, x) * partialV D phi (u, x)) /
        (2 * Real.sqrt (r (u, x)))) volume a b := by
  have hr1 : ContDiffOn ℝ 1 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hphi2 : ContDiffOn ℝ 2 phi D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hX1 : ContDiffOn ℝ 1 (partialU D phi) D :=
    Calc.contDiffOn_partialU hsol.2.1 hphi2
  have hR := chart_slice_REG hab hsol.2.1 (fun x hx => (hDomain x hx).1) hr1
  have hX := chart_slice_REG hab hsol.2.1 (fun x hx => (hDomain x hx).1) hX1
  have hc : ContinuousOn (fun x : ℝ => (u, x)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hru : ContinuousOn (fun x => partialU D r (u, x)) (Icc a b) :=
    (Calc.contDiffOn_partialU hsol.2.1 hr1).continuousOn.comp hc
      (fun x hx => (hDomain x hx).1)
  have hpv : ContinuousOn (fun x => partialV D phi (u, x)) (Icc a b) :=
    (Calc.contDiffOn_partialV hsol.2.1 hphi2).continuousOn.comp hc
      (fun x hx => (hDomain x hx).1)
  refine ⟨hR.1.sqrt.mul hX.1, ?_, ?_⟩
  · intro x hx
    have hxI : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hr0 := hr x hxI
    have hs : Real.sqrt (r (u, x)) ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
    have hd := ((hR.2.1 x hx).sqrt hr0.ne').mul (hX.2.1 x hx)
    have hw := BdBondi.bdBondi_nullPhi_w hsol
      (hDomain x hxI).1 (hDomain x hxI).2 hr0.ne'
    convert hd using 1
    rw [hw]
    field_simp [hs, hr0.ne']
    rw [Real.sq_sqrt hr0.le]
    ring
  · exact ((hru.mul hpv).neg.div (hR.1.sqrt.const_mul 2)
      (fun x hx => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hr x hx)).ne')).intervalIntegrable_of_Icc hab

/-- Graph nodes BD-NPHI and BD-AT0, S2-C0 section 2.1(iv):
comparison of square roots uses only the two-sided radius estimate. -/
theorem scalar_sqrt_comparison {U Cr r : ℝ} (hU : 0 < U) (hCr : 1 ≤ Cr)
    (hr : U / Cr ≤ r ∧ r ≤ Cr * U) :
    Real.sqrt U / Cr ≤ Real.sqrt r ∧ Real.sqrt r ≤ Cr * Real.sqrt U := by
  have hCr0 : 0 < Cr := by linarith
  have hr0 : 0 < r := (div_pos hU hCr0).trans_le hr.1
  have hCr2 : Cr ≤ Cr ^ 2 := by nlinarith
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt hU.le]
    apply (div_le_iff₀ (sq_pos_of_pos hCr0)).2
    have h1 := (div_le_iff₀ hCr0).mp hr.1
    have h2 := mul_le_mul_of_nonneg_right hCr2 hr0.le
    nlinarith
  · apply (Real.sqrt_le_left (mul_nonneg hCr0.le (Real.sqrt_nonneg U))).2
    rw [mul_pow, Real.sq_sqrt hU.le]
    have h := mul_le_mul_of_nonneg_right hCr2 hU.le
    linarith [hr.2]

/-- Graph nodes BD-NPHI and BD-AT0, S2-C0 section 2.1(iv):
incoming null-scalar data propagate with a constant independent of the
initial cone and strip endpoint. The n-th width power is retained. -/
theorem scalar_transport_bound {n : ℕ} (hn : 1 ≤ n)
    {D : Set (ℝ × ℝ)} {Omega2 r phi : ℝ × ℝ → ℝ}
    {Lambda u a b c Cr A Cp C1 CW : ℝ}
    (hsol : IsDoubleNullSolution 2 Lambda D Omega2 r phi)
    (hab : a ≤ b) (hb : b ≤ 0)
    (hDomain : ∀ x ∈ Icc a b, (u, x) ∈ D ∧ (u, x) ∈ closure (interior D))
    (hU : 0 < |u|) (hU1 : |u| ≤ 1) (hc : 0 ≤ c + 1)
    (hCr : 1 ≤ Cr) (hA : 0 ≤ A) (hCp : 0 ≤ Cp) (hC1 : 0 ≤ C1)
    (hwidth : |a| ≤ 1) (hwidthN : |a| ^ n ≤ CW * |u| ^ (1 / 2 : ℝ))
    (hR : ∀ x ∈ Icc a b, |u| / Cr ≤ r (u, x) ∧ r (u, x) ≤ Cr * |u|)
    (hru : ∀ x ∈ Icc a b, |partialU D r (u, x)| ≤ A)
    (hphiV : ∀ x ∈ Icc a b, |partialV D phi (u, x)| ≤ Cp *
      (|u| ^ (c + 1) + |x| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ)))
    (hIncoming : |partialU D phi (u, a)| ≤ C1 * |u| ^ (-1 : ℝ)) :
    |partialU D phi (u, b)| ≤
      (Cr ^ 2 * (C1 + A * Cp / 2 * (1 + CW))) * |u| ^ (-1 : ℝ) := by
  have hCr0 : 0 < Cr := by linarith
  have hR0 : ∀ x ∈ Icc a b, 0 < r (u, x) :=
    fun x hx => (div_pos hU hCr0).trans_le (hR x hx).1
  have hREG := scalar_integrating_factor_REG hsol hab hDomain hR0
  let s := Real.sqrt |u|
  have hs : 0 < s := Real.sqrt_pos.mpr hU
  have hs2 : s ^ 2 = |u| := Real.sq_sqrt hU.le
  let M := A * Cp * Cr / (2 * s)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hforce : ∀ x ∈ Icc a b,
      |-(partialU D r (u, x) * partialV D phi (u, x)) /
          (2 * Real.sqrt (r (u, x)))| ≤ M *
        (|u| ^ (c + 1) + |x| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ)) := by
    intro x hx
    have hsq := (scalar_sqrt_comparison hU hCr (hR x hx)).1
    change s / Cr ≤ Real.sqrt (r (u, x)) at hsq
    rw [abs_div, abs_neg, abs_mul,
      abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hR0 x hx)))]
    calc
      _ ≤ (A * (Cp * (|u| ^ (c + 1) + |x| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ)))) /
          (2 * (s / Cr)) := by gcongr; exact hru x hx; exact hphiV x hx
      _ = _ := by dsimp [M]; field_simp
  have hsup : ∀ x ∈ Icc a b,
      |-(partialU D r (u, x) * partialV D phi (u, x)) /
          (2 * Real.sqrt (r (u, x)))| ≤ M *
        (|u| ^ (c + 1) + |a| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ)) := by
    intro x hx
    have hxa : |x| ≤ |a| := by
      rw [abs_of_nonpos (hx.2.trans hb), abs_of_nonpos (hab.trans hb)]
      linarith [hx.1]
    apply (hforce x hx).trans
    gcongr
  have hInt := BdFam.integral_abs_le_length hab hREG.2.2 hsup
  have hlen : b - a ≤ |a| := by rw [abs_of_nonpos (hab.trans hb)]; linarith
  have hInt' := hInt.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  have hpow : |a| * |a| ^ (n - 1) = |a| ^ n := by
    rw [← pow_succ']; congr 1; omega
  have hWidthProduct : |a| ^ n * |u| ^ (-1 / 2 : ℝ) ≤ CW := by
    calc
      _ ≤ (CW * |u| ^ (1 / 2 : ℝ)) * |u| ^ (-1 / 2 : ℝ) := by gcongr
      _ = CW := by rw [mul_assoc, ← Real.rpow_add hU]; norm_num
  have hFirst : |a| * |u| ^ (c + 1) ≤ 1 :=
    (mul_le_mul hwidth (Real.rpow_le_one hU.le hU1 hc) (by positivity) (by norm_num)).trans_eq (by ring)
  have hIntBound : (∫ x in a..b,
      |-(partialU D r (u, x) * partialV D phi (u, x)) /
        (2 * Real.sqrt (r (u, x)))|) ≤ M * (1 + CW) := by
    calc
      _ ≤ |a| * (M * (|u| ^ (c + 1) + |a| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ))) := hInt'
      _ = M * (|a| * |u| ^ (c + 1) + (|a| * |a| ^ (n - 1)) * |u| ^ (-1 / 2 : ℝ)) := by ring
      _ = M * (|a| * |u| ^ (c + 1) + |a| ^ n * |u| ^ (-1 / 2 : ℝ)) := by rw [hpow]
      _ ≤ _ := by gcongr
  have hvar := (BdFam.variation_le_integral hab hREG.1 hREG.2.1 hREG.2.2).trans hIntBound
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hstart : |Real.sqrt (r (u, a)) * partialU D phi (u, a)| ≤
      Cr * s * (C1 / |u|) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul ((scalar_sqrt_comparison hU hCr (hR a haI)).2)
    · simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hIncoming
    · exact abs_nonneg _
    · positivity
  have hY : s / Cr * |partialU D phi (u, b)| ≤
      Cr * s * (C1 / |u|) + M * (1 + CW) := by
    calc
      _ ≤ Real.sqrt (r (u, b)) * |partialU D phi (u, b)| := by
        gcongr; exact (scalar_sqrt_comparison hU hCr (hR b hbI)).1
      _ = |Real.sqrt (r (u, b)) * partialU D phi (u, b)| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ |Real.sqrt (r (u, a)) * partialU D phi (u, a)| + M * (1 + CW) := by
        have h := abs_add_le
          (Real.sqrt (r (u, a)) * partialU D phi (u, a))
          (Real.sqrt (r (u, b)) * partialU D phi (u, b) -
            Real.sqrt (r (u, a)) * partialU D phi (u, a))
        simp only [add_sub_cancel] at h
        linarith
      _ ≤ _ := add_le_add hstart le_rfl
  have hmul := mul_le_mul_of_nonneg_left hY (mul_nonneg hCr0.le hs.le)
  have hleft : Cr * s * (s / Cr * |partialU D phi (u, b)|) =
      |u| * |partialU D phi (u, b)| := by
    calc
      _ = s ^ 2 * |partialU D phi (u, b)| := by field_simp
      _ = _ := by rw [hs2]
  have hright : Cr * s * (Cr * s * (C1 / |u|) + M * (1 + CW)) =
      Cr ^ 2 * (C1 + A * Cp / 2 * (1 + CW)) := by
    dsimp [M]
    field_simp
    nlinarith [hs2]
  rw [hleft, hright] at hmul
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  exact (le_div_iff₀ hU).2 (by simpa only [mul_comm] using hmul)


/-- Graph node BD-NPHI (P65-BONDI-DIFFS section 2.6): the whole-strip
null scalar difference, including its C0-minus endpoint. The two outgoing
coordinates label the same physical point for the P_5 application. The
proof retains the n-th and 2n-th powers of the strip width. -/
theorem bdNphi_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {D De : Set (ℝ × ℝ)} {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda u V Ve v w KV kappa A Cr C4 eps eta : ℝ}
    (hu : u < 0) (hu1 : |u| ≤ 1) (hTU : |Elem.uEps eps| ≤ |u|)
    (hv : v ∈ Icc V 0) (hw : w ∈ Icc Ve 0)
    (heps : 0 < eps) (heps1 : eps ≤ 1) (heta : 0 ≤ eta)
    (hKV : 1 ≤ KV) (hkappa : 0 ≤ kappa) (hA : 1 ≤ A) (hCr : 1 ≤ Cr)
    (hsole : IsDoubleNullSolution 2 Lambda De Omega2e re phie)
    (hDomaine : ∀ x ∈ Icc Ve w, (u, x) ∈ De ∧ (u, x) ∈ closure (interior De))
    (hRadiusBounds : ∀ x ∈ Icc Ve w, |u| / Cr ≤ re (u, x))
    (hTransportBounds : ∀ x ∈ Icc Ve w, |partialU De re (u, x)| ≤ A ∧
      |partialU De phie (u, x)| ≤ A * |u| ^ (-1 : ℝ))
    (hOutgoingRadius : ∀ x ∈ Icc Ve w,
      |partialV De re (u, x)| ≤ A *
        (|u| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |x| ^ (2 * n - 1)))
    (hOutgoingScalar : ∀ x ∈ Icc Ve w,
      |partialV De phie (u, x)| ≤ A *
        (|u| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |x| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ)))
    (hBackgroundScalarBounds : ∀ x ∈ Icc V v,
      |partialV D (partialU D phi) (u, x)| ≤ A *
        (|u| ^ (1 - 1 / (2 * (n : ℝ))) + |x| ^ (n - 1) * |u| ^ (-3 / 2 : ℝ)))
    (hEpsilonSlice : ContinuousOn (fun x => partialU De phie (u, x)) (Icc Ve w) ∧
      (∀ x ∈ Ioo Ve w, HasDerivWithinAt (fun y => partialU De phie (u, y))
        (partialV De (partialU De phie) (u, x)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialV De (partialU De phie) (u, x)) volume Ve w)
    (hBackgroundSlice : ContinuousOn (fun x => partialU D phi (u, x)) (Icc V v) ∧
      (∀ x ∈ Ioo V v, HasDerivWithinAt (fun y => partialU D phi (u, y))
        (partialV D (partialU D phi) (u, x)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialV D (partialU D phi) (u, x)) volume V v)
    (hPairedDifferences : |partialU De phie (u, Ve) - (1 - eps) * partialU D phi (u, V)| ≤
      C4 * eps * |u| ^ (1 - (1 - 1 / (2 * (n : ℝ))) * ((1 - 1 / (2 * (n : ℝ))) + 1) - eta))
    (hWidth1 : |V| ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)))
    (hWidth2 : |V| ^ n ≤ 2 * KV ^ n * |Elem.uEps eps| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2))
    (hWidth3 : |V| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps eps| ^ ((1 - 1 / (2 * (n : ℝ))) + 2))
    (hWidth4 : |Ve| ≤ kappa * |V|)
    (hcut : eps ≤ BdSmall2.epsBarSup (1 / (n : ℝ))
      ((2 * (A ^ 2 * Cr) * (1 + kappa) ^ (2 * n)) *
        (KV + 2 * KV ^ n + 4 * KV ^ (2 * n)))) :
    |partialU De phie (u, w) - (1 - eps) * partialU D phi (u, v)| ≤
      (C4 + 1) * eps * |u| ^
        (1 - (1 - 1 / (2 * (n : ℝ))) * ((1 - 1 / (2 * (n : ℝ))) + 1) - eta) := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hCr0 : 0 < Cr := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hn1 : 1 ≤ n := by omega
  let a : ℝ := 1 - 1 / (2 * (n : ℝ))
  let C10 := A ^ 2 * Cr
  let C11 := 2 * C10 * (1 + kappa) ^ (2 * n)
  have hC10 : 1 ≤ C10 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hCr
  have hC10A : A ≤ C10 := by
    calc
      A ≤ A ^ 2 := by nlinarith
      _ ≤ A ^ 2 * Cr := le_mul_of_one_le_right (sq_nonneg A) hCr
  have hC11 : 1 ≤ C11 :=
    one_le_mul_of_one_le_of_one_le (by nlinarith : 1 ≤ 2 * C10)
      (one_le_pow₀ (by linarith : 1 ≤ 1 + kappa))
  have heSlope : ∀ x ∈ Icc Ve w, |partialV De (partialU De phie) (u, x)| ≤
      C10 * (|u| ^ a + |x| ^ (n - 1) * |u| ^ (-3 / 2 : ℝ) +
        |x| ^ (2 * n - 1) * |u| ^ (-2 : ℝ)) := by
    intro x hx
    have hr0 : 0 < re (u, x) := (div_pos hU hCr0).trans_le (hRadiusBounds x hx)
    exact nphi_wave_bound hU (abs_nonneg x) hA0 hCr0 (hRadiusBounds x hx)
      (hTransportBounds x hx).1 (hOutgoingRadius x hx) (hTransportBounds x hx).2 (hOutgoingScalar x hx)
      (BdBondi.bdBondi_nullPhi_w hsole (hDomaine x hx).1 (hDomaine x hx).2 hr0.ne')
  have hbSlope : ∀ x ∈ Icc V v, |partialV D (partialU D phi) (u, x)| ≤
      C10 * (|u| ^ a + |x| ^ (n - 1) * |u| ^ (-3 / 2 : ℝ) +
        |x| ^ (2 * n - 1) * |u| ^ (-2 : ℝ)) := by
    intro x hx
    apply (hBackgroundScalarBounds x hx).trans
    apply mul_le_mul hC10A _ (by positivity) (by linarith)
    have : 0 ≤ |x| ^ (2 * n - 1) * |u| ^ (-2 : ℝ) := by positivity
    linarith
  have heInt := weighted_slope_integral hn1 hw.1 hw.2 hU (by linarith : 0 ≤ C10) heSlope
  have hbInt := weighted_slope_integral hn1 hv.1 hv.2 hU (by linarith : 0 ≤ C10) hbSlope
  have hsum := weighted_variations_combine hn1 (abs_nonneg V) (abs_nonneg Ve)
    hkappa hU (by linarith : 0 ≤ C10) hWidth4 heInt hbInt
  have habsorb := nphi_variation_absorb hn hU hu1 hTU hKV hC11 heps heta
    hWidth1 hWidth2 hWidth3 hcut
  have hvariations := hsum.trans habsorb
  have hl : |1 - eps| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd := bdDec_of_inputs hw.1 hv.1 hl hEpsilonSlice hBackgroundSlice
  change |partialU De phie (u, w) - (1 - eps) * partialU D phi (u, v)| ≤ _ at hd
  change (∫ x in Ve..w, |partialV De (partialU De phie) (u, x)|) +
    (∫ x in V..v, |partialV D (partialU D phi) (u, x)|) ≤
    eps * |u| ^ (1 - a * (a + 1) - eta) at hvariations
  change |partialU De phie (u, w) - (1 - eps) * partialU D phi (u, v)| ≤
    (C4 + 1) * eps * |u| ^ (1 - a * (a + 1) - eta)
  change |partialU De phie (u, Ve) - (1 - eps) * partialU D phi (u, V)| ≤
    C4 * eps * |u| ^ (1 - a * (a + 1) - eta) at hPairedDifferences
  nlinarith


/-- Graph node BD-NPHI, source connection step (BDFAM-CLOSE sections
2.1(iv) and 2.6): the missing scalar strip bound is proved from incoming
scalar data and the wave equation. The S2-C0 premise contains no scalar-u
row. Full RR-65-4, BD-R, BD-V, and RIIE1-BD rows are retained. The two
cutoffs depend only on the displayed source constants. -/
theorem bdNphi_from_incoming_scalar {n : ℕ} (hn : 4 ≤ n)
    {D De : Set (ℝ × ℝ)} {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda u V Ve v w KV kappa A Cr C4 C1 eps eta : ℝ}
    {S1 : Set (ℝ × ℝ)} {chart inverseChart : ℝ → ℝ}
    (hPair : (u, V) ∈ S1) (hChart : chart V = Ve)
    (hu : u < 0) (hu1 : |u| ≤ 1) (hTU : |Elem.uEps eps| ≤ |u|)
    (hv : v ∈ Icc V 0) (hw : w ∈ Icc Ve 0)
    (heps : 0 < eps) (heps1 : eps ≤ 1) (heta : 0 ≤ eta)
    (hKV : 1 ≤ KV) (hkappa : 0 ≤ kappa) (hA : 1 ≤ A) (hCr : 1 ≤ Cr) (hC1 : 0 ≤ C1)
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hDomain : ∀ x ∈ Icc V v, (u, x) ∈ D)
    (hsole : IsDoubleNullSolution 2 Lambda De Omega2e re phie)
    (hDomaine : ∀ x ∈ Icc Ve w, (u, x) ∈ De ∧ (u, x) ∈ closure (interior De))
    (hRadiusBounds : ∀ p ∈ De, Cr⁻¹ * |p.1| ≤ re p ∧ re p ≤ Cr * |p.1|)
    (hTransportBounds : ∀ p ∈ De,
      Cr⁻¹ * |p.1| ≤ re p ∧ re p ≤ Cr * |p.1| ∧
      |partialU De re p| ≤ A ∧ |bondiGammabar De re p| ≤ 2 * A ∧
      |partialV De phie p| ≤ A *
        (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)))
    (hRR654 : ContDiffOn ℝ 3 phie De ∧
      ContDiffOn ℝ 2 (fun q => Real.log (Omega2e q)) De ∧
      ContDiffOn ℝ 3 re De ∧ ∀ p ∈ De,
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV De re p ∧
      partialV De re p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      A⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma De Omega2e re p ∧
      bondiGamma De Omega2e re p ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      A⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ Omega2e p ∧
      Omega2e p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV De phie p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV De (fun q => Real.log (Omega2e q)) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV De (partialV De re) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV De (partialV De phie) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |inverseChart p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV De (partialV De (fun q => Real.log (Omega2e q))) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV De (partialV De (partialV De re)) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |inverseChart p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV De (partialV De (partialV De phie)) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |inverseChart p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1)))
    (hBackgroundScalarBounds : ∀ p ∈ D,
      |partialV D phi p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV D (partialU D phi) p| ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) + |p.2| ^ (n - 1) * |p.1| ^ (-3 / 2 : ℝ)))
    (hPairedDifferences : ∀ u z, (u, z) ∈ S1 →
      (∀ q : KFamily,
        |q.value De Omega2e re phie (u, chart z) - q.scale eps * q.value D Omega2 r phi (u, z)| ≤
        C4 * eps * |u| ^ (-q.weight - eta) + C4 * eps * |z| * |u| ^ (-10 : ℝ)) ∧
      |bondiGammabar De re (u, chart z) - bondiGammabar D r (u, z)| ≤
        C4 * eps * |u| ^ (2 - eta) ∧
      |partialU De phie (u, chart z) - (1 - eps) * partialU D phi (u, z)| ≤
        C4 * eps * |u| ^ (1 - (1 - 1 / (2 * (n : ℝ))) * ((1 - 1 / (2 * (n : ℝ))) + 1) - eta))
    (hBDV :
      |V| ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)) ∧
      |V| ^ n ≤ 2 * KV ^ n * |Elem.uEps eps| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2) ∧
      |V| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps eps| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) ∧
      |Ve| ≤ kappa * |V|)
    (hIncomingScalar : |partialU De phie (u, Ve)| ≤ C1 * |u| ^ (-1 : ℝ))
    (hWidthCut : eps ≤ BdSmall2.epsBarSup (1 / (n : ℝ)) (max 1 (kappa * KV)))
    (hcut : let B := max A (Cr ^ 2 * (C1 + A ^ 2 / 2 * (1 + 2 * kappa ^ n * KV ^ n)));
      eps ≤ BdSmall2.epsBarSup (1 / (n : ℝ))
      ((2 * (B ^ 2 * Cr) * (1 + kappa) ^ (2 * n)) *
        (KV + 2 * KV ^ n + 4 * KV ^ (2 * n)))) :
    |partialU De phie (u, w) - (1 - eps) * partialU D phi (u, v)| ≤
      (C4 + 1) * eps * |u| ^
        (1 - (1 - 1 / (2 * (n : ℝ))) * ((1 - 1 / (2 * (n : ℝ))) + 1) - eta) := by
  let B := max A (Cr ^ 2 * (C1 + A ^ 2 / 2 * (1 + 2 * kappa ^ n * KV ^ n)))
  have hAB : A ≤ B := le_max_left _ _
  have hB : 1 ≤ B := hA.trans hAB
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hA0 : 0 ≤ A := by linarith
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hfrac : 1 / (2 * (n : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  have hsmall := (BdSmall2.bdSmall_supremum
    (by positivity : 0 < 1 / (n : ℝ)) (le_max_left 1 (kappa * KV))).2.2 eps heps hWidthCut
  have hwidth : |Ve| ≤ 1 := by
    calc
      _ ≤ kappa * |V| := hBDV.2.2.2
      _ ≤ kappa * (KV * |Elem.uEps eps| ^ (1 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hBDV.1 hkappa
      _ = (kappa * KV) * |Elem.uEps eps| ^ (1 / (n : ℝ)) := by ring
      _ ≤ (max 1 (kappa * KV)) * |Elem.uEps eps| ^ (1 / (n : ℝ)) := by
        gcongr; exact le_max_right _ _
      _ ≤ eps := hsmall
      _ ≤ 1 := heps1
  have hscalar : ∀ x ∈ Icc Ve w, |partialU De phie (u, x)| ≤ B * |u| ^ (-1 : ℝ) := by
    intro x hx
    have hresult := scalar_transport_bound (by omega : 1 ≤ n) hsole hx.1
      (hx.2.trans hw.2)
      (fun y hy => hDomaine y ⟨hy.1, hy.2.trans hx.2⟩)
      hU hu1 (by linarith : 0 ≤ (1 - 1 / (2 * (n : ℝ))) + 1)
      hCr hA0 hA0 hC1 hwidth
      (scalar_width_power hn heps hTU (by linarith : 0 ≤ KV) hkappa hBDV)
      (fun y hy => by
        have hr := hRadiusBounds (u, y) (hDomaine y ⟨hy.1, hy.2.trans hx.2⟩).1
        exact ⟨by simpa only [div_eq_mul_inv, mul_comm] using hr.1, hr.2⟩)
      (fun y hy => (hTransportBounds (u, y) (hDomaine y ⟨hy.1, hy.2.trans hx.2⟩).1).2.2.1)
      (fun y hy => (hRR654.2.2.2 (u, y) (hDomaine y ⟨hy.1, hy.2.trans hx.2⟩).1).2.2.2.2.2.2.1)
      hIncomingScalar
    have hCB : Cr ^ 2 * (C1 + A * A / 2 * (1 + 2 * kappa ^ n * KV ^ n)) ≤ B := by
      dsimp [B]
      apply le_trans (le_of_eq ?_) (le_max_right _ _)
      ring
    exact hresult.trans (mul_le_mul_of_nonneg_right hCB (by positivity))
  have hData := (hPairedDifferences u V hPair).2.2
  rw [hChart] at hData
  have hREG := chart_slice_REG hw.1 hsole.2.1 (fun x hx => (hDomaine x hx).1)
    (show ContDiffOn ℝ 1 (partialU De phie) De from
      (Calc.contDiffOn_partialU hsole.2.1 hsole.2.2.2.2.1).of_le (by norm_num))
  have hBG := chart_slice_REG hv.1 hsol.2.1 hDomain
    (show ContDiffOn ℝ 1 (partialU D phi) D from
      (Calc.contDiffOn_partialU hsol.2.1 hsol.2.2.2.2.1).of_le (by norm_num))
  apply bdNphi_of_inputs (Omega2 := Omega2) (r := r) hn hu hu1 hTU hv hw heps heps1 heta hKV hkappa hB hCr
    hsole hDomaine
  · intro x hx
    simpa only [div_eq_mul_inv, mul_comm] using (hRadiusBounds (u, x) (hDomaine x hx).1).1
  · intro x hx
    have h := hTransportBounds (u, x) (hDomaine x hx).1
    exact ⟨h.2.2.1.trans hAB, hscalar x hx⟩
  · intro x hx
    have h := hRR654.2.2.2 (u, x) (hDomaine x hx).1
    have hnon : 0 ≤ partialV De re (u, x) :=
      (by positivity : 0 ≤ A⁻¹ * (|u| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) +
        |x| ^ (2 * (n : ℝ) - 1))).trans h.1
    rw [abs_of_nonneg hnon]
    have hexp : 2 * (n : ℝ) - 1 = ((2 * n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      push_cast
      rfl
    have hrv := h.2.1
    rw [hexp, Real.rpow_natCast] at hrv
    exact hrv.trans (mul_le_mul_of_nonneg_right hAB (by positivity))
  · intro x hx
    exact ((hRR654.2.2.2 (u, x) (hDomaine x hx).1).2.2.2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_right hAB (by positivity))
  · intro x hx
    exact ((hBackgroundScalarBounds (u, x) (hDomain x hx)).2).trans
      (mul_le_mul_of_nonneg_right hAB (by positivity))
  · exact hREG
  · exact hBG
  · exact hData
  · exact hBDV.1
  · exact hBDV.2.1
  · exact hBDV.2.2.1
  · exact hBDV.2.2.2
  · exact hcut



/-- Graph node BD-GBAR, slope step (P65-BONDI-DIFFS L.158–160): the
landed Bondi identity, lapse bound and radius bound give the weighted
gammabar slope. All derivatives are the frozen within-domain derivatives. -/
theorem gbar_slope_bound {k : ℕ} {D : Set (ℝ × ℝ)} {Omega2 r phi : ℝ × ℝ → ℝ}
    {Lambda U a CO Cr : ℝ} {p : ℝ × ℝ}
    (hsol : IsDoubleNullSolution k Lambda D Omega2 r phi)
    (hp : p ∈ D) (hi : p ∈ closure (interior D))
    (hU : 0 < U) (hCO : 0 ≤ CO) (hCr : 0 ≤ Cr)
    (hOmega : |Omega2 p| ≤ CO * U ^ a)
    (hr : 0 ≤ r p ∧ r p ≤ Cr * U) :
    |partialV D (bondiGammabar D r) p| ≤ |Lambda| * CO * Cr * U ^ (a + 1) := by
  rw [BdBondi.bdBondi_gammabar_w hsol hp hi, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg hr.1]
  calc
    _ ≤ |Lambda| * (CO * U ^ a) * (Cr * U) := by gcongr <;> linarith [hr.1, hr.2]
    _ = |Lambda| * CO * Cr * (U ^ a * U ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hU]

/-- Graph node BD-GBAR (P65-BONDI-DIFFS section 2.5): the endpoint and
whole-strip gammabar difference estimate. `v` and `w` are the coordinates
of the same physical outgoing point in the two charts. The estimate in
fact holds for any points in their respective strip intervals. The REG
and background-extension hypotheses are the consumed slice clauses. -/
theorem bdGbar_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {D De : Set (ℝ × ℝ)} {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda u V Ve v w KV kappa CO Cr C4 eps eta : ℝ}
    (hu : u < 0) (hu1 : |u| ≤ 1) (hTU : |Elem.uEps eps| ≤ |u|)
    (hv : v ∈ Icc V 0) (hw : w ∈ Icc Ve 0)
    (heps : 0 < eps) (heta : 0 ≤ eta) (hKV : 1 ≤ KV) (hkappa : 0 ≤ kappa)
    (hCO : 0 ≤ CO) (hCr : 0 ≤ Cr)
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hsole : IsDoubleNullSolution 2 Lambda De Omega2e re phie)
    (hDomain : ∀ x ∈ Icc V v, (u, x) ∈ D ∧ (u, x) ∈ closure (interior D))
    (hDomaine : ∀ x ∈ Icc Ve w, (u, x) ∈ De ∧ (u, x) ∈ closure (interior De))
    (hOutgoingRadius : ∀ x ∈ Icc Ve w, |Omega2e (u, x)| ≤ CO * |u| ^ (1 - 1 / (2 * (n : ℝ))))
    (hRadiusBounds : ∀ x ∈ Icc Ve w, 0 ≤ re (u, x) ∧ re (u, x) ≤ Cr * |u|)
    (hBackgroundRows : ∀ x ∈ Icc V v,
      |Omega2 (u, x)| ≤ CO * |u| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      0 ≤ r (u, x) ∧ r (u, x) ≤ Cr * |u|)
    (hEpsilonSlice : ContinuousOn (fun x => bondiGammabar De re (u, x)) (Icc Ve w) ∧
      (∀ x ∈ Ioo Ve w, HasDerivWithinAt (fun y => bondiGammabar De re (u, y))
        (partialV De (bondiGammabar De re) (u, x)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialV De (bondiGammabar De re) (u, x)) volume Ve w)
    (hBackgroundSlice : ContinuousOn (fun x => bondiGammabar D r (u, x)) (Icc V v) ∧
      (∀ x ∈ Ioo V v, HasDerivWithinAt (fun y => bondiGammabar D r (u, y))
        (partialV D (bondiGammabar D r) (u, x)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialV D (bondiGammabar D r) (u, x)) volume V v)
    (hPairedDifferences : |bondiGammabar De re (u, Ve) - bondiGammabar D r (u, V)| ≤
      C4 * eps * |u| ^ (2 - eta))
    (hWidth1 : |V| ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)))
    (hWidth4 : |Ve| ≤ kappa * |V|)
    (hcut : eps ≤ BdSmall2.epsBarSup (1 / (2 * (n : ℝ)))
      (((1 + |Lambda| * CO * Cr) * (kappa + 1)) * KV)) :
    |bondiGammabar De re (u, w) - bondiGammabar D r (u, v)| ≤
      (C4 + 1) * eps * |u| ^ (2 - eta) := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  let C9 := 1 + |Lambda| * CO * Cr
  have hC9 : 1 ≤ C9 := by
    dsimp [C9]
    have : 0 ≤ |Lambda| * CO * Cr := by positivity
    linarith
  have heSlope : ∀ x ∈ Icc Ve w, |partialV De (bondiGammabar De re) (u, x)| ≤
      C9 * |u| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) := by
    intro x hx
    exact (gbar_slope_bound hsole (hDomaine x hx).1 (hDomaine x hx).2 hU hCO hCr
      (hOutgoingRadius x hx) (hRadiusBounds x hx)).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C9]; linarith) (by positivity))
  have hbSlope : ∀ x ∈ Icc V v, |partialV D (bondiGammabar D r) (u, x)| ≤
      C9 * |u| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) := by
    intro x hx
    exact (gbar_slope_bound hsol (hDomain x hx).1 (hDomain x hx).2 hU hCO hCr
      (hBackgroundRows x hx).1 (hBackgroundRows x hx).2).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C9]; linarith) (by positivity))
  have hd := bdDec_of_inputs hw.1 hv.1 (by norm_num : |(1 : ℝ)| ≤ 1)
    hEpsilonSlice hBackgroundSlice
  simp only [one_mul] at hd
  have he := integral_abs_le_length_of_bound hw.1 heSlope
  have hb := integral_abs_le_length_of_bound hv.1 hbSlope
  have hVe0 : Ve ≤ 0 := hw.1.trans hw.2
  have hV0 : V ≤ 0 := hv.1.trans hv.2
  have heLen : w - Ve ≤ kappa * |V| := by
    have h : w - Ve ≤ |Ve| := by rw [abs_of_nonpos hVe0]; linarith [hw.2]
    exact h.trans hWidth4
  have hbLen : v - V ≤ |V| := by rw [abs_of_nonpos hV0]; linarith [hv.2]
  have he' := he.trans (mul_le_mul_of_nonneg_right heLen (by positivity))
  have hb' := hb.trans (mul_le_mul_of_nonneg_right hbLen (by positivity))
  have hC : 1 ≤ C9 * (kappa + 1) := one_le_mul_of_one_le_of_one_le hC9 (by linarith)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ha := gbar_variation_absorb hnR hU hu1 hTU hKV hC heps heta hWidth1 hcut
  change C9 * (kappa + 1) * |V| * |u| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) ≤
    eps * |u| ^ (2 - eta) at ha
  have h := hd.trans (add_le_add (add_le_add hPairedDifferences he') hb')
  nlinarith


/-- Graph node BD-GBAR (P65-BONDI-DIFFS section 2.5),
with complete RR-65-4 G0–G4/REG and both lapse rows, all four BD-V
clauses, the two-sided radius comparison and all six RIIE1-BD families.
Closed-chart solution regularity proves both FTC slice premises. -/
theorem bdGbar_source_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {D De : Set (ℝ × ℝ)} {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda u V Ve v w KV kappa A Cr C4 eps eta : ℝ}
    {S1 : Set (ℝ × ℝ)} {chart inverseChart : ℝ → ℝ}
    (hPair : (u, V) ∈ S1) (hChart : chart V = Ve)
    (hu : u < 0) (hu1 : |u| ≤ 1) (hTU : |Elem.uEps eps| ≤ |u|)
    (hv : v ∈ Icc V 0) (hw : w ∈ Icc Ve 0)
    (heps : 0 < eps) (heta : 0 ≤ eta) (hKV : 1 ≤ KV) (hkappa : 0 ≤ kappa)
    (hA : 1 ≤ A) (hCr : 0 < Cr)
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hsole : IsDoubleNullSolution 2 Lambda De Omega2e re phie)
    (hDomain : ∀ x ∈ Icc V v, (u, x) ∈ D ∧ (u, x) ∈ closure (interior D))
    (hDomaine : ∀ x ∈ Icc Ve w, (u, x) ∈ De ∧ (u, x) ∈ closure (interior De))
    (hRR654 : ContDiffOn ℝ 3 phie De ∧
      ContDiffOn ℝ 2 (fun q => Real.log (Omega2e q)) De ∧
      ContDiffOn ℝ 3 re De ∧ ∀ p ∈ De,
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV De re p ∧
      partialV De re p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      A⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma De Omega2e re p ∧
      bondiGamma De Omega2e re p ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      A⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ Omega2e p ∧
      Omega2e p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV De phie p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV De (fun q => Real.log (Omega2e q)) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV De (partialV De re) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV De (partialV De phie) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |inverseChart p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV De (partialV De (fun q => Real.log (Omega2e q))) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV De (partialV De (partialV De re)) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |inverseChart p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV De (partialV De (partialV De phie)) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |inverseChart p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1)))
    (hRadiusBounds : ∀ p ∈ De, Cr⁻¹ * |p.1| ≤ re p ∧ re p ≤ Cr * |p.1|)
    (hBackgroundRows : ∀ p ∈ D, Cr⁻¹ * |p.1| ≤ r p ∧
      r p ≤ Cr * |p.1| ∧
      A⁻¹ * (|p.1| ^ (2 : ℝ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(1 - 1 / (2 * (n : ℝ)))))⁻¹ ≤ bondiGamma D Omega2 r p ∧
      bondiGamma D Omega2 r p ≤ A * (|p.1| ^ (2 : ℝ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(1 - 1 / (2 * (n : ℝ)))))⁻¹ ∧
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV D r p ∧
      partialV D r p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      A⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ Omega2 p ∧
      Omega2 p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))))
    (hPairedDifferences : ∀ u z, (u, z) ∈ S1 →
      (∀ q : KFamily,
        |q.value De Omega2e re phie (u, chart z) - q.scale eps * q.value D Omega2 r phi (u, z)| ≤
        C4 * eps * |u| ^ (-q.weight - eta) + C4 * eps * |z| * |u| ^ (-10 : ℝ)) ∧
      |bondiGammabar De re (u, chart z) - bondiGammabar D r (u, z)| ≤
        C4 * eps * |u| ^ (2 - eta) ∧
      |partialU De phie (u, chart z) - (1 - eps) * partialU D phi (u, z)| ≤
        C4 * eps * |u| ^ (1 - (1 - 1 / (2 * (n : ℝ))) * ((1 - 1 / (2 * (n : ℝ))) + 1) - eta))
    (hBDV :
      |V| ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)) ∧
      |V| ^ n ≤ 2 * KV ^ n * |Elem.uEps eps| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2) ∧
      |V| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps eps| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) ∧
      |Ve| ≤ kappa * |V|)
    (hcut : eps ≤ BdSmall2.epsBarSup (1 / (2 * (n : ℝ)))
      (((1 + |Lambda| * A * Cr) * (kappa + 1)) * KV)) :
    |bondiGammabar De re (u, w) - bondiGammabar D r (u, v)| ≤
      (C4 + 1) * eps * |u| ^ (2 - eta) := by
  have hAe : 0 ≤ A := by linarith
  have hData := (hPairedDifferences u V hPair).2.1
  rw [hChart] at hData
  have hREG := chart_slice_REG hw.1 hsole.2.1 (fun x hx => (hDomaine x hx).1)
    (show ContDiffOn ℝ 1 (bondiGammabar De re) De from
      contDiffOn_const.mul ((Calc.contDiffOn_partialU hsole.2.1 hsole.2.2.2.1).of_le (by norm_num)))
  have hBG := chart_slice_REG hv.1 hsol.2.1 (fun x hx => (hDomain x hx).1)
    (show ContDiffOn ℝ 1 (bondiGammabar D r) D from
      contDiffOn_const.mul ((Calc.contDiffOn_partialU hsol.2.1 hsol.2.2.2.1).of_le (by norm_num)))
  apply bdGbar_of_inputs hn hu hu1 hTU hv hw heps heta hKV hkappa hAe hCr.le
    hsol hsole hDomain hDomaine
  · intro x hx
    rw [abs_of_pos (hsole.2.2.2.2.2.1 _ (hDomaine x hx).1)]
    exact (hRR654.2.2.2 (u, x) (hDomaine x hx).1).2.2.2.2.2.1
  · intro x hx
    have h := hRadiusBounds (u, x) (hDomaine x hx).1
    exact ⟨(by positivity : 0 ≤ Cr⁻¹ * |u|).trans h.1, h.2⟩
  · intro x hx
    have h := hBackgroundRows (u, x) (hDomain x hx).1
    exact ⟨by simpa only [abs_of_pos (hsol.2.2.2.2.2.1 _ (hDomain x hx).1)] using h.2.2.2.2.2.2.2,
      (by positivity : 0 ≤ Cr⁻¹ * |u|).trans h.1, h.2.1⟩
  · exact hREG
  · exact hBG
  · exact hData
  · exact hBDV.1
  · exact hBDV.2.2.2
  · exact hcut


end CriticalCollapse.BdFam.C2
