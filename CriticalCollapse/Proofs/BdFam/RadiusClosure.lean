module

public import CriticalCollapse.Proofs.BdFam.RectangleCalculus
public import CriticalCollapse.Proofs.BdFam.Powers

@[expose] public section

namespace CriticalCollapse.BdFam.Source

open Set Gt36 MeasureTheory intervalIntegral

/-- Graph node BD-R, quantitative step of BDFAM-CLOSE section 2.1(i)–(ii).
The maximum of |r|/|u| is taken only for the fixed closed rectangle and then
absorbed. Its resulting bound depends on the boundary constants alone. -/
theorem radius_uniform_upper {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {Lambda uIn uEnd wEnd a CB G0 CO : ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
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
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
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
    (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (D j) (Omega2 j) (r j) (phi j))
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

end CriticalCollapse.BdFam.Source
