module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.Ident.DuTheta
public import CriticalCollapse.Proofs.XiOde.ApproxXiOde
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.CurveC
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Proofs.Rii283.BootstrapAPI

@[expose] public section

namespace CriticalCollapse.Riixi300

open Set MeasureTheory Filter Topology DoubleNull

/-- The Region II bootstrap domain `ℛ^II_{ũ,ṽ}` (arXiv v1 L.1553–1554, RII-MAIN-GAPS §0 L.19):
`{(u', v') ∈ ℛ^II : ũ ≤ u' ≤ u_𝒞(ṽ), v_𝒞(u') ≤ v' ≤ ṽ}`. -/
noncomputable def regionIIBootXi (c Λ uIn uTilde vTilde : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ regionII c Λ uIn ∧ uTilde ≤ p.1 ∧ p.1 ≤ uCurve c Λ vTilde ∧ p.2 ≤ vTilde}

private lemma dwa_div_prod {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p) (hgp : g p ≠ 0) :
    DifferentiableWithinAt ℝ (fun q => f q / g q) D p := by
  have heq : (fun q => f q / g q) = (fun q => f q * (g q)⁻¹) := by
    funext q; exact div_eq_mul_inv _ _
  rw [heq]
  exact hf.mul (hg.inv hgp)

/-- For `c ≠ 0`, `Λ < 0`, `u < 0`, `v < 0`, we have `v_𝒞(u) ≤ v ↔ u ≤ u_𝒞(v)`. -/
lemma xi_vCurve_le_iff_le_uCurve {c Λ u v : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (hu : u < 0) (hv : v < 0) :
    vCurve c Λ u ≤ v ↔ u ≤ uCurve c Λ v := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  rw [Riid288.vCurve_eq hc0, Riid288.uCurve_eq hc0 hΛ]
  have hpow : 0 < c ^ 2 + 2 := by positivity
  have hpinv : 0 < 1 / (c ^ 2 + 2) := by positivity
  have hprod : (c ^ 2 + 2) * (1 / (c ^ 2 + 2)) = 1 := by field_simp
  have h1 : -(Riid288.curveK c Λ * |u| ^ (c ^ 2 + 2)) ≤ v ↔ |v| ≤ Riid288.curveK c Λ * |u| ^ (c ^ 2 + 2) := by
    rw [abs_of_neg hv]; constructor <;> intro h <;> linarith
  have h2 : u ≤ -((Riid288.curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |v| ^ (1 / (c ^ 2 + 2))) ↔
      (Riid288.curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |v| ^ (1 / (c ^ 2 + 2)) ≤ |u| := by
    rw [abs_of_neg hu]; constructor <;> intro h <;> linarith
  have hmul : (Riid288.curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |v| ^ (1 / (c ^ 2 + 2)) =
      (|v| / Riid288.curveK c Λ) ^ (1 / (c ^ 2 + 2)) := by
    rw [Real.div_rpow (abs_nonneg v) hK.le, div_eq_mul_inv, Real.rpow_neg hK.le, mul_comm, div_eq_mul_inv]
  rw [h1, h2, hmul]
  constructor
  · intro h
    have hr := Real.rpow_le_rpow (by positivity) ((div_le_iff₀' hK).2 h) hpinv.le
    rwa [← Real.rpow_mul (abs_nonneg u), hprod, Real.rpow_one] at hr
  · intro h
    have hr := Real.rpow_le_rpow (by positivity) h hpow.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpow.ne', Real.rpow_one] at hr
    exact (div_le_iff₀' hK).1 hr

/-- Strict version of `xi_vCurve_le_iff_le_uCurve`. -/
lemma xi_vCurve_lt_iff_lt_uCurve {c Λ u v : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (hu : u < 0) (hv : v < 0) :
    vCurve c Λ u < v ↔ u < uCurve c Λ v := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  have hpow : 0 < c ^ 2 + 2 := by positivity
  rw [← not_le, ← not_le]
  refine not_congr ?_
  have huC_neg : uCurve c Λ v < 0 := by
    rw [Riid288.uCurve_eq hc0 hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  constructor
  · intro hvu
    have hvle : vCurve c Λ (uCurve c Λ v) ≤ vCurve c Λ u := by
      rw [Riid288.vCurve_uCurve hc0 hΛ hv]; exact hvu
    rw [Riid288.vCurve_eq hc0, Riid288.vCurve_eq hc0] at hvle
    have hpow_le : |u| ^ (c ^ 2 + 2) ≤ |uCurve c Λ v| ^ (c ^ 2 + 2) := by nlinarith
    have h_abs : |u| ≤ |uCurve c Λ v| := by
      have := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : 0 ≤ 1 / (c ^ 2 + 2))
      rwa [← Real.rpow_mul (abs_nonneg u), ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hpow.ne', Real.rpow_one, Real.rpow_one] at this
    rw [abs_of_neg hu, abs_of_neg huC_neg] at h_abs
    linarith
  · intro huc
    have h_abs : |u| ≤ |uCurve c Λ v| := by
      rw [abs_of_neg hu, abs_of_neg huC_neg]; linarith
    have hpow_le : |u| ^ (c ^ 2 + 2) ≤ |uCurve c Λ v| ^ (c ^ 2 + 2) :=
      Real.rpow_le_rpow (abs_nonneg u) h_abs hpow.le
    have hvle : vCurve c Λ (uCurve c Λ v) ≤ vCurve c Λ u := by
      rw [Riid288.vCurve_eq hc0, Riid288.vCurve_eq hc0]; nlinarith
    rwa [Riid288.vCurve_uCurve hc0 hΛ hv] at hvle

/-- For `c ≠ 0`, `Λ < 0`, `v < 0`, we have `u_𝒞(v) < 0`. -/
lemma xi_uCurve_neg_of_neg {c Λ v : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) (hv : v < 0) :
    uCurve c Λ v < 0 := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  rw [Riid288.uCurve_eq hc0 hΛ]
  exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))

/-- For `c ≠ 0`, `Λ < 0`, `u < 0`, we have `v_𝒞(u) < 0`. -/
lemma xi_vCurve_neg_of_neg {c Λ u : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) (hu : u < 0) :
    vCurve c Λ u < 0 := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  rw [Riid288.vCurve_eq hc0]
  exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))

/-- Derivative of `vCurve c Λ` on `Iio 0`. -/
lemma vCurve_hasDerivAt {c Λ u : ℝ} (hc : c ≠ 0) (hu : u < 0) :
    HasDerivAt (vCurve c Λ) (Riid288.curveK c Λ * (c ^ 2 + 2) * |u| ^ (c ^ 2 + 1)) u := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have he : vCurve c Λ =ᶠ[nhds u] (fun t => -(Riid288.curveK c Λ * (-t) ^ (c ^ 2 + 2))) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Iio hu] with t ht
    rw [Riid288.vCurve_eq hc0, abs_of_neg ht]
  have hd := (((hasDerivAt_id u).neg).rpow_const (p := c ^ 2 + 2)
    (Or.inl (neg_pos.mpr hu).ne')).const_mul (-Riid288.curveK c Λ)
  have hd' : HasDerivAt (fun t => -(Riid288.curveK c Λ * (-t) ^ (c ^ 2 + 2)))
      (Riid288.curveK c Λ * (c ^ 2 + 2) * |u| ^ (c ^ 2 + 1)) u := by
    convert hd using 1
    · funext t; simp only [Pi.neg_apply, id_eq]; ring
    · rw [abs_of_neg hu, show c ^ 2 + 2 - 1 = c ^ 2 + 1 by ring]
      simp only [Pi.neg_apply, id_eq]; ring
  exact hd'.congr_of_eventuallyEq he

/-- `vCurve c Λ` is `C¹` on `Iio 0`. -/
lemma vCurve_contDiffOn {c Λ : ℝ} (hc : c ≠ 0) : ContDiffOn ℝ 1 (vCurve c Λ) (Iio 0) := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have he : EqOn (vCurve c Λ) (fun t => -(Riid288.curveK c Λ * (-t) ^ (c ^ 2 + 2))) (Iio 0) := by
    intro t ht; rw [Riid288.vCurve_eq hc0, abs_of_neg ht]
  have hcd : ContDiffOn ℝ 1 (fun t : ℝ => -(Riid288.curveK c Λ * (-t) ^ (c ^ 2 + 2))) (Iio 0) :=
    (contDiffOn_const.mul ((contDiffOn_id.neg).rpow_const_of_ne
      (fun t ht => (neg_pos.mpr ht).ne'))).neg
  exact hcd.congr he

/-- `v_𝒞'(u) * c² / |v_𝒞(u)| = (c² + α) / |u|` (`(K2)` of RII-MAIN-GAPS §0). -/
lemma vCurve_deriv_mul_csq_div {c Λ u : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) (hu : u < 0) :
    (Riid288.curveK c Λ * (c ^ 2 + 2) * |u| ^ (c ^ 2 + 1)) * (c ^ 2 / |vCurve c Λ u|) =
      (c ^ 2 + alphaC c) / |u| := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  have hu0 : 0 < |u| := abs_pos.mpr hu.ne
  have hv_abs : |vCurve c Λ u| = Riid288.curveK c Λ * |u| ^ (c ^ 2 + 2) := by
    rw [Riid288.vCurve_eq hc0, abs_neg, abs_of_nonneg (by positivity)]
  have hpow : |u| ^ (c ^ 2 + 2) = |u| ^ (c ^ 2 + 1) * |u| := by
    rw [show c ^ 2 + 2 = (c ^ 2 + 1) + 1 by ring, Real.rpow_add hu0, Real.rpow_one]
  rw [hv_abs, hpow]
  have hpow_ne : |u| ^ (c ^ 2 + 1) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
  have hca : c ^ 2 * (c ^ 2 + 2) = c ^ 2 + alphaC c := by unfold alphaC; ring
  field_simp [hK.ne', hpow_ne, hu0.ne']
  exact hca

/-- Every point of `u' ∈ [u, u_𝒞(v)]`, `v' ∈ [v_𝒞(u'), v]` lies in `regionIIBootXi`. -/
lemma mem_regionIIBootXi_of_segment {c Λ uIn uTilde vTilde u v u' v' : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0) (hvT : vTilde < 0)
    (huv : (u, v) ∈ regionIIBootXi c Λ uIn uTilde vTilde)
    (hu' : u' ∈ Icc u (uCurve c Λ v)) (hv' : v' ∈ Icc (vCurve c Λ u') v) :
    (u', v') ∈ regionIIBootXi c Λ uIn uTilde vTilde := by
  have hv_neg : v < 0 := huv.1.2.2.2
  have huC_neg : uCurve c Λ v < 0 := xi_uCurve_neg_of_neg hc hΛ hv_neg
  have hu'_neg : u' < 0 := lt_of_le_of_lt hu'.2 huC_neg
  have hv'_neg : v' < 0 := lt_of_le_of_lt hv'.2 hv_neg
  have huIn' : uIn ≤ u' := le_trans huv.1.1 hu'.1
  have huTilde' : uTilde ≤ u' := le_trans huv.2.1 hu'.1
  have huCv : uCurve c Λ v ≤ uCurve c Λ vTilde := by
    have hmem : vCurve c Λ (uCurve c Λ v) ≤ vTilde := by
      rw [Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ hv_neg]; exact huv.2.2.2
    exact (xi_vCurve_le_iff_le_uCurve hc hΛ huC_neg hvT).1 hmem
  have hv_rII : -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u'| ^ (1 + alphaC c / c ^ 2)) ≤ v' := by
    change vCurve c Λ u' ≤ v'; exact hv'.1
  exact ⟨⟨huIn', hu'_neg, hv_rII, hv'_neg⟩, huTilde', le_trans hu'.2 huCv,
    le_trans hv'.2 huv.2.2.2⟩

/-- When `ũ < u_𝒞(ṽ)`, `regionIIBootXi` has unique within-domain derivatives and every
point lies in the closure of its interior. -/
lemma regionIIBootXi_calculus {c Λ uIn uTilde vTilde : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    (hlt : uTilde < uCurve c Λ vTilde) :
    UniqueDiffOn ℝ (regionIIBootXi c Λ uIn uTilde vTilde) ∧
      regionIIBootXi c Λ uIn uTilde vTilde ⊆
        closure (interior (regionIIBootXi c Λ uIn uTilde vTilde)) := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  have huIn_uT : uIn ≤ uTilde := hTilde.1
  have hvT_neg : vTilde < 0 := hTilde.2.2.2
  have huC_neg : uCurve c Λ vTilde < 0 := xi_uCurve_neg_of_neg hc hΛ hvT_neg
  have hlocal : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      UniqueDiffWithinAt ℝ (regionIIBootXi c Λ uIn uTilde vTilde) p ∧
        p ∈ closure (interior (regionIIBootXi c Λ uIn uTilde vTilde)) := by
    intro p hp
    rcases lt_or_eq_of_le hp.2.2.1 with hlt_p | heq_p
    · let b := (p.1 + uCurve c Λ vTilde) / 2
      have hpb : p.1 < b := by dsimp [b]; linarith
      have hb_lt : b < uCurve c Λ vTilde := by dsimp [b]; linarith
      have hab : uTilde < b := lt_of_le_of_lt hp.2.1 hpb
      have hb_neg : b < 0 := lt_trans hb_lt huC_neg
      have hwidth : ∀ t ∈ Icc uTilde b, vCurve c Λ t < vTilde := by
        intro t ht
        have ht_lt : t < uCurve c Λ vTilde := lt_of_le_of_lt ht.2 hb_lt
        exact (xi_vCurve_lt_iff_lt_uCurve hc hΛ (lt_trans ht_lt huC_neg) hvT_neg).2 ht_lt
      have hsub : XiOde.curvedStrip uTilde b vTilde (vCurve c Λ) ⊆
          regionIIBootXi c Λ uIn uTilde vTilde := by
        intro q hq
        have hq_lt : q.1 < uCurve c Λ vTilde := lt_of_le_of_lt hq.1.2 hb_lt
        have hq_neg : q.1 < 0 := lt_trans hq_lt huC_neg
        have hvq_neg : q.2 < 0 := lt_of_le_of_lt hq.2.2 hvT_neg
        have hv_rII : -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |q.1| ^ (1 + alphaC c / c ^ 2)) ≤ q.2 := by
          change vCurve c Λ q.1 ≤ q.2; exact hq.2.1
        exact ⟨⟨le_trans huIn_uT hq.1.1, hq_neg, hv_rII, hvq_neg⟩,
          hq.1.1, hq_lt.le, hq.2.2⟩
      have hpE : p ∈ XiOde.curvedStrip uTilde b vTilde (vCurve c Λ) :=
        ⟨⟨hp.2.1, hpb.le⟩, ⟨by change -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (1 + alphaC c / c ^ 2)) ≤ p.2; exact hp.1.2.2.1, hp.2.2.2⟩⟩
      have hE := XiOde.uniqueDiffOn_curvedStrip hab hwidth
        (fun t ht => (((vCurve_contDiffOn hc).mono (fun s hs => lt_of_le_of_lt hs.2 hb_neg)).differentiableOn
          (by norm_num) t ht).hasDerivWithinAt)
      refine ⟨(hE p hpE).mono hsub, ?_⟩
      let R : Set (ℝ × ℝ) := Icc uTilde b ×ˢ Icc (0 : ℝ) 1
      let R0 : Set (ℝ × ℝ) := Ioo uTilde b ×ˢ Ioo (0 : ℝ) 1
      have hcl : R ⊆ closure R0 := by
        simp only [R, R0, closure_prod_eq, closure_Ioo hab.ne,
          closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        exact Subset.rfl
      have hvc_cont : Continuous (vCurve c Λ) := by
        unfold vCurve
        exact (continuous_const.mul ((continuous_abs).rpow_const (fun _ => Or.inr (by
          rw [Riid288.one_add_alphaC_div_sq hc0]; positivity)))).neg
      have hP : Continuous (XiOde.stripParam vTilde (vCurve c Λ)) :=
        continuous_fst.prodMk ((hvc_cont.comp continuous_fst).add
          ((continuous_const.sub (hvc_cont.comp continuous_fst)).mul continuous_snd))
      let O : Set (ℝ × ℝ) :=
        {q | uTilde < q.1 ∧ q.1 < b ∧ vCurve c Λ q.1 < q.2 ∧ q.2 < vTilde}
      have ho : IsOpen O :=
        (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            ((isOpen_lt (hvc_cont.comp continuous_fst) continuous_snd).inter
              (isOpen_lt continuous_snd continuous_const)))
      have hOsub : O ⊆ regionIIBootXi c Λ uIn uTilde vTilde := by
        intro q hq
        have hq_lt : q.1 < uCurve c Λ vTilde := lt_trans hq.2.1 hb_lt
        have hq_neg : q.1 < 0 := lt_trans hq_lt huC_neg
        have hq2_neg : q.2 < 0 := lt_trans hq.2.2.2 hvT_neg
        have hv_rII : -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |q.1| ^ (1 + alphaC c / c ^ 2)) ≤ q.2 := by
          change vCurve c Λ q.1 ≤ q.2; exact hq.2.2.1.le
        exact ⟨⟨le_trans huIn_uT hq.1.le, hq_neg, hv_rII, hq2_neg⟩,
          hq.1.le, hq_lt.le, hq.2.2.2.le⟩
      have hmaps : XiOde.stripParam vTilde (vCurve c Λ) '' R0 ⊆
          interior (regionIIBootXi c Λ uIn uTilde vTilde) := by
        rintro q ⟨s, hs, rfl⟩
        apply interior_maximal hOsub ho
        change uTilde < s.1 ∧ s.1 < b ∧ vCurve c Λ s.1 < vCurve c Λ s.1 + (vTilde - vCurve c Λ s.1) * s.2 ∧
          vCurve c Λ s.1 + (vTilde - vCurve c Λ s.1) * s.2 < vTilde
        have hw := hwidth s.1 ⟨hs.1.1.le, hs.1.2.le⟩
        refine ⟨hs.1.1, hs.1.2, ?_, ?_⟩ <;> nlinarith [hs.2.1, hs.2.2]
      have hpimage : p ∈ XiOde.stripParam vTilde (vCurve c Λ) '' R := by
        rw [XiOde.stripParam_image hwidth]; exact hpE
      obtain ⟨s, hs, hsP⟩ := hpimage
      apply closure_mono hmaps
      rw [← hsP]
      exact image_closure_subset_closure_image hP (mem_image_of_mem _ (hcl hs))
    · have hp2 : p.2 = vTilde := by
        have hv_lo : vCurve c Λ p.1 ≤ p.2 := by
          change -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (1 + alphaC c / c ^ 2)) ≤ p.2
          exact hp.1.2.2.1
        have hv_eq : vCurve c Λ p.1 = vTilde := by
          rw [heq_p, Riid288.vCurve_uCurve hc0 hΛ hvT_neg]
        linarith [hp.2.2.2]
      let a := uTilde
      let b := uCurve c Λ vTilde
      let m := Riid288.curveK c Λ * (c ^ 2 + 2) * |b| ^ (c ^ 2 + 1)
      have hm : 0 < m := by
        dsimp [m]
        exact mul_pos (mul_pos hK (by positivity)) (Real.rpow_pos_of_pos (abs_pos.mpr huC_neg.ne) _)
      have hMVT : ∀ t ∈ Icc a b, vCurve c Λ t ≤ vTilde + m * (t - b) := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | htb
        · rw [Riid288.vCurve_uCurve hc0 hΛ hvT_neg]; simp
        · have hcd : ContinuousOn (vCurve c Λ) (Icc t b) :=
            (vCurve_contDiffOn hc).continuousOn.mono (fun s hs => lt_of_le_of_lt hs.2 huC_neg)
          have hderiv : ∀ s ∈ Ioo t b, HasDerivAt (vCurve c Λ)
              (Riid288.curveK c Λ * (c ^ 2 + 2) * |s| ^ (c ^ 2 + 1)) s :=
            fun s hs => vCurve_hasDerivAt hc (lt_trans hs.2 huC_neg)
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (vCurve c Λ) _ htb hcd hderiv
          have hξ_neg : ξ < 0 := lt_trans hξ.2 huC_neg
          have h_abs : |b| ≤ |ξ| := by
            rw [abs_of_neg huC_neg, abs_of_neg hξ_neg]; linarith [hξ.2]
          have hpow_le : |b| ^ (c ^ 2 + 1) ≤ |ξ| ^ (c ^ 2 + 1) :=
            Real.rpow_le_rpow (abs_nonneg b) h_abs (by positivity)
          have hm_le : m ≤ Riid288.curveK c Λ * (c ^ 2 + 2) * |ξ| ^ (c ^ 2 + 1) := by
            dsimp [m]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
          have hdiff : 0 < b - t := sub_pos.mpr htb
          have hvb : vCurve c Λ b = vTilde := Riid288.vCurve_uCurve hc0 hΛ hvT_neg
          rw [hvb, eq_div_iff hdiff.ne'] at hslope
          have := mul_le_mul_of_nonneg_right hm_le hdiff.le
          linarith
      let T : Set (ℝ × ℝ) :=
        {q | a ≤ q.1 ∧ q.1 ≤ b ∧ vTilde + m * (q.1 - b) ≤ q.2 ∧ q.2 ≤ vTilde}
      have hT_sub : T ⊆ regionIIBootXi c Λ uIn uTilde vTilde := by
        intro q hq
        have hq1_neg : q.1 < 0 := lt_of_le_of_lt hq.2.1 huC_neg
        have hq2_neg : q.2 < 0 := lt_of_le_of_lt hq.2.2.2 hvT_neg
        have hvc_le : vCurve c Λ q.1 ≤ q.2 := le_trans (hMVT q.1 ⟨hq.1, hq.2.1⟩) hq.2.2.1
        have hv_rII : -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |q.1| ^ (1 + alphaC c / c ^ 2)) ≤ q.2 := by
          change vCurve c Λ q.1 ≤ q.2; exact hvc_le
        exact ⟨⟨le_trans huIn_uT hq.1, hq1_neg, hv_rII, hq2_neg⟩, hq.1, hq.2.1, hq.2.2.2⟩
      have hT_conv : Convex ℝ T := by
        intro x hx y hy s t hs ht hst
        have hfst : (s • x + t • y).1 = s * x.1 + t * y.1 := rfl
        have hsnd : (s • x + t • y).2 = s * x.2 + t * y.2 := rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hfst]
          linarith only [mul_le_mul_of_nonneg_left hx.1 hs, mul_le_mul_of_nonneg_left hy.1 ht,
            (by linear_combination -a * hst : a = s * a + t * a)]
        · rw [hfst]
          linarith only [mul_le_mul_of_nonneg_left hx.2.1 hs, mul_le_mul_of_nonneg_left hy.2.1 ht,
            (by linear_combination -b * hst : b = s * b + t * b)]
        · rw [hfst, hsnd]
          have h1 : s * (vTilde + m * (x.1 - b)) ≤ s * x.2 := mul_le_mul_of_nonneg_left hx.2.2.1 hs
          have h2 : t * (vTilde + m * (y.1 - b)) ≤ t * y.2 := mul_le_mul_of_nonneg_left hy.2.2.1 ht
          have heq : s * (vTilde + m * (x.1 - b)) + t * (vTilde + m * (y.1 - b)) =
              vTilde + m * (s * x.1 + t * y.1 - b) := by
            calc
              _ = (s + t) * vTilde + m * (s * x.1 + t * y.1 - (s + t) * b) := by ring
              _ = vTilde + m * (s * x.1 + t * y.1 - b) := by rw [hst, one_mul, one_mul]
          linarith only [h1, h2, heq]
        · rw [hsnd]
          linarith only [mul_le_mul_of_nonneg_left hx.2.2.2 hs, mul_le_mul_of_nonneg_left hy.2.2.2 ht,
            (by linear_combination -vTilde * hst : vTilde = s * vTilde + t * vTilde)]
      let O : Set (ℝ × ℝ) :=
        {q | a < q.1 ∧ q.1 < b ∧ vTilde + m * (q.1 - b) < q.2 ∧ q.2 < vTilde}
      have hO_open : IsOpen O :=
        (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            ((isOpen_lt (continuous_const.add (continuous_const.mul (continuous_fst.sub continuous_const)))
              continuous_snd).inter
              (isOpen_lt continuous_snd continuous_const)))
      have hO_sub : O ⊆ T := fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
      let q0 : ℝ × ℝ := ((a + b) / 2, vTilde + m * ((a - b) / 4))
      have hq0 : q0 ∈ interior T := by
        apply interior_maximal hO_sub hO_open
        have hneg : a - b < 0 := sub_neg.mpr hlt
        refine ⟨by dsimp [q0, a, b]; linarith only [hlt], by dsimp [q0, a, b]; linarith only [hlt], ?_, ?_⟩
        · dsimp [q0]; nlinarith only [hneg, hm]
        · dsimp [q0]; nlinarith only [hneg, hm]
      have hp_eq : p = (b, vTilde) := Prod.ext heq_p hp2
      have hpT : p ∈ T := by
        rw [hp_eq]; refine ⟨hlt.le, le_rfl, ?_, le_rfl⟩; simp [b]
      have hiT : (interior T).Nonempty := ⟨q0, hq0⟩
      have hclT : T ⊆ closure (interior T) := by
        rw [Convex.closure_interior_eq_closure_of_nonempty_interior hT_conv hiT]
        exact subset_closure
      exact ⟨((uniqueDiffOn_convex hT_conv hiT) p hpT).mono hT_sub,
        closure_mono (interior_mono hT_sub) (hclT hpT)⟩
  exact ⟨fun p hp => (hlocal p hp).1, fun p hp => (hlocal p hp).2⟩

/-- Continuity on `regionIIBootXi` of the vertical integral `p ↦ ∫ v' in v_𝒞(p.1)..p.2, f (p.1, v')`. -/
lemma continuousOn_boot_vertical_integral {c Λ uIn uTilde vTilde : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn) (hle : uTilde ≤ uCurve c Λ vTilde)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (regionIIBootXi c Λ uIn uTilde vTilde)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ v' in vCurve c Λ p.1..p.2, f (p.1, v'))
      (regionIIBootXi c Λ uIn uTilde vTilde) := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have huIn_uT : uIn ≤ uTilde := hTilde.1
  have hvT_neg : vTilde < 0 := hTilde.2.2.2
  have huC_neg : uCurve c Λ vTilde < 0 := xi_uCurve_neg_of_neg hc hΛ hvT_neg
  let cu : ℝ → ℝ := fun u' => max uTilde (min u' (uCurve c Λ vTilde))
  have hcu : Continuous cu := continuous_const.max (continuous_id.min continuous_const)
  have hcuI : ∀ u', cu u' ∈ Icc uTilde (uCurve c Λ vTilde) := fun u' =>
    ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩
  have hvc_cont : Continuous (vCurve c Λ) := by
    unfold vCurve
    exact (continuous_const.mul ((continuous_abs).rpow_const (fun _ => Or.inr (by
      rw [Riid288.one_add_alphaC_div_sq hc0]; positivity)))).neg
  let cv : ℝ × ℝ → ℝ := fun q => max (vCurve c Λ (cu q.1)) (min q.2 vTilde)
  have hcv : Continuous cv := (hvc_cont.comp (hcu.comp continuous_fst)).max
    (continuous_snd.min continuous_const)
  have hcvI : ∀ q : ℝ × ℝ, cv q ∈ Icc (vCurve c Λ (cu q.1)) vTilde := by
    intro q
    have hcu_neg : cu q.1 < 0 := lt_of_le_of_lt (hcuI q.1).2 huC_neg
    have hvle : vCurve c Λ (cu q.1) ≤ vTilde :=
      (xi_vCurve_le_iff_le_uCurve hc hΛ hcu_neg hvT_neg).2 (hcuI q.1).2
    exact ⟨le_max_left _ _, max_le hvle (min_le_right _ _)⟩
  let P : ℝ × ℝ → ℝ × ℝ := fun q => (cu q.1, cv q)
  have hP : Continuous P := (hcu.comp continuous_fst).prodMk hcv
  have hPm : ∀ q, P q ∈ regionIIBootXi c Λ uIn uTilde vTilde := by
    intro q
    have hcu_neg : cu q.1 < 0 := lt_of_le_of_lt (hcuI q.1).2 huC_neg
    have hcv_neg : cv q < 0 := lt_of_le_of_lt (hcvI q).2 hvT_neg
    have hv_rII : -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |cu q.1| ^ (1 + alphaC c / c ^ 2)) ≤ cv q := by
      change vCurve c Λ (cu q.1) ≤ cv q; exact (hcvI q).1
    exact ⟨⟨le_trans huIn_uT (hcuI q.1).1, hcu_neg, hv_rII, hcv_neg⟩,
      (hcuI q.1).1, (hcuI q.1).2, (hcvI q).2⟩
  let G : ℝ × ℝ → ℝ := fun q => f (P q)
  have hG : Continuous G := hf.comp_continuous hP hPm
  have hG' : Continuous (fun q : (ℝ × ℝ) × ℝ => G (q.1.1, q.2)) :=
    hG.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hInt1 : Continuous (fun p : ℝ × ℝ => ∫ v' in (0 : ℝ)..p.2, G (p.1, v')) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) v' => G (p.1, v')) hG' continuous_snd
  have hInt2 : Continuous (fun p : ℝ × ℝ => ∫ v' in (0 : ℝ)..vCurve c Λ p.1, G (p.1, v')) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) v' => G (p.1, v')) hG' (hvc_cont.comp continuous_fst)
  have hInt : Continuous (fun p : ℝ × ℝ => ∫ v' in vCurve c Λ p.1..p.2, G (p.1, v')) := by
    have heq : (fun p : ℝ × ℝ => ∫ v' in vCurve c Λ p.1..p.2, G (p.1, v')) =
        (fun p : ℝ × ℝ => (∫ v' in (0 : ℝ)..p.2, G (p.1, v')) -
          ∫ v' in (0 : ℝ)..vCurve c Λ p.1, G (p.1, v')) := by
      funext p
      have hint1 : IntervalIntegrable (fun v' => G (p.1, v')) volume 0 (vCurve c Λ p.1) :=
        (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun v' => G (p.1, v')) volume (vCurve c Λ p.1) p.2 :=
        (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    rw [heq]; exact hInt1.sub hInt2
  apply hInt.continuousOn.congr
  intro p hp
  have hcu_eq : cu p.1 = p.1 := by simp only [cu, min_eq_left hp.2.2.1, max_eq_right hp.2.1]
  have hvc_le : vCurve c Λ p.1 ≤ p.2 := by
    change -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (1 + alphaC c / c ^ 2)) ≤ p.2
    exact hp.1.2.2.1
  apply intervalIntegral.integral_congr
  intro v' hv'
  rw [uIcc_of_le hvc_le] at hv'
  have hcv_eq : cv (p.1, v') = v' := by
    dsimp [cv]; rw [hcu_eq, min_eq_left (le_trans hv'.2 hp.2.2.2), max_eq_right hv'.1]
  simp only [G, P, hcu_eq, hcv_eq]

/-- Exact curve-`𝒞` log-lapse identity and `(N2)` expansion (RII-MAIN-GAPS §4.4 L137). -/
lemma curveC_log_gamma_exact {c Λ u : ℝ} (hc0 : 0 < c ^ 2) (hΛ : Λ < 0) (hu : u < 0) :
    Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (vCurve c Λ u / u)) =
      Real.log (4 * |Λ|⁻¹ * |u| ^ (-alphaC c)) := by
  have hcn : c ≠ 0 := by intro h; simp [h] at hc0
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hu0 : 0 < |u| := abs_pos.mpr hu.ne
  have hvneg : vCurve c Λ u < 0 := xi_vCurve_neg_of_neg hcn hΛ hu
  have hposR : 0 < vCurve c Λ u / u := div_pos_of_neg_of_neg hvneg hu
  have harg : 0 < 4 * Real.sqrt (vCurve c Λ u / u) := by positivity
  rw [← Real.log_exp (Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (vCurve c Λ u / u)))]
  congr 1
  rw [Real.exp_sub, Real.exp_log (by norm_num),
    show 2 * c ^ 2 * Real.log (4 * Real.sqrt (vCurve c Λ u / u)) =
      Real.log ((4 * Real.sqrt (vCurve c Λ u / u)) ^ (2 * c ^ 2)) from
      (Real.log_rpow harg _).symm,
    Real.exp_log (Real.rpow_pos_of_pos harg _), Real.sqrt_eq_rpow,
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg hposR.le _),
    ← Real.rpow_mul hposR.le, show (1 / 2 : ℝ) * (2 * c ^ 2) = c ^ 2 by ring]
  have hratio : vCurve c Λ u / u =
      (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (alphaC c / c ^ 2) := by
    have hK : vCurve c Λ u =
        -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + alphaC c / c ^ 2)) := rfl
    have hexp : |u| ^ (1 + alphaC c / c ^ 2) = |u| * |u| ^ (alphaC c / c ^ 2) := by
      rw [add_comm, Real.rpow_add_one hu0.ne']; ring
    have huneg : u⁻¹ = (-|u|)⁻¹ := by rw [abs_of_neg hu]; ring
    rw [hK, hexp, div_eq_mul_inv, huneg]
    field_simp [hu0.ne']
  rw [hratio, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg hL.le _)) (Real.rpow_nonneg hu0.le _),
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_mul hL.le,
    ← Real.rpow_mul hu0.le,
    show zC c * c ^ 2 = -2 * c ^ 2 - 1 / 2 by unfold zC; field_simp [hc0.ne'],
    show 1 / c ^ 2 * c ^ 2 = 1 by field_simp [hc0.ne'],
    show alphaC c / c ^ 2 * c ^ 2 = alphaC c by field_simp [hc0.ne'],
    Real.rpow_one]
  have h4 : (4 : ℝ) ^ (2 * c ^ 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) = (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; congr 1; ring
  have h4half : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcalc : (4 : ℝ) ^ (2 * c ^ 2) * ((4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| * |u| ^ alphaC c) =
      (1 / 2) * |Λ| * |u| ^ alphaC c := by
    calc
      _ = ((4 : ℝ) ^ (2 * c ^ 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2)) * |Λ| *
            |u| ^ alphaC c := by ring
      _ = (1 / 2) * |Λ| * |u| ^ alphaC c := by rw [h4, h4half]
  rw [hcalc, Real.rpow_neg hu0.le]
  field_simp [hL.ne', (Real.rpow_pos_of_pos hu0 (alphaC c)).ne']
  ring

/-- Regularity and positivity of `γ`, `γ_𝒞`, and `ξ` on `regionIIBootXi`. -/
lemma regionIIBootXi_xi_contDiffOn {c Λ uIn uTilde vTilde : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hSub : regionIIBootXi c Λ uIn uTilde vTilde ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hdvr_pos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde, 0 < partialV D r p) :
    let E := regionIIBootXi c Λ uIn uTilde vTilde
    let γ := Model2.renormLapse D Ω2 r
    let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
    let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
    (∀ p ∈ E, (p.1, vCurve c Λ p.1) ∈ E) ∧
    (∀ p ∈ E, 0 < γ p) ∧ (∀ p ∈ E, 0 < γC p.1) ∧ (∀ p ∈ E, 0 < ξ p) ∧
    ContDiffOn ℝ 1 γ E ∧ ContDiffOn ℝ 1 (vCurve c Λ) (Icc uTilde (uCurve c Λ vTilde)) ∧
    ContDiffOn ℝ 1 (fun q => γC q.1) E ∧ ContDiffOn ℝ 1 ξ E := by
  intro E γ γC ξ
  have huC_neg : uCurve c Λ vTilde < 0 := xi_uCurve_neg_of_neg hc hΛ hTilde.2.2.2
  have hrv2 : ContDiffOn ℝ 2 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 2) hSol.2.2.2.1 hSol.2.1
  have hmem_curve : ∀ p ∈ E, (p.1, vCurve c Λ p.1) ∈ E := by
    intro p hp
    have hvle : vCurve c Λ p.1 ≤ p.2 := by
      change -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (1 + alphaC c / c ^ 2)) ≤ p.2
      exact hp.1.2.2.1
    exact ⟨⟨hp.1.1, hp.1.2.1, le_rfl, xi_vCurve_neg_of_neg hc hΛ hp.1.2.1⟩,
      hp.2.1, hp.2.2.1, le_trans hvle hp.2.2.2⟩
  have hγ_pos : ∀ p ∈ E, 0 < γ p := fun p hp =>
    div_pos (hSol.2.2.2.2.2.1 p (hSub hp)) (hdvr_pos p hp)
  have hγC_pos : ∀ p ∈ E, 0 < γC p.1 := fun p hp => hγ_pos _ (hmem_curve p hp)
  have hξ_pos : ∀ p ∈ E, 0 < ξ p := fun p hp => div_pos (hγ_pos p hp) (hγC_pos p hp)
  have hγ_cd : ContDiffOn ℝ 1 γ E :=
    (hSol.2.2.1.of_le (by norm_num)).mono hSub |>.div ((hrv2.of_le (by norm_num)).mono hSub)
      (fun p hp => (hdvr_pos p hp).ne')
  have hvc_cd : ContDiffOn ℝ 1 (vCurve c Λ) (Icc uTilde (uCurve c Λ vTilde)) :=
    (vCurve_contDiffOn hc).mono (fun t ht => lt_of_le_of_lt ht.2 huC_neg)
  have hγC_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => γC q.1) E := by
    have h1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (q.1, vCurve c Λ q.1)) E :=
      contDiffOn_fst.prodMk (hvc_cd.comp contDiffOn_fst (fun q hq => ⟨hq.2.1, hq.2.2.1⟩))
    exact hγ_cd.comp h1 hmem_curve
  exact ⟨hmem_curve, hγ_pos, hγC_pos, hξ_pos, hγ_cd, hvc_cd, hγC_cd,
    hγ_cd.div hγC_cd (fun p hp => (hγC_pos p hp).ne')⟩

lemma riiXi_exact_equations {c Λ uIn uTilde vTilde : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn) (hlt : uTilde < uCurve c Λ vTilde)
    (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hSub : regionIIBootXi c Λ uIn uTilde vTilde ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hr_pos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde, 0 < r p)
    (hdvr_pos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde, 0 < partialV D r p) :
    let E := regionIIBootXi c Λ uIn uTilde vTilde
    let γ := Model2.renormLapse D Ω2 r
    let θ := Model2.renormDvPhi D r φ
    let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
    let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
    let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
    ∀ p ∈ E,
      0 < γ p ∧ 0 < γC p.1 ∧ 0 < ξ p ∧
      partialV E (fun q => Real.log (ξ q)) p = θ p ^ 2 * partialV D r p ∧
      partialU D (fun q => θ q ^ 2 * partialV D r q) p =
        -(Λ / 2) * r p * γC p.1 * ξ p * (θ p ^ 2 * partialV D r p) -
          partialU D φ p * partialV D φ p ∧
      partialU E (fun q => Real.log (ξ q)) p =
        -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
            (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
          (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
          ∫ v' in vCurve c Λ p.1..p.2,
            ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
              partialU D φ (p.1, v') * partialV D φ (p.1, v')) ∧
      partialU E ξ p = ξ p * partialU E (fun q => Real.log (ξ q)) p := by
  intro E γ θ γC rC ξ
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  obtain ⟨hE_u, hE_cl⟩ := regionIIBootXi_calculus hc hΛ hTilde hlt
  have hD_u : UniqueDiffOn ℝ D := hSol.2.1
  have hvT_neg : vTilde < 0 := hTilde.2.2.2
  have huC_neg : uCurve c Λ vTilde < 0 := xi_uCurve_neg_of_neg hc hΛ hvT_neg
  have hΩ2 : ContDiffOn ℝ 2 Ω2 D := hSol.2.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hSol.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hSol.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hrv2 : ContDiffOn ℝ 2 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 2) hr3 hD_u
  have hφv1 : ContDiffOn ℝ 1 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hφ2 hD_u
  have hφu1 : ContDiffOn ℝ 1 (partialU D φ) D :=
    DoubleNull.contDiffOn_partialU (n := 1) hφ2 hD_u
  obtain ⟨hmem_curve, hγ_pos, hγC_pos, hξ_pos, hγ_cd, hvc_cd, hγC_cd, hξ_cd⟩ :=
    regionIIBootXi_xi_contDiffOn hc hΛ hTilde D Ω2 r φ hSub hSol hdvr_pos
  have hlogξ_cd : ContDiffOn ℝ 1 (fun q => Real.log (ξ q)) E :=
    hξ_cd.log (fun p hp => (hξ_pos p hp).ne')
  let F : ℝ × ℝ → ℝ := fun q => θ q ^ 2 * partialV D r q
  have hF_eq : EqOn F (fun q => r q * partialV D φ q ^ 2 / partialV D r q) E := by
    intro q hq
    dsimp [F, θ, Model2.renormDvPhi]
    have hr0 := hr_pos q hq
    have hrv0 := hdvr_pos q hq
    field_simp [hrv0.ne']
    rw [Real.sq_sqrt hr0.le]; ring
  have hF_cd : ContDiffOn ℝ 1 F E := by
    have hr1 : ContDiffOn ℝ 1 r E := (hr2.of_le (by norm_num)).mono hSub
    have hcd : ContDiffOn ℝ 1 (fun q => r q * partialV D φ q ^ 2 / partialV D r q) E :=
      (hr1.mul ((hφv1.mono hSub).pow 2)).div ((hrv2.of_le (by norm_num)).mono hSub)
        (fun q hq => (hdvr_pos q hq).ne')
    exact hcd.congr hF_eq
  have hdv_logγ : ∀ p ∈ E, partialV E (fun q => Real.log (γ q)) p = F p := by
    intro p hp
    have hγ_diff : DifferentiableWithinAt ℝ γ D p :=
      dwa_div_prod ((hΩ2.differentiableOn (by norm_num)) p (hSub hp))
        ((hrv2.differentiableOn (by norm_num)) p (hSub hp)) (hdvr_pos p hp).ne'
    have hγD_diff := hγ_diff.log (hγ_pos p hp).ne'
    rw [(XiOde.partials_restrict hSub (hE_u p hp) hγD_diff).2]
    have hpDv := Ident.pDvLogGamma hSol (hSub hp) (hdvr_pos p hp).ne' (hr_pos p hp).le
    rw [hpDv.1, hpDv.2]
  have hdv_logξ : ∀ p ∈ E, partialV E (fun q => Real.log (ξ q)) p = F p := by
    intro p hp
    have hlogγC_cd : ContDiffOn ℝ 1 (fun q => Real.log (γC q.1)) E :=
      hγC_cd.log (fun q hq => (hγC_pos q hq).ne')
    have hlogγ_diff : DifferentiableWithinAt ℝ (fun q => Real.log (γ q)) E p :=
      ((hγ_cd.log (fun q hq => (hγ_pos q hq).ne')).differentiableOn (by norm_num)) p hp
    have hlogγC_diff : DifferentiableWithinAt ℝ (fun q => Real.log (γC q.1)) E p :=
      (hlogγC_cd.differentiableOn (by norm_num)) p hp
    have heq : EqOn (fun q => Real.log (ξ q))
        (fun q => Real.log (γ q) - Real.log (γC q.1)) E :=
      fun q hq => Real.log_div (hγ_pos q hq).ne' (hγC_pos q hq).ne'
    have hdv_const : partialV E (fun q : ℝ × ℝ => Real.log (γC q.1)) p = 0 := by
      have hfst : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) E p :=
        hasFDerivAt_fst.hasFDerivWithinAt
      have h1d : DifferentiableWithinAt ℝ (fun u : ℝ => Real.log (γC u))
          (Icc uTilde (uCurve c Λ vTilde)) p.1 := by
        have h1' : ContDiffOn ℝ 1 (fun u : ℝ => (u, vCurve c Λ u)) (Icc uTilde (uCurve c Λ vTilde)) :=
          contDiffOn_id.prodMk hvc_cd
        have hmap : MapsTo (fun u : ℝ => (u, vCurve c Λ u)) (Icc uTilde (uCurve c Λ vTilde)) E := by
          intro u hu
          have hu_neg : u < 0 := lt_of_le_of_lt hu.2 huC_neg
          have hvle : vCurve c Λ u ≤ vTilde := (xi_vCurve_le_iff_le_uCurve hc hΛ hu_neg hvT_neg).2 hu.2
          exact ⟨⟨le_trans hTilde.1 hu.1, hu_neg, le_rfl, xi_vCurve_neg_of_neg hc hΛ hu_neg⟩,
            hu.1, hu.2, hvle⟩
        have h1 := (hγ_cd.log (fun q hq => (hγ_pos q hq).ne')).comp h1' hmap
        exact (h1.differentiableOn (by norm_num)) p.1 ⟨hp.2.1, hp.2.2.1⟩
      have hcomp := (h1d.hasDerivWithinAt).comp_hasFDerivWithinAt p hfst
        (fun q hq => ⟨hq.2.1, hq.2.2.1⟩)
      have hv' := partialV_eq_of_hasFDerivWithinAt hcomp (hE_u p hp)
      simpa [Function.comp_def] using hv'
    rw [partialV_congr heq hp, partialV_sub (hE_u p hp) hlogγ_diff hlogγC_diff, hdv_const, sub_zero]
    exact hdv_logγ p hp
  have hdu_F : ∀ p ∈ E, partialU D F p =
      -(Λ / 2) * r p * γC p.1 * ξ p * F p - partialU D φ p * partialV D φ p := by
    intro p hp
    have hpDu := Ident.pDuThetaEquations hSol (hSub hp) (hr_pos p hp) (hdvr_pos p hp).ne'
    have h2 := hpDu.2
    have hr0 := hr_pos p hp
    have hrv0 := hdvr_pos p hp
    have hγC0 := hγC_pos p hp
    have hmul : γC p.1 * ξ p = γ p := mul_div_cancel₀ (γ p) hγC0.ne'
    have hLHS : -(Λ / 2) * r p * γC p.1 * ξ p * F p - partialU D φ p * partialV D φ p =
        -(Λ / 2) * r p * γ p * F p - partialU D φ p * partialV D φ p := by
      rw [mul_assoc (-(Λ / 2) * r p) (γC p.1) (ξ p), hmul]
    rw [hLHS]
    dsimp [F, θ, Model2.renormDvPhi, γ, Model2.renormLapse] at h2 ⊢
    rw [h2]
    field_simp [hrv0.ne', (Real.sqrt_pos.mpr hr0).ne']
  -- Integration by parts on `[v_C(u), v]` for all `p ∈ E`
  have h_ibp : ∀ p ∈ E,
      (∫ v' in vCurve c Λ p.1..p.2,
        (-(Λ / 2) * r (p.1, v') * γC p.1 * ξ (p.1, v') * F (p.1, v') -
          partialU D φ (p.1, v') * partialV D φ (p.1, v'))) =
      (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
        ∫ v' in vCurve c Λ p.1..p.2,
          ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
            partialU D φ (p.1, v') * partialV D φ (p.1, v')) := by
    intro p hp
    let u := p.1
    let v := p.2
    let a := vCurve c Λ u
    have hvc_le : a ≤ v := by
      change -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + alphaC c / c ^ 2)) ≤ v
      exact hp.1.2.2.1
    have hu_le_uC : u ≤ uCurve c Λ v :=
      (xi_vCurve_le_iff_le_uCurve hc hΛ hp.1.2.1 hp.1.2.2.2).1 hvc_le
    have hseg : ∀ v' ∈ Icc a v, (u, v') ∈ E := fun v' hv' =>
      mem_regionIIBootXi_of_segment hc hΛ hvT_neg hp ⟨le_rfl, hu_le_uC⟩ hv'
    have hr_cont : ContinuousOn (fun v' => r (u, v')) (Icc a v) :=
      hr2.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun v' hv' => hSub (hseg v' hv'))
    have hξ_cont : ContinuousOn (fun v' => ξ (u, v')) (Icc a v) :=
      hξ_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hseg
    have hrv_cont : ContinuousOn (fun v' => partialV D r (u, v')) (Icc a v) :=
      hrv2.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun v' hv' => hSub (hseg v' hv'))
    have hξF_cont : ContinuousOn (fun v' => ξ (u, v') * F (u, v')) (Icc a v) :=
      (hξ_cd.continuousOn.mul hF_cd.continuousOn).comp (continuousOn_const.prodMk continuousOn_id) hseg
    have hr_deriv : ∀ v' ∈ Ioo a v, HasDerivAt (fun t => r (u, t)) (partialV D r (u, v')) v' := by
      intro v' hv'
      have hline : HasDerivWithinAt (fun t : ℝ => (u, t)) ((0 : ℝ), 1) (Icc a v) v' :=
        (hasDerivWithinAt_const v' (Icc a v) u).prodMk (hasDerivWithinAt_id v' (Icc a v))
      have hd := ((hr2.differentiableOn (by norm_num)) _ (hSub (hseg v' ⟨hv'.1.le, hv'.2.le⟩))).hasFDerivWithinAt
        |>.comp_hasDerivWithinAt v' hline (fun t ht => hSub (hseg t ht))
      simpa [partialV, Function.comp_def] using hd.hasDerivAt (Icc_mem_nhds hv'.1 hv'.2)
    have hξ_deriv : ∀ v' ∈ Ioo a v, HasDerivAt (fun t => ξ (u, t)) (ξ (u, v') * F (u, v')) v' := by
      intro v' hv'
      have hv'I : v' ∈ Icc a v := ⟨hv'.1.le, hv'.2.le⟩
      have hline : HasDerivWithinAt (fun t : ℝ => (u, t)) ((0 : ℝ), 1) (Icc a v) v' :=
        (hasDerivWithinAt_const v' (Icc a v) u).prodMk (hasDerivWithinAt_id v' (Icc a v))
      have hγ_diff : DifferentiableWithinAt ℝ γ D (u, v') :=
        dwa_div_prod ((hΩ2.differentiableOn (by norm_num)) _ (hSub (hseg v' hv'I)))
          ((hrv2.differentiableOn (by norm_num)) _ (hSub (hseg v' hv'I))) (hdvr_pos _ (hseg v' hv'I)).ne'
      have hdγ := (hγ_diff.hasFDerivWithinAt.comp_hasDerivWithinAt v' hline
        (fun t ht => hSub (hseg t ht))).hasDerivAt (Icc_mem_nhds hv'.1 hv'.2)
      have hlog_eq : partialV D (fun q => Real.log (γ q)) (u, v') =
          partialV D γ (u, v') / γ (u, v') := by
        have h := (Real.hasDerivAt_log (hγ_pos _ (hseg v' hv'I)).ne').comp_hasFDerivWithinAt
          (u, v') hγ_diff.hasFDerivWithinAt
        have hv0 := partialV_eq_of_hasFDerivWithinAt h (hD_u _ (hSub (hseg v' hv'I)))
        change partialV D (fun q => Real.log (γ q)) (u, v') = (γ (u, v'))⁻¹ * partialV D γ (u, v') at hv0
        rw [hv0, div_eq_mul_inv, mul_comm]
      have hpDv := Ident.pDvLogGamma hSol (hSub (hseg v' hv'I))
        (hdvr_pos _ (hseg v' hv'I)).ne' (hr_pos _ (hseg v' hv'I)).le
      have hF_val : partialV D γ (u, v') = γ (u, v') * F (u, v') := by
        have h1 : partialV D γ (u, v') / γ (u, v') = F (u, v') := by rw [← hlog_eq, hpDv.1, hpDv.2]
        exact ((div_eq_iff (hγ_pos _ (hseg v' hv'I)).ne').1 h1).trans (mul_comm _ _)
      have hdγ0 : HasDerivAt (fun t => γ (u, t)) (partialV D γ (u, v')) v' := by
        simpa [partialV, Function.comp_def] using hdγ
      have hdγ' : HasDerivAt (fun t => γ (u, t)) (γ (u, v') * F (u, v')) v' := hF_val ▸ hdγ0
      have hdξ := hdγ'.div_const (γC u)
      convert hdξ using 1
      dsimp [ξ]; ring
    have hprod_deriv : ∀ v' ∈ Ioo a v, HasDerivAt (fun t => r (u, t) * ξ (u, t))
        (partialV D r (u, v') * ξ (u, v') + r (u, v') * (ξ (u, v') * F (u, v'))) v' :=
      fun v' hv' => (hr_deriv v' hv').mul (hξ_deriv v' hv')
    have hint1 : IntervalIntegrable (fun v' => partialV D r (u, v') * ξ (u, v')) volume a v :=
      (hrv_cont.mul hξ_cont).intervalIntegrable_of_Icc hvc_le
    have hint2 : IntervalIntegrable (fun v' => r (u, v') * (ξ (u, v') * F (u, v'))) volume a v :=
      (hr_cont.mul hξF_cont).intervalIntegrable_of_Icc hvc_le
    have hprod_cont : ContinuousOn (fun v' => r (u, v') * ξ (u, v')) (Icc a v) := hr_cont.mul hξ_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hvc_le hprod_cont hprod_deriv
      (hint1.add hint2)
    have hadd := intervalIntegral.integral_add hint1 hint2
    change (∫ y in a..v, partialV D r (u, y) * ξ (u, y) + r (u, y) * (ξ (u, y) * F (u, y))) =
        (∫ v' in a..v, partialV D r (u, v') * ξ (u, v')) +
          ∫ v' in a..v, r (u, v') * (ξ (u, v') * F (u, v')) at hadd
    change (∫ y in a..v, partialV D r (u, y) * ξ (u, y) + r (u, y) * (ξ (u, y) * F (u, y))) =
        r (u, v) * ξ (u, v) - r (u, a) * ξ (u, a) at hftc
    have hibp : (∫ v' in a..v, r (u, v') * (ξ (u, v') * F (u, v'))) =
        r (u, v) * ξ (u, v) - r (u, a) * ξ (u, a) -
          ∫ v' in a..v, partialV D r (u, v') * ξ (u, v') := by linarith only [hftc, hadd]
    have hξa : ξ (u, a) = 1 := div_self (hγC_pos p hp).ne'
    have hI1 : IntervalIntegrable (fun v' => -(Λ / 2) * r (u, v') * γC u * ξ (u, v') * F (u, v'))
        volume a v :=
      ((((continuousOn_const.mul hr_cont).mul continuousOn_const).mul hξ_cont).mul
        (hF_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hseg)).intervalIntegrable_of_Icc hvc_le
    have hI2 : IntervalIntegrable (fun v' => partialU D φ (u, v') * partialV D φ (u, v'))
        volume a v :=
      ((hφu1.continuousOn.mul hφv1.continuousOn).comp (continuousOn_const.prodMk continuousOn_id)
        (fun v' hv' => hSub (hseg v' hv'))).intervalIntegrable_of_Icc hvc_le
    have hI3 : IntervalIntegrable (fun v' => (Λ / 2) * γ (u, v') * partialV D r (u, v'))
        volume a v :=
      ((continuousOn_const.mul (hγ_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hseg)).mul
        hrv_cont).intervalIntegrable_of_Icc hvc_le
    rw [intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_sub hI3 hI2]
    have hrew1 : (∫ v' in a..v, -(Λ / 2) * r (u, v') * γC u * ξ (u, v') * F (u, v')) =
        (-(Λ / 2) * γC u) * ∫ v' in a..v, r (u, v') * (ξ (u, v') * F (u, v')) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun v' _ => by ring)
    have hrew2 : (∫ v' in a..v, (Λ / 2) * γ (u, v') * partialV D r (u, v')) =
        ((Λ / 2) * γC u) * ∫ v' in a..v, partialV D r (u, v') * ξ (u, v') := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun v' _ => by
        have hξeq : γ (u, v') = γC u * ξ (u, v') := by
          dsimp [ξ]; exact (mul_div_cancel₀ (γ (u, v')) (hγC_pos p hp).ne').symm
        rw [hξeq]; ring)
    have hr_p : r (u, v) = r p := rfl
    have hξ_p : ξ (u, v) = ξ p := rfl
    have hrC_a : r (u, a) = rC p.1 := rfl
    rw [hrew1, hrew2, hibp, hξa, mul_one, hr_p, hξ_p, hrC_a]
    have hLabs : -(Λ / 2) = |Λ| / 2 := by rw [abs_of_neg hΛ]; ring
    calc
      -(Λ / 2) * γC u * (r p * ξ p - rC p.1 - ∫ v' in a..v, partialV D r (u, v') * ξ (u, v')) -
          ∫ v' in a..v, partialU D φ (u, v') * partialV D φ (u, v')
          = (-(Λ / 2)) * γC p.1 * (r p * ξ p - rC p.1) +
              (Λ / 2 * γC u * (∫ v' in a..v, partialV D r (u, v') * ξ (u, v')) -
                ∫ v' in a..v, partialU D φ (u, v') * partialV D φ (u, v')) := by ring
      _ = _ := by rw [hLabs]
  -- Step 4.2b: Exact formula on interior of `E`, then extend by continuity to all of `E`
  have h_interior : ∀ p ∈ interior E,
      partialU E (fun q => Real.log (ξ q)) p =
        -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
            (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
          (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
          ∫ v' in vCurve c Λ p.1..p.2,
            ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
              partialU D φ (p.1, v') * partialV D φ (p.1, v')) := by
    intro p hp_int
    have hp : p ∈ E := interior_subset hp_int
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
    have hlt_u : uTilde < p.1 := by
      have hmem : (p.1 - ε / 2, p.2) ∈ E := interior_subset (hball (by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp [abs_of_pos (half_pos hε), hε]))
      linarith [hmem.2.1]
    have hlt_v : vCurve c Λ p.1 < p.2 := by
      have hmem : (p.1, p.2 - ε / 2) ∈ E := interior_subset (hball (by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp [abs_of_pos (half_pos hε), hε]))
      have hvc : vCurve c Λ p.1 ≤ p.2 - ε / 2 := by
        change -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (1 + alphaC c / c ^ 2)) ≤ p.2 - ε / 2
        exact hmem.1.2.2.1
      linarith
    have hp_lt_uC : p.1 < uCurve c Λ p.2 :=
      (xi_vCurve_lt_iff_lt_uCurve hc hΛ hp.1.2.1 hp.1.2.2.2).1 hlt_v
    let b := (p.1 + uCurve c Λ p.2) / 2
    have hpb : p.1 < b := by dsimp [b]; linarith
    have hb_lt : b < uCurve c Λ p.2 := by dsimp [b]; linarith
    have hab : uTilde < b := lt_trans hlt_u hpb
    have huC_p2_neg : uCurve c Λ p.2 < 0 := xi_uCurve_neg_of_neg hc hΛ hp.1.2.2.2
    have hmem_vT : uCurve c Λ p.2 ≤ uCurve c Λ vTilde := by
      have hvle_T : vCurve c Λ (uCurve c Λ p.2) ≤ vTilde := by
        rw [Riid288.vCurve_uCurve hc0 hΛ hp.1.2.2.2]; exact hp.2.2.2
      exact (xi_vCurve_le_iff_le_uCurve hc hΛ huC_p2_neg hvT_neg).1 hvle_T
    have hwidth : ∀ t ∈ Icc uTilde b, vCurve c Λ t < p.2 := by
      intro t ht
      have ht_lt : t < uCurve c Λ p.2 := lt_of_le_of_lt ht.2 hb_lt
      exact (xi_vCurve_lt_iff_lt_uCurve hc hΛ (lt_trans ht_lt huC_p2_neg) hp.1.2.2.2).2 ht_lt
    let D' := XiOde.curvedStrip uTilde b p.2 (vCurve c Λ)
    have hD'_sub : D' ⊆ E := by
      intro q hq
      have hq_lt : q.1 < uCurve c Λ p.2 := lt_of_le_of_lt hq.1.2 hb_lt
      have hq_neg : q.1 < 0 := lt_trans hq_lt huC_p2_neg
      have hq2_neg : q.2 < 0 := lt_of_le_of_lt hq.2.2 hp.1.2.2.2
      have hv_rII : -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |q.1| ^ (1 + alphaC c / c ^ 2)) ≤ q.2 := by
        change vCurve c Λ q.1 ≤ q.2; exact hq.2.1
      exact ⟨⟨le_trans hTilde.1 hq.1.1, hq_neg, hv_rII, hq2_neg⟩,
        hq.1.1, le_trans hq_lt.le hmem_vT, le_trans hq.2.2 hp.2.2.2⟩
    have hD'_u : UniqueDiffOn ℝ D' := XiOde.uniqueDiffOn_curvedStrip hab hwidth
      (fun t ht => ((hvc_cd.mono (fun s hs => ⟨hs.1, le_trans hs.2 (le_trans hb_lt.le hmem_vT)⟩)).differentiableOn
        (by norm_num) t ht).hasDerivWithinAt)
    have hmap_D' : ∀ t ∈ Icc uTilde b, ∀ s ∈ Icc (0 : ℝ) 1,
        (t, vCurve c Λ t + (p.2 - vCurve c Λ t) * s) ∈ D' := by
      intro t ht s hs
      have hw := (hwidth t ht).le
      refine ⟨ht, ?_, ?_⟩ <;> nlinarith [hs.1, hs.2]
    let loD : ℝ → ℝ := fun t => Riid288.curveK c Λ * (c ^ 2 + 2) * |t| ^ (c ^ 2 + 1)
    have hloDc : ContinuousOn loD (Icc uTilde b) :=
      (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))).continuousOn
    have hlo_deriv : ∀ t ∈ Icc uTilde b, HasDerivWithinAt (vCurve c Λ) (loD t) (Icc uTilde b) t := by
      intro t ht
      have ht_neg : t < 0 := lt_trans (lt_of_le_of_lt ht.2 hb_lt) huC_p2_neg
      exact (vCurve_hasDerivAt hc ht_neg).hasDerivWithinAt
    have hmov := XiOde.hasDerivWithinAt_movingLower hab.le ⟨hlt_u.le, hpb.le⟩ hD'_u
      (hF_cd.mono hD'_sub)
      (hvc_cd.continuousOn.mono (fun t ht => ⟨ht.1, le_trans ht.2 (le_trans hb_lt.le hmem_vT)⟩))
      hloDc hlo_deriv hmap_D'
    have hmov_at : HasDerivAt (fun t => ∫ y in vCurve c Λ t..p.2, F (t, y))
        ((∫ y in vCurve c Λ p.1..p.2, partialU D' F (p.1, y)) -
          loD p.1 * F (p.1, vCurve c Λ p.1)) p.1 :=
      hmov.hasDerivAt (Icc_mem_nhds hlt_u hpb)
    have h_eq_slice : ∀ t ∈ Icc uTilde b,
        Real.log (ξ (t, p.2)) = ∫ y in vCurve c Λ t..p.2, F (t, y) := by
      intro t ht
      have hseg_t : ∀ y ∈ Icc (vCurve c Λ t) p.2, (t, y) ∈ D' := fun y hy => ⟨ht, hy⟩
      have hi := XiOde.integrate_partialV (hwidth t ht).le hD'_u (hlogξ_cd.mono hD'_sub) hseg_t
      have heq_int : (∫ y in vCurve c Λ t..p.2, partialV D' (fun q => Real.log (ξ q)) (t, y)) =
          ∫ y in vCurve c Λ t..p.2, F (t, y) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (hwidth t ht).le] at hy
        have hmem := hseg_t y hy
        have hdiff_E : DifferentiableWithinAt ℝ (fun q => Real.log (ξ q)) E (t, y) :=
          (hlogξ_cd.differentiableOn (by norm_num)) (t, y) (hD'_sub hmem)
        dsimp only
        rw [(XiOde.partials_restrict hD'_sub (hD'_u _ hmem) hdiff_E).2, hdv_logξ _ (hD'_sub hmem)]
      have hinit : Real.log (ξ (t, vCurve c Λ t)) = 0 := by
        have hmem := hD'_sub (hseg_t (vCurve c Λ t) ⟨le_rfl, (hwidth t ht).le⟩)
        dsimp [ξ]; rw [div_self (hγC_pos _ hmem).ne', Real.log_one]
      rw [← heq_int, hi, hinit, sub_zero]
    have hlogξ_at : HasDerivAt (fun t => Real.log (ξ (t, p.2)))
        (partialU E (fun q => Real.log (ξ q)) p) p.1 := by
      have hline : HasDerivWithinAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), 0) (Icc uTilde b) p.1 :=
        (hasDerivWithinAt_id p.1 (Icc uTilde b)).prodMk (hasDerivWithinAt_const p.1 (Icc uTilde b) p.2)
      have hmaps : MapsTo (fun t : ℝ => (t, p.2)) (Icc uTilde b) E :=
        fun t ht => hD'_sub ⟨ht, (hwidth t ht).le, le_rfl⟩
      have hd := ((hlogξ_cd.differentiableOn (by norm_num)) p hp).hasFDerivWithinAt.comp_hasDerivWithinAt
        p.1 hline hmaps
      have hd' : HasDerivWithinAt (fun t => Real.log (ξ (t, p.2)))
          (partialU E (fun q => Real.log (ξ q)) p) (Icc uTilde b) p.1 := by
        simpa [partialU, Function.comp_def] using hd
      exact hd'.hasDerivAt (Icc_mem_nhds hlt_u hpb)
    have hderiv_eq : partialU E (fun q => Real.log (ξ q)) p =
        (∫ y in vCurve c Λ p.1..p.2, partialU D' F (p.1, y)) -
          loD p.1 * F (p.1, vCurve c Λ p.1) := by
      have hevent : (fun t => Real.log (ξ (t, p.2))) =ᶠ[𝓝 p.1]
          (fun t => ∫ y in vCurve c Λ t..p.2, F (t, y)) :=
        eventually_of_mem (Icc_mem_nhds hlt_u hpb) h_eq_slice
      exact (hlogξ_at.congr_of_eventuallyEq hevent.symm).unique hmov_at
    have hint_D : (∫ y in vCurve c Λ p.1..p.2, partialU D' F (p.1, y)) =
        ∫ y in vCurve c Λ p.1..p.2,
          (-(Λ / 2) * r (p.1, y) * γC p.1 * ξ (p.1, y) * F (p.1, y) -
            partialU D φ (p.1, y) * partialV D φ (p.1, y)) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hlt_v.le] at hy
      have hmem : (p.1, y) ∈ D' := ⟨⟨hlt_u.le, hpb.le⟩, hy⟩
      have hdiff_E : DifferentiableWithinAt ℝ F E (p.1, y) :=
        (hF_cd.differentiableOn (by norm_num)) (p.1, y) (hD'_sub hmem)
      have hdiff_D : DifferentiableWithinAt ℝ F D (p.1, y) := by
        have hr_d := (hr2.differentiableOn (by norm_num)) _ (hSub (hD'_sub hmem))
        have hφv_d := (hφv1.differentiableOn (by norm_num)) _ (hSub (hD'_sub hmem))
        have hrv_d := (hrv2.differentiableOn (by norm_num)) _ (hSub (hD'_sub hmem))
        have hd_eq : DifferentiableWithinAt ℝ (fun q => r q * partialV D φ q ^ 2 / partialV D r q)
            D (p.1, y) :=
          dwa_div_prod (hr_d.mul (hφv_d.pow 2)) hrv_d (hdvr_pos _ (hD'_sub hmem)).ne'
        have hr_ev : ∀ᶠ q in 𝓝[D] (p.1, y), 0 < r q ∧ 0 < partialV D r q :=
          ((hr2.continuousOn (p.1, y) (hSub (hD'_sub hmem))).eventually
            (Ioi_mem_nhds (hr_pos _ (hD'_sub hmem)))).and
          ((hrv2.continuousOn (p.1, y) (hSub (hD'_sub hmem))).eventually
            (Ioi_mem_nhds (hdvr_pos _ (hD'_sub hmem))))
        refine hd_eq.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hr_ev] with q ⟨hq_r, hq_rv⟩
          dsimp [F, θ, Model2.renormDvPhi]
          field_simp [hq_rv.ne']; rw [Real.sq_sqrt hq_r.le]; ring
        · dsimp [F, θ, Model2.renormDvPhi]
          have hr0 := hr_pos _ (hD'_sub hmem)
          have hrv0 := hdvr_pos _ (hD'_sub hmem)
          field_simp [hrv0.ne']; rw [Real.sq_sqrt hr0.le]; ring
      dsimp only
      rw [(XiOde.partials_restrict hD'_sub (hD'_u _ hmem) hdiff_E).1,
        (XiOde.partials_restrict hSub (hE_u _ (hD'_sub hmem)) hdiff_D).1]
      exact hdu_F (p.1, y) (hD'_sub hmem)
    rw [hderiv_eq, hint_D, h_ibp p hp]
    dsimp [loD, F]; ring
  -- Extend from `interior E` to all of `E` by continuity
  have h_all : ∀ p ∈ E,
      partialU E (fun q => Real.log (ξ q)) p =
        -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
            (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
          (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
          ∫ v' in vCurve c Λ p.1..p.2,
            ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
              partialU D φ (p.1, v') * partialV D φ (p.1, v')) := by
    have hLHS_cont : ContinuousOn (partialU E (fun q => Real.log (ξ q))) E :=
      (hlogξ_cd.continuousOn_fderivWithin hE_u (by norm_num)).clm_apply continuousOn_const
    have hcurve_cont : ContinuousOn (fun p : ℝ × ℝ => (p.1, vCurve c Λ p.1)) E :=
      continuousOn_fst.prodMk (hvc_cd.continuousOn.comp continuousOn_fst (fun q hq => ⟨hq.2.1, hq.2.2.1⟩))
    have hlo_cont : ContinuousOn (fun p : ℝ × ℝ => -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1))) E :=
      ((continuous_const.mul ((continuous_abs.comp continuous_fst).rpow_const
        (fun _ => Or.inr (by positivity)))).neg).continuousOn
    have hRHS_cont : ContinuousOn (fun p : ℝ × ℝ =>
        -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
            (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
          (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
          ∫ v' in vCurve c Λ p.1..p.2,
            ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
              partialU D φ (p.1, v') * partialV D φ (p.1, v'))) E :=
      ((hlo_cont.mul (hF_cd.continuousOn.comp hcurve_cont hmem_curve)).add
        ((continuousOn_const.mul hγC_cd.continuousOn).mul
          (((hr2.continuousOn.mono hSub).mul hξ_cd.continuousOn).sub
            ((hr2.continuousOn.mono hSub).comp hcurve_cont hmem_curve)))).add
        (continuousOn_boot_vertical_integral hc hΛ hTilde hlt.le
          (((continuousOn_const.mul hγ_cd.continuousOn).mul (hrv2.continuousOn.mono hSub)).sub
            ((hφu1.continuousOn.mono hSub).mul (hφv1.continuousOn.mono hSub))))
    exact fun p hp => (EqOn.of_subset_closure h_interior hLHS_cont hRHS_cont interior_subset hE_cl) hp
  intro p hp
  refine ⟨hγ_pos p hp, hγC_pos p hp, hξ_pos p hp, hdv_logξ p hp, hdu_F p hp, h_all p hp, ?_⟩
  have hexp : EqOn ξ (fun q => Real.exp (Real.log (ξ q))) E :=
    fun q hq => (Real.exp_log (hξ_pos q hq)).symm
  have hlog_diff : DifferentiableWithinAt ℝ (fun q => Real.log (ξ q)) E p :=
    (hlogξ_cd.differentiableOn (by norm_num)) p hp
  have hc_exp := (Real.hasDerivAt_exp (Real.log (ξ p))).comp_hasFDerivWithinAt p
    hlog_diff.hasFDerivWithinAt
  have hu_exp := partialU_eq_of_hasFDerivWithinAt hc_exp (hE_u p hp)
  rw [partialU_congr hexp hp]
  change partialU E (Real.exp ∘ fun q => Real.log (ξ q)) p = _
  rw [hu_exp, smul_apply, smul_eq_mul, Real.exp_log (hξ_pos p hp)]
  rfl

/-- Pure scalar algebra for Step 4.4 of RII-MAIN-GAPS §4 (L134–149): bounds the non-integral
error pieces `A_err + B_err` of `I` in both L.1579 and (4.4). -/
lemma riiXi_point_bounds {q A CP K₀ Λ u v rVal rCVal γVal γCVal θ2dvrC k : ℝ}
    (hq34 : 3 / 4 ≤ q) (hq1 : q < 1) (hA : 0 < A) (hCP : 0 < CP) (hK₀ : 0 < K₀) (hL : 0 < |Λ|)
    (hu_neg : u < 0) (hu1 : |u| ≤ 1) (hk_pos : 0 < k)
    (hγ_pos : 0 < γVal) (hγC_pos : 0 < γCVal)
    (hA_small : A * |u| ^ (2 - q * (q + 1)) ≤ 1 / 4)
    (hk_val : k * (|-(K₀ * |u| ^ (q + 2))|)⁻¹ = (q + 2) * |u|⁻¹)
    (hk_csq : k * (q / (|-(K₀ * |u| ^ (q + 2))|)) = (q + q * (q + 1)) / |u|)
    (hth_err : |θ2dvrC - q / (|-(K₀ * |u| ^ (q + 2))|)| ≤
      A * (|u| ^ (2 - q * (q + 1)) * (|-(K₀ * |u| ^ (q + 2))|) ^ (-1 : ℝ)))
    (hlog_err : |Real.log (γCVal / (4 * |Λ|⁻¹ * |u| ^ (-(q * (q + 1)))))| ≤
      A * |u| ^ (2 - q * (q + 1)))
    (hr_err : |rVal - |u| / 2| ≤ CP * |u| ^ (q + 2))
    (hrC_err : |rCVal - (-(K₀ * |u| ^ (q + 2)) - u) / 2| ≤ A * |u| ^ (3 : ℕ))
    (hγ_hi : γVal ≤ CP * (|v| ^ q * |u| ^ (-q) + |u| ^ 2)⁻¹) :
    let α := q * (q + 1)
    let ξ := γVal / γCVal
    let C_rho := max CP (K₀ / 2 + A)
    let C_B1 := max (2 * A) ((|Λ| / 2) * C_rho)
    let C_xi := CP * |Λ| / 2 + 1
    let C_B2 := 2 * A * C_xi + 4 * C_rho * C_xi
    let C_A2 := A * (q + 2)
    let A_err := k * θ2dvrC - (q + α) / |u|
    let B_err := (ξ - 1) * |u| ^ (1 - α) - (|Λ| / 2) * γCVal * (rVal * ξ - rCVal)
    |A_err| ≤ A * (|k| * |u| ^ (2 - α) * (|-(K₀ * |u| ^ (q + 2))|)⁻¹) ∧
    |B_err| ≤ C_B1 * ((ξ + 1) * (|γCVal| * |u| ^ (q + 2) + |u| ^ (3 - 2 * α))) ∧
    |A_err| + |B_err| ≤ (C_A2 + C_B2) * |u| ^ (1 - α) := by
  intro α ξ C_rho C_B1 C_xi C_B2 C_A2 A_err B_err
  have hu_pos : 0 < |u| := abs_pos.mpr hu_neg.ne
  have hξ_pos : 0 < ξ := div_pos hγ_pos hγC_pos
  have hA1 : |A_err| ≤ A * (|k| * |u| ^ (2 - α) * (|-(K₀ * |u| ^ (q + 2))|)⁻¹) := by
    have hdiff : A_err = k * (θ2dvrC - q / (|-(K₀ * |u| ^ (q + 2))|)) := by
      dsimp [A_err, α]; rw [← hk_csq]; ring
    rw [hdiff, abs_mul, abs_of_pos hk_pos]
    rw [Real.rpow_neg_one] at hth_err
    exact (mul_le_mul_of_nonneg_left hth_err hk_pos.le).trans_eq (by dsimp [α]; ring)
  have hA2 : |A_err| ≤ C_A2 * |u| ^ (1 - α) := by
    have hpow_1α : |u|⁻¹ * |u| ^ (2 - α) = |u| ^ (1 - α) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu_pos]; congr 1; ring
    calc
      |A_err| ≤ A * ((k * (|-(K₀ * |u| ^ (q + 2))|)⁻¹) * |u| ^ (2 - α)) := by
          simpa [abs_of_pos hk_pos, mul_assoc, mul_left_comm, mul_comm] using hA1
      _ = A * ((q + 2) * (|u|⁻¹ * |u| ^ (2 - α))) := by rw [hk_val]; ring
      _ = C_A2 * |u| ^ (1 - α) := by rw [hpow_1α]; dsimp [C_A2]; ring
  let e1 := (|Λ| / 4) * |u| ^ α * γCVal - 1
  have he1_eq : (|Λ| / 4) * |u| ^ α * γCVal = γCVal / (4 * |Λ|⁻¹ * |u| ^ (-α)) := by
    rw [Real.rpow_neg hu_pos.le]
    field_simp [hL.ne', (Real.rpow_pos_of_pos hu_pos α).ne']
  have he1_abs : |e1| ≤ 2 * A * |u| ^ (2 - α) := by
    have hexp := Real.abs_exp_sub_one_le (hlog_err.trans (hA_small.trans (by norm_num)))
    rw [Real.exp_log (div_pos hγC_pos (by positivity)), ← he1_eq] at hexp
    have hl := hlog_err; rw [← he1_eq] at hl
    dsimp [e1]; linarith only [hexp, hl]
  have he1_half : |e1| ≤ 1 / 2 := he1_abs.trans (by linarith only [hA_small])
  have hγC_eq : (|Λ| / 2) * γCVal = 2 * |u| ^ (-α) * (1 + e1) := by
    dsimp [e1]; rw [Real.rpow_neg hu_pos.le]
    field_simp [hL.ne', (Real.rpow_pos_of_pos hu_pos α).ne']; ring
  have hγC_lo : 2 * |Λ|⁻¹ * |u| ^ (-α) ≤ γCVal := by
    have h1 : 1 / 2 ≤ 1 + e1 := by linarith only [(abs_le.mp he1_half).1]
    have h2 : |u| ^ (-α) ≤ (|Λ| / 2) * γCVal := by
      rw [hγC_eq]; nlinarith only [h1, Real.rpow_pos_of_pos hu_pos (-α)]
    calc
      2 * |Λ|⁻¹ * |u| ^ (-α) ≤ (2 * |Λ|⁻¹) * ((|Λ| / 2) * γCVal) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = γCVal := by field_simp [hL.ne']
  let ρ := rVal - |u| / 2
  let ρC := rCVal - |u| / 2
  have hρC_le : |ρC| ≤ (K₀ / 2 + A) * |u| ^ (q + 2) := by
    have hpow3 : |u| ^ (3 : ℕ) ≤ |u| ^ (q + 2) := by
      rw [← Real.rpow_natCast |u| 3]
      exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 (by norm_num; linarith only [hq1])
    have hdiff : ρC = (rCVal - (-(K₀ * |u| ^ (q + 2)) - u) / 2) + (-(K₀ * |u| ^ (q + 2))) / 2 := by
      dsimp [ρC]; rw [abs_of_neg hu_neg]; ring
    have hvc_abs : |-(K₀ * |u| ^ (q + 2))| / 2 = (K₀ / 2) * |u| ^ (q + 2) := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hK₀.le (Real.rpow_nonneg hu_pos.le _))]; ring
    rw [hdiff]
    have h1 := mul_le_mul_of_nonneg_left hpow3 hA.le
    have h2 : |-(K₀ * |u| ^ (q + 2)) / 2| = (K₀ / 2) * |u| ^ (q + 2) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hvc_abs]
    have htr := abs_add_le (rCVal - (-(K₀ * |u| ^ (q + 2)) - u) / 2) (-(K₀ * |u| ^ (q + 2)) / 2)
    linarith only [htr, hrC_err, h1, h2]
  have hB_eq : B_err = -e1 * |u| ^ (1 - α) * (ξ - 1) - (|Λ| / 2) * γCVal * (ρ * ξ - ρC) := by
    have hr_sub : rVal * ξ - rCVal = (|u| / 2) * (ξ - 1) + (ρ * ξ - ρC) := by dsimp [ρ, ρC]; ring
    have hpow : |u| ^ (-α) * |u| = |u| ^ (1 - α) := by
      nth_rw 2 [← Real.rpow_one |u|]
      rw [← Real.rpow_add hu_pos]; congr 1; ring
    have hmul : (|Λ| / 2) * γCVal * ((|u| / 2) * (ξ - 1)) = (1 + e1) * |u| ^ (1 - α) * (ξ - 1) := by
      rw [hγC_eq, show 2 * |u| ^ (-α) * (1 + e1) * (|u| / 2 * (ξ - 1)) =
        (1 + e1) * (|u| ^ (-α) * |u|) * (ξ - 1) by ring, hpow]
    dsimp [B_err]; rw [hr_sub, mul_add, hmul]; ring
  have hξm1_le : |ξ - 1| ≤ ξ + 1 := abs_le.mpr ⟨by linarith only [hξ_pos], by linarith only [hξ_pos]⟩
  have hρdiff_le : |ρ * ξ - ρC| ≤ C_rho * (ξ + 1) * |u| ^ (q + 2) := by
    have h1 : |ρ| ≤ C_rho * |u| ^ (q + 2) :=
      hr_err.trans (mul_le_mul_of_nonneg_right (le_max_left CP _) (by positivity))
    have h2 : |ρC| ≤ C_rho * |u| ^ (q + 2) :=
      hρC_le.trans (mul_le_mul_of_nonneg_right (le_max_right CP _) (by positivity))
    calc
      |ρ * ξ - ρC| ≤ |ρ| * ξ + |ρC| := by
          simpa [abs_mul, abs_of_pos hξ_pos] using abs_sub (ρ * ξ) ρC
      _ ≤ C_rho * |u| ^ (q + 2) * ξ + C_rho * |u| ^ (q + 2) := by gcongr
      _ = C_rho * (ξ + 1) * |u| ^ (q + 2) := by ring
  have ht1 : |-e1 * |u| ^ (1 - α) * (ξ - 1)| ≤ 2 * A * ((ξ + 1) * |u| ^ (3 - 2 * α)) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    have hpow : |u| ^ (2 - α) * |u| ^ (1 - α) = |u| ^ (3 - 2 * α) := by
      rw [← Real.rpow_add hu_pos]; congr 1; ring
    have h1 : |e1| * |u| ^ (1 - α) * |ξ - 1| ≤ (2 * A * |u| ^ (2 - α)) * |u| ^ (1 - α) * (ξ + 1) := by gcongr
    exact h1.trans_eq (by rw [← hpow]; ring)
  have ht2 : |(|Λ| / 2) * γCVal * (ρ * ξ - ρC)| ≤
      (|Λ| / 2 * C_rho) * ((ξ + 1) * (|γCVal| * |u| ^ (q + 2))) := by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hL (by norm_num))]
    exact (mul_le_mul_of_nonneg_left hρdiff_le (by positivity)).trans_eq (by ring)
  have hB1 : |B_err| ≤ C_B1 * ((ξ + 1) * (|γCVal| * |u| ^ (q + 2) + |u| ^ (3 - 2 * α))) := by
    rw [hB_eq]
    refine (abs_sub _ _).trans ((add_le_add ht1 ht2).trans ?_)
    have hcb : 2 * A * ((ξ + 1) * |u| ^ (3 - 2 * α)) +
          (|Λ| / 2 * C_rho) * ((ξ + 1) * (|γCVal| * |u| ^ (q + 2))) ≤
        C_B1 * ((ξ + 1) * |u| ^ (3 - 2 * α)) +
          C_B1 * ((ξ + 1) * (|γCVal| * |u| ^ (q + 2))) := by
      gcongr; exacts [le_max_left _ _, le_max_right _ _]
    linarith only [hcb]
  have hξp1_le : ξ + 1 ≤ C_xi * |u| ^ (α - 2) := by
    have hW : (|v| ^ q * |u| ^ (-q) + |u| ^ 2)⁻¹ ≤ |u| ^ (-2 : ℝ) := by
      simpa [Real.rpow_neg hu_pos.le] using
        inv_anti₀ (sq_pos_of_pos hu_pos) (le_add_of_nonneg_left (by positivity : 0 ≤ |v| ^ q * |u| ^ (-q)))
    have hξ_hi : ξ ≤ (CP * |Λ| / 2) * |u| ^ (α - 2) := by
      have hdiv := div_le_div₀ (by positivity) (hγ_hi.trans (mul_le_mul_of_nonneg_left hW hCP.le))
        (by positivity) hγC_lo
      have hpow : |u| ^ (-2 : ℝ) / |u| ^ (-α) = |u| ^ (α - 2) := by
        rw [← Real.rpow_sub hu_pos]; congr 1; ring
      exact hdiv.trans_eq (by rw [← hpow]; field_simp [hL.ne'])
    have hα2 : α - 2 ≤ 0 := by dsimp [α]; nlinarith only [hq34, hq1]
    have h1_le : 1 ≤ |u| ^ (α - 2) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hα2
    dsimp [C_xi]; linarith only [hξ_hi, h1_le]
  have hB2 : |B_err| ≤ C_B2 * |u| ^ (1 - α) := by
    have h_pow_u : (ξ + 1) * |u| ^ (3 - 2 * α) ≤ C_xi * |u| ^ (1 - α) := by
      have hpow : |u| ^ (α - 2) * |u| ^ (3 - 2 * α) = |u| ^ (1 - α) := by
        rw [← Real.rpow_add hu_pos]; congr 1; ring
      exact (mul_le_mul_of_nonneg_right hξp1_le (Real.rpow_nonneg hu_pos.le _)).trans_eq
        (by rw [mul_assoc, hpow])
    have hγC_hi : (|Λ| / 2) * |γCVal| ≤ 4 * |u| ^ (-α) := by
      rw [abs_of_pos hγC_pos, hγC_eq]
      have : 1 + e1 ≤ 2 := by linarith only [(abs_le.mp he1_half).2]
      nlinarith only [this, Real.rpow_pos_of_pos hu_pos (-α)]
    have h_pow_c : (|Λ| / 2 * C_rho) * ((ξ + 1) * (|γCVal| * |u| ^ (q + 2))) ≤
        4 * C_rho * C_xi * |u| ^ (1 - α) := by
      have h1 : |Λ| / 2 * |γCVal| * (ξ + 1) * |u| ^ (q + 2) ≤
          (4 * |u| ^ (-α)) * (C_xi * |u| ^ (α - 2)) * |u| ^ (q + 2) := by gcongr
      have hpow1 : |u| ^ (-α) * |u| ^ (α - 2) * |u| ^ (q + 2) = |u| ^ q := by
        rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; congr 1; ring
      have hpow2 : |u| ^ q ≤ |u| ^ (1 - α) :=
        Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 (by dsimp [α]; nlinarith only [hq34])
      calc
        (|Λ| / 2 * C_rho) * ((ξ + 1) * (|γCVal| * |u| ^ (q + 2)))
            = C_rho * (|Λ| / 2 * |γCVal| * (ξ + 1) * |u| ^ (q + 2)) := by ring
        _ ≤ C_rho * ((4 * |u| ^ (-α)) * (C_xi * |u| ^ (α - 2)) * |u| ^ (q + 2)) :=
            mul_le_mul_of_nonneg_left h1 (by dsimp [C_rho]; positivity)
        _ = 4 * C_rho * C_xi * |u| ^ q := by rw [← hpow1]; ring
        _ ≤ 4 * C_rho * C_xi * |u| ^ (1 - α) :=
            mul_le_mul_of_nonneg_left hpow2 (by dsimp [C_rho, C_xi]; positivity)
    have ht1' := ht1.trans (mul_le_mul_of_nonneg_left h_pow_u (by positivity))
    have ht2' := ht2.trans h_pow_c
    rw [hB_eq]
    exact (abs_sub _ _).trans ((add_le_add ht1' ht2').trans_eq (by dsimp [C_B2]; ring))
  refine ⟨hA1, hB1, ?_⟩
  linarith only [hA2, hB2]

/-- Integral remainder bound `|C_err| ≤ C_C * ∫ (γ ∂_v r + |∂_u φ ∂_v φ|)` on vertical slices. -/
lemma riiXi_integral_error_bound {c Λ uIn uTilde vTilde : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hSub : regionIIBootXi c Λ uIn uTilde vTilde ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hdvr_pos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde, 0 < partialV D r p) :
    let E := regionIIBootXi c Λ uIn uTilde vTilde
    let γ := Model2.renormLapse D Ω2 r
    let C_C := max (|Λ| / 2) 1
    ∀ p ∈ E,
      |∫ v' in vCurve c Λ p.1..p.2,
        ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
          partialU D φ (p.1, v') * partialV D φ (p.1, v'))| ≤
        C_C * ∫ v' in vCurve c Λ p.1..p.2,
          (γ (p.1, v') * partialV D r (p.1, v') +
            |partialU D φ (p.1, v') * partialV D φ (p.1, v')|) ∧
      0 ≤ ∫ v' in vCurve c Λ p.1..p.2,
          (γ (p.1, v') * partialV D r (p.1, v') +
            |partialU D φ (p.1, v') * partialV D φ (p.1, v')|) := by
  intro E γ C_C p hp
  have hvc_le : vCurve c Λ p.1 ≤ p.2 := by
    change -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (1 + alphaC c / c ^ 2)) ≤ p.2
    exact hp.1.2.2.1
  have hu_le_uC : p.1 ≤ uCurve c Λ p.2 :=
    (xi_vCurve_le_iff_le_uCurve hc hΛ hp.1.2.1 hp.1.2.2.2).1 hvc_le
  have hseg : ∀ v' ∈ Icc (vCurve c Λ p.1) p.2, (p.1, v') ∈ E := fun v' hv' =>
    mem_regionIIBootXi_of_segment hc hΛ hTilde.2.2.2 hp ⟨le_rfl, hu_le_uC⟩ hv'
  have hrv_cont : ContinuousOn (fun v' => partialV D r (p.1, v')) (Icc (vCurve c Λ p.1) p.2) :=
    (DoubleNull.contDiffOn_partialV (n := 2) hSol.2.2.2.1 hSol.2.1).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun v' hv' => hSub (hseg v' hv'))
  have hγ_cont : ContinuousOn (fun v' => γ (p.1, v')) (Icc (vCurve c Λ p.1) p.2) :=
    ((hSol.2.2.1.continuousOn).comp (continuousOn_const.prodMk continuousOn_id)
      (fun v' hv' => hSub (hseg v' hv'))).div hrv_cont (fun v' hv' => (hdvr_pos _ (hseg v' hv')).ne')
  have hφ_cont : ContinuousOn (fun v' => partialU D φ (p.1, v') * partialV D φ (p.1, v'))
      (Icc (vCurve c Λ p.1) p.2) :=
    ((DoubleNull.contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mul
      (DoubleNull.contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn).comp
      (continuousOn_const.prodMk continuousOn_id) (fun v' hv' => hSub (hseg v' hv'))
  have hint1 : IntervalIntegrable (fun v' => |(Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
      partialU D φ (p.1, v') * partialV D φ (p.1, v')|) volume (vCurve c Λ p.1) p.2 :=
    ((((continuousOn_const (c := Λ / 2)).mul hγ_cont).mul hrv_cont).sub hφ_cont).abs.intervalIntegrable_of_Icc
      (μ := volume) hvc_le
  have hint2 : IntervalIntegrable (fun v' => C_C * (γ (p.1, v') * partialV D r (p.1, v') +
      |partialU D φ (p.1, v') * partialV D φ (p.1, v')|)) volume (vCurve c Λ p.1) p.2 :=
    ((continuousOn_const (c := C_C)).mul ((hγ_cont.mul hrv_cont).add hφ_cont.abs)).intervalIntegrable_of_Icc
      (μ := volume) hvc_le
  have hmono := intervalIntegral.integral_mono_on hvc_le hint1 hint2 (fun v' hv' => by
    have hγ0 : 0 ≤ γ (p.1, v') := (div_pos (hSol.2.2.2.2.2.1 _ (hSub (hseg v' hv')))
      (hdvr_pos _ (hseg v' hv'))).le
    have hrv0 : 0 ≤ partialV D r (p.1, v') := (hdvr_pos _ (hseg v' hv')).le
    have h1 : |(Λ / 2) * γ (p.1, v') * partialV D r (p.1, v')| =
        (|Λ| / 2) * (γ (p.1, v') * partialV D r (p.1, v')) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hγ0, abs_of_nonneg hrv0]; ring
    calc
      |(Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
          partialU D φ (p.1, v') * partialV D φ (p.1, v')|
          ≤ (|Λ| / 2) * (γ (p.1, v') * partialV D r (p.1, v')) +
              |partialU D φ (p.1, v') * partialV D φ (p.1, v')| := by
            rw [← h1]; exact abs_sub _ _
      _ ≤ C_C * (γ (p.1, v') * partialV D r (p.1, v')) +
            C_C * |partialU D φ (p.1, v') * partialV D φ (p.1, v')| :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left (|Λ| / 2) 1) (mul_nonneg hγ0 hrv0))
            (le_mul_of_one_le_left (abs_nonneg _) (le_max_right (|Λ| / 2) 1))
      _ = C_C * (γ (p.1, v') * partialV D r (p.1, v') +
            |partialU D φ (p.1, v') * partialV D φ (p.1, v')|) := by ring)
  rw [intervalIntegral.integral_const_mul] at hmono
  refine ⟨(intervalIntegral.abs_integral_le_integral_abs hvc_le).trans hmono, ?_⟩
  apply intervalIntegral.integral_nonneg hvc_le
  intro v' hv'
  have hγ0 : 0 ≤ γ (p.1, v') := (div_pos (hSol.2.2.2.2.2.1 _ (hSub (hseg v' hv')))
    (hdvr_pos _ (hseg v' hv'))).le
  exact add_nonneg (mul_nonneg hγ0 (hdvr_pos _ (hseg v' hv')).le) (abs_nonneg _)

/-- Graph node `RII-XI` ( L.111–155; main-2026-12-04.tex L.1559–1581),
conditional on `P:main-proposition-region-ii#preliminary-bounds-II` (`hPrelimII`):
for `|u_in|` sufficiently small in terms of `n, |Λ|, A, UP, CP`, on `E = regionIIBootXi c Λ uIn uTilde vTilde`
(with `ũ < u_𝒞(ṽ)`), the exact `ξ`-equations (4.1)–(4.2) and `I`-bounds (L.1579 and (4.4)) hold
with `C_I` independent of `(ũ, ṽ)` and the sign of `c`, together with the horizontal slice
derivative needed by Remark 4.2. -/
theorem riiXi_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A)
    (hPrelimII : ∃ UP > 0, ∃ CP > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-UP) 0,
      ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn → regionIIBootXi c Λ uIn uTilde vTilde ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        CP⁻¹ * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ≤ Ω2 p / partialV D r p ∧
        Ω2 p / partialV D r p ≤ CP * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        CP⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ≤ partialV D r p ∧
        partialV D r p ≤ CP * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ∧
        CP⁻¹ * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ≤ Ω2 p ∧
        Ω2 p ≤ CP * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ∧
        |r p - -p.1 / 2| ≤ CP * |p.1| ^ (c ^ 2 + 2) ∧ |partialU D r p + 1 / 2| ≤ CP * |p.1| ^ 2) :
    ∃ U > 0, ∃ CI > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn → uTilde < uCurve c Λ vTilde →
      regionIIBootXi c Λ uIn uTilde vTilde ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let E := regionIIBootXi c Λ uIn uTilde vTilde; let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r; let θ := Model2.renormDvPhi D r φ
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u); let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU E (fun p => Real.log (ξ p)) q
      (∀ p ∈ E,
        partialV E (fun q => Real.log (ξ q)) p = θ p ^ 2 * partialV D r p ∧
        partialU D (fun q => θ q ^ 2 * partialV D r q) p =
          -(Λ / 2) * r p * γC p.1 * ξ p * (θ p ^ 2 * partialV D r p) - partialU D φ p * partialV D φ p ∧
        partialU E (fun q => Real.log (ξ q)) p =
          -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
              (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
            (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
            ∫ v' in vCurve c Λ p.1..p.2,
              ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') - partialU D φ (p.1, v') * partialV D φ (p.1, v')) ∧
        partialU E ξ p = |p.1|⁻¹ * ξ p * ((ξ p - 1) * |p.1| ^ (2 - α) - c ^ 2 - α - |p.1| * I p) ∧
        |I p| ≤ CI * (
          |Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)| * |p.1| ^ (2 - α) * |vCurve c Λ p.1|⁻¹ +
            (ξ p + 1) * (|γC p.1| * |p.1| ^ (c ^ 2 + 2) + |p.1| ^ (3 - 2 * α)) +
            ∫ v' in vCurve c Λ p.1..p.2, (γ (p.1, v') * partialV D r (p.1, v') +
              |partialU D φ (p.1, v') * partialV D φ (p.1, v')|)) ∧
        |I p| ≤ CI * (|p.1| ^ (1 - α) + ∫ v' in vCurve c Λ p.1..p.2,
          (γ (p.1, v') * partialV D r (p.1, v') + |partialU D φ (p.1, v') * partialV D φ (p.1, v')|))) ∧
      (∀ p ∈ E, HasDerivWithinAt (fun t => ξ (t, p.2)) (partialU E ξ p) (Icc uTilde (uCurve c Λ p.2)) p.1) := by
  obtain ⟨UP, hUP, CP, hCP, hP⟩ := hPrelimII
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let α₀ : ℝ := q * (q + 1)
  let β₀ : ℝ := 2 - α₀
  let K₀ : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hq34 : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have hβ₀ : 0 < β₀ := by
    dsimp [β₀, α₀]; nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < q + 2 by positivity)]
  let U₁ : ℝ := (1 / (4 * CP)) ^ (1 / (q + 1))
  let U₂ : ℝ := (1 / (4 * A)) ^ (1 / β₀)
  let U := min UP (min 1 (min U₁ U₂))
  have hU₁ : 0 < U₁ := Real.rpow_pos_of_pos (by positivity) _
  have hU₂ : 0 < U₂ := Real.rpow_pos_of_pos (by positivity) _
  have hU : 0 < U := lt_min hUP (lt_min one_pos (lt_min hU₁ hU₂))
  let C_rho := max CP (K₀ / 2 + A)
  let C_B1 := max (2 * A) ((|Λ| / 2) * C_rho)
  let C_xi := CP * |Λ| / 2 + 1
  let C_B2 := 2 * A * C_xi + 4 * C_rho * C_xi
  let C_A2 := A * (q + 2)
  let CI := max (max A C_B1) (max (C_A2 + C_B2) (max (|Λ| / 2) 1))
  refine ⟨U, hU, CI, lt_max_of_lt_left (lt_max_of_lt_left hA), ?_⟩
  intro c hc uIn huIn D Ω2 r φ uTilde vTilde hTilde hlt hSub hSol hData hBoot
  have hc0 : 0 < c ^ 2 := hc ▸ hq0
  have hcn : c ≠ 0 := by intro h; simp [h] at hc0
  have hK_eq : Riid288.curveK c Λ = K₀ := by unfold Riid288.curveK zC K₀; rw [hc]
  have huInP : uIn ∈ Ico (-UP) 0 :=
    ⟨by linarith only [huIn.1, min_le_left UP (min 1 (min U₁ U₂))], huIn.2⟩
  have hBounds := hP c hc uIn huInP D Ω2 r φ uTilde vTilde hTilde hSub hSol hData hBoot
  let E := regionIIBootXi c Λ uIn uTilde vTilde
  have hu_le1 : ∀ p ∈ E, |p.1| ≤ 1 := by
    intro p hp; rw [abs_of_neg hp.1.2.1]
    linarith only [hp.1.1, huIn.1, (min_le_right UP _).trans (min_le_left 1 (min U₁ U₂))]
  have hdvr_pos : ∀ p ∈ E, 0 < partialV D r p := fun p hp =>
    lt_of_lt_of_le (by positivity : 0 < CP⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)))
      (hBounds p hp).2.2.1
  have hr_pos : ∀ p ∈ E, 0 < r p := by
    intro p hp
    have hu_pos : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
    have hU₁_le : |p.1| ≤ U₁ := by
      rw [abs_of_neg hp.1.2.1]
      linarith only [hp.1.1, huIn.1, (min_le_right UP _).trans ((min_le_right 1 _).trans (min_le_left U₁ U₂))]
    have hp1 := Real.rpow_le_rpow (abs_nonneg p.1) hU₁_le (by positivity : 0 ≤ q + 1)
    have heq : U₁ ^ (q + 1) = 1 / (4 * CP) := by
      dsimp [U₁]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : q + 1 ≠ 0), Real.rpow_one]
    have hpow : CP * |p.1| ^ (q + 1) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (hp1.trans_eq heq) hCP.le).trans_eq (by field_simp [hCP.ne'])
    have hpow2 : CP * |p.1| ^ (c ^ 2 + 2) ≤ (1 / 4) * |p.1| := by
      rw [hc, show q + 2 = (q + 1) + 1 by ring, Real.rpow_add hu_pos, Real.rpow_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow hu_pos.le
    have h_abs : |p.1| = -p.1 := abs_of_neg hp.1.2.1
    linarith only [(abs_le.mp (hBounds p hp).2.2.2.2.2.2.1).1, hpow2, h_abs, hu_pos]
  have hEq := riiXi_exact_equations hcn hΛ hTilde hlt D Ω2 r φ hSub hSol hr_pos hdvr_pos
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hγp, hγCp, hξp, hdv, hduF, hdu_logξ, hdu_ξ⟩ := hEq p hp
    have hu_neg : p.1 < 0 := hp.1.2.1
    have hu_pos : 0 < |p.1| := abs_pos.mpr hu_neg.ne
    have hu1 : |p.1| ≤ 1 := hu_le1 p hp
    let γ := Model2.renormLapse D Ω2 r
    let θ := Model2.renormDvPhi D r φ
    let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
    let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
    let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
    let α := alphaC c
    let I_val := (ξ p - 1) * |p.1| ^ (1 - α) - (c ^ 2 + α) / |p.1| -
      partialU E (fun q => Real.log (ξ q)) p
    have hODE : partialU E ξ p =
        |p.1|⁻¹ * ξ p * ((ξ p - 1) * |p.1| ^ (2 - α) - c ^ 2 - α - |p.1| * I_val) := by
      rw [hdu_ξ]; dsimp [I_val]
      have hpow : |p.1|⁻¹ * |p.1| ^ (2 - α) = |p.1| ^ (1 - α) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu_pos]; congr 1; ring
      have h1 : |p.1|⁻¹ * |p.1| = 1 := inv_mul_cancel₀ hu_pos.ne'
      calc
        ξ p * partialU E (fun q => Real.log (ξ q)) p
            = ξ p * ((ξ p - 1) * (|p.1|⁻¹ * |p.1| ^ (2 - α)) - (c ^ 2 + α) / |p.1| -
                (|p.1|⁻¹ * |p.1|) * ((ξ p - 1) * |p.1| ^ (1 - α) - (c ^ 2 + α) / |p.1| -
                  partialU E (fun q => Real.log (ξ q)) p)) := by rw [hpow, h1, one_mul]; ring
        _ = _ := by ring
    let k := Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)
    let A_err := k * (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) -
      (c ^ 2 + α) / |p.1|
    let B_err := (ξ p - 1) * |p.1| ^ (1 - α) - (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1)
    let C_err := ∫ v' in vCurve c Λ p.1..p.2,
      ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
        partialU D φ (p.1, v') * partialV D φ (p.1, v'))
    have hI_eq : I_val = A_err + B_err - C_err := by
      dsimp [I_val, A_err, B_err, C_err, k]; rw [hdu_logξ]; ring
    have hpC : (p.1, vCurve c Λ p.1) ∈ curveC c Λ uIn :=
      Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hp.1.1, hp.1.2.1⟩, rfl⟩
    have hDataC := hData (p.1, vCurve c Λ p.1) hpC
    have hA_small : A * |p.1| ^ (2 - q * (q + 1)) ≤ 1 / 4 := by
      have hU₂_le : |p.1| ≤ U₂ := by
        rw [abs_of_neg hu_neg]
        linarith only [hp.1.1, huIn.1, (min_le_right UP _).trans ((min_le_right 1 _).trans (min_le_right U₁ U₂))]
      have hp1 := Real.rpow_le_rpow (abs_nonneg p.1) hU₂_le hβ₀.le
      have heq : U₂ ^ β₀ = 1 / (4 * A) := by
        dsimp [U₂]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left (hp1.trans_eq heq) hA.le).trans_eq (by field_simp [hA.ne'])
    have hk_pos : 0 < k := by
      dsimp [k]; exact mul_pos (mul_pos (Riid288.curveK_pos c hΛ) (by positivity)) (Real.rpow_pos_of_pos hu_pos _)
    have hvc_eq_k : vCurve c Λ p.1 = -(K₀ * |p.1| ^ (q + 2)) := by rw [Riid288.vCurve_eq hc0, hK_eq, hc]
    have hq_eq : q = c ^ 2 := hc.symm
    have hk_val : k * (|-(K₀ * |p.1| ^ (q + 2))|)⁻¹ = (q + 2) * |p.1|⁻¹ := by
      rw [← hvc_eq_k]
      have hK_abs : |vCurve c Λ p.1| = Riid288.curveK c Λ * |p.1| ^ (c ^ 2 + 2) := by
        rw [Riid288.vCurve_eq hc0, abs_neg,
          abs_of_nonneg (mul_nonneg (Riid288.curveK_pos c hΛ).le (Real.rpow_nonneg hu_pos.le _))]
      have hpow : |p.1| ^ (c ^ 2 + 2) = |p.1| ^ (c ^ 2 + 1) * |p.1| := by
        rw [show c ^ 2 + 2 = (c ^ 2 + 1) + 1 by ring, Real.rpow_add hu_pos, Real.rpow_one]
      dsimp [k]; rw [hK_abs, hpow, ← hq_eq]
      field_simp [(Riid288.curveK_pos c hΛ).ne', (Real.rpow_pos_of_pos hu_pos (q + 1)).ne', hu_pos.ne']
    have hk_csq : k * (q / (|-(K₀ * |p.1| ^ (q + 2))|)) = (q + q * (q + 1)) / |p.1| := by
      rw [← hvc_eq_k, hq_eq]
      have h := vCurve_deriv_mul_csq_div hcn hΛ hu_neg
      unfold alphaC at h
      exact h
    have hth_err : |(θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) -
        q / (|-(K₀ * |p.1| ^ (q + 2))|)| ≤
        A * (|p.1| ^ (2 - q * (q + 1)) * (|-(K₀ * |p.1| ^ (q + 2))|) ^ (-1 : ℝ)) := by
      rw [← hvc_eq_k, hq_eq]
      have h1 := hDataC.2.2.2.1
      change |(θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) -
        c ^ 2 / (|vCurve c Λ p.1|)| ≤ A * (|p.1| ^ (2 - alphaC c) * (|vCurve c Λ p.1|) ^ (-1 : ℝ)) at h1
      simpa only [alphaC] using h1
    have hlog_err : |Real.log (γC p.1 / (4 * |Λ|⁻¹ * |p.1| ^ (-(q * (q + 1)))))| ≤
        A * |p.1| ^ (2 - q * (q + 1)) := by
      have h4p : 0 < 4 * |Λ|⁻¹ * |p.1| ^ (-α) := by positivity
      have h1 : |Real.log (γC p.1 / (4 * |Λ|⁻¹ * |p.1| ^ (-α)))| ≤ A * |p.1| ^ (2 - α) := by
        rw [Real.log_div hγCp.ne' h4p.ne', ← curveC_log_gamma_exact hc0 hΛ hu_neg]
        exact hDataC.2.2.2.2.2.2.2
      simpa only [α, alphaC, ← hq_eq] using h1
    have hr_err : |r p - |p.1| / 2| ≤ CP * |p.1| ^ (q + 2) := by
      have h1 := (hBounds p hp).2.2.2.2.2.2.1; rwa [← abs_of_neg hu_neg, ← hq_eq] at h1
    have hrC_err : |rC p.1 - (-(K₀ * |p.1| ^ (q + 2)) - p.1) / 2| ≤ A * |p.1| ^ (3 : ℕ) := by
      rw [← hvc_eq_k]; exact hDataC.2.2.2.2.1
    have hγ_hi : γ p ≤ CP * (|p.2| ^ q * |p.1| ^ (-q) + |p.1| ^ 2)⁻¹ := by
      have h1 := (hBounds p hp).2.1; rwa [← hq_eq] at h1
    obtain ⟨hA1_raw, hB1_raw, hAB_raw⟩ := riiXi_point_bounds hq34 hq1 hA hCP hK₀ hL hu_neg hu1 hk_pos
      hγp hγCp hA_small hk_val hk_csq hth_err hlog_err hr_err hrC_err hγ_hi
    have hα_c : α = q * (q + 1) := by dsimp [α, alphaC]; rw [← hq_eq]
    have hA1 : |A_err| ≤ A * (|k| * |p.1| ^ (2 - α) * |vCurve c Λ p.1|⁻¹) := by
      dsimp [A_err]; rw [hα_c, ← hq_eq]; conv_rhs => rw [hvc_eq_k]
      exact hA1_raw
    have hB1 : |B_err| ≤ C_B1 * ((ξ p + 1) * (|γC p.1| * |p.1| ^ (c ^ 2 + 2) + |p.1| ^ (3 - 2 * α))) := by
      dsimp [B_err, C_B1, C_rho]; rw [hα_c, ← hq_eq]; exact hB1_raw
    have hAB : |A_err| + |B_err| ≤ (C_A2 + C_B2) * |p.1| ^ (1 - α) := by
      dsimp [A_err, B_err, C_A2, C_B2, C_xi, C_rho]; rw [hα_c, ← hq_eq]; exact hAB_raw
    obtain ⟨hC_bound, hC_nonneg⟩ := riiXi_integral_error_bound hcn hΛ hTilde D Ω2 r φ hSub hSol hdvr_pos p hp
    have hA_CI : A ≤ CI := (le_max_left A C_B1).trans (le_max_left _ _)
    have hB1_CI : C_B1 ≤ CI := (le_max_right A C_B1).trans (le_max_left _ _)
    have hAB_CI : C_A2 + C_B2 ≤ CI := (le_max_left (C_A2 + C_B2) _).trans (le_max_right _ _)
    have hC_CI : max (|Λ| / 2) 1 ≤ CI := (le_max_right (C_A2 + C_B2) _).trans (le_max_right _ _)
    have hC_le := hC_bound.trans (mul_le_mul_of_nonneg_right hC_CI hC_nonneg)
    have hA_le := hA1.trans (mul_le_mul_of_nonneg_right hA_CI (by positivity))
    have hB_le := hB1.trans (mul_le_mul_of_nonneg_right hB1_CI
      (mul_nonneg (by linarith only [hξp]) (by positivity)))
    have hAB_le := hAB.trans (mul_le_mul_of_nonneg_right hAB_CI (Real.rpow_nonneg hu_pos.le _))
    refine ⟨hdv, hduF, hdu_logξ, hODE, ?_, ?_⟩
    · change |I_val| ≤ _
      rw [hI_eq]; linarith only [abs_sub (A_err + B_err) C_err, abs_add_le A_err B_err, hA_le, hB_le, hC_le]
    · change |I_val| ≤ _
      rw [hI_eq]; linarith only [abs_sub (A_err + B_err) C_err, abs_add_le A_err B_err, hAB_le, hC_le]
  · intro p hp
    obtain ⟨_, _, _, _, _, _, _, hξ_cd⟩ := regionIIBootXi_xi_contDiffOn hcn hΛ hTilde D Ω2 r φ hSub hSol hdvr_pos
    have hmaps : MapsTo (fun t : ℝ => (t, p.2)) (Icc uTilde (uCurve c Λ p.2)) E := by
      intro t ht
      have huC_p2_neg : uCurve c Λ p.2 < 0 := xi_uCurve_neg_of_neg hcn hΛ hp.1.2.2.2
      have ht_neg : t < 0 := lt_of_le_of_lt ht.2 huC_p2_neg
      have hvc_le : -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |t| ^ (1 + alphaC c / c ^ 2)) ≤ p.2 := by
        change vCurve c Λ t ≤ p.2
        exact (xi_vCurve_le_iff_le_uCurve hcn hΛ ht_neg hp.1.2.2.2).2 ht.2
      have huC_le : uCurve c Λ p.2 ≤ uCurve c Λ vTilde :=
        (xi_vCurve_le_iff_le_uCurve hcn hΛ huC_p2_neg hTilde.2.2.2).1
          (by rw [Riid288.vCurve_uCurve hc0 hΛ hp.1.2.2.2]; exact hp.2.2.2)
      exact ⟨⟨le_trans hTilde.1 ht.1, ht_neg, hvc_le, hp.1.2.2.2⟩, ht.1, le_trans ht.2 huC_le, hp.2.2.2⟩
    have hline : HasDerivWithinAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), 0) (Icc uTilde (uCurve c Λ p.2)) p.1 :=
      (hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const p.1 _ p.2)
    simpa [partialU, Function.comp_def] using
      ((hξ_cd.differentiableOn (by norm_num)) p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.1 hline hmaps

/-- Graph node `RII-XI` ( L.111–155; main-2026-12-04.tex L.1559–1581),
unconditional via `CriticalCollapse.Rii283.preliminaryBoundsII_bootstrapInput`. -/
theorem riiXi (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ CI > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn → uTilde < uCurve c Λ vTilde →
      regionIIBootXi c Λ uIn uTilde vTilde ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let E := regionIIBootXi c Λ uIn uTilde vTilde; let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r; let θ := Model2.renormDvPhi D r φ
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u); let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU E (fun p => Real.log (ξ p)) q
      (∀ p ∈ E,
        partialV E (fun q => Real.log (ξ q)) p = θ p ^ 2 * partialV D r p ∧
        partialU D (fun q => θ q ^ 2 * partialV D r q) p =
          -(Λ / 2) * r p * γC p.1 * ξ p * (θ p ^ 2 * partialV D r p) - partialU D φ p * partialV D φ p ∧
        partialU E (fun q => Real.log (ξ q)) p =
          -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
              (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
            (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
            ∫ v' in vCurve c Λ p.1..p.2,
              ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') - partialU D φ (p.1, v') * partialV D φ (p.1, v')) ∧
        partialU E ξ p = |p.1|⁻¹ * ξ p * ((ξ p - 1) * |p.1| ^ (2 - α) - c ^ 2 - α - |p.1| * I p) ∧
        |I p| ≤ CI * (
          |Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)| * |p.1| ^ (2 - α) * |vCurve c Λ p.1|⁻¹ +
            (ξ p + 1) * (|γC p.1| * |p.1| ^ (c ^ 2 + 2) + |p.1| ^ (3 - 2 * α)) +
            ∫ v' in vCurve c Λ p.1..p.2, (γ (p.1, v') * partialV D r (p.1, v') +
              |partialU D φ (p.1, v') * partialV D φ (p.1, v')|)) ∧
        |I p| ≤ CI * (|p.1| ^ (1 - α) + ∫ v' in vCurve c Λ p.1..p.2,
          (γ (p.1, v') * partialV D r (p.1, v') + |partialU D φ (p.1, v') * partialV D φ (p.1, v')|))) ∧
      (∀ p ∈ E, HasDerivWithinAt (fun t => ξ (t, p.2)) (partialU E ξ p) (Icc uTilde (uCurve c Λ p.2)) p.1) := by
  obtain ⟨UP, hUP, CP, hCP, hP⟩ := Rii283.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  refine riiXi_of_inputs n hn Λ hΛ A hA ⟨UP, hUP, CP, hCP, ?_⟩
  intro c hc uIn huIn D Ω2 r φ uTilde vTilde hTilde hSub hSol hData hBoot p hp
  have hEq : Rii283.regionIIUVRect c Λ uIn uTilde vTilde = regionIIBootXi c Λ uIn uTilde vTilde :=
    Rii283.regionIIUVRect_eq_sourceSet c Λ uIn uTilde vTilde
  rw [← hEq] at hSub hBoot hp
  exact hP c hc uIn huIn D Ω2 r φ uTilde vTilde hTilde hSub hSol hData hBoot p hp

end CriticalCollapse.Riixi300
