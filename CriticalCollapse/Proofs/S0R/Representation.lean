module

public import CriticalCollapse.Proofs.S0R.Stability
public import CriticalCollapse.Proofs.S0R.Operators

/-! # GT-CT-S0R: representation of C² functions with zero centre data
Source: L.281–296.
The continuous source is approximated in C⁰. S0 supplies classical solutions for
the approximants, and EPD source stability identifies their limit with `w`.
-/

@[expose] public section
namespace CriticalCollapse.S0R
open Real Set MeasureTheory Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2
  CriticalCollapse.SideS3 CriticalCollapse.Loc4 CriticalCollapse.Loc4b

/-- Graph node GT-CT-S0R (L.285): S0 also identifies the prescribed
centre extension of `L₀ S[h]`, so the full extended source equals `h`. -/
theorem flatL0_sideS {t₀ δ : ℝ} (hδ : 0 < δ) {h : ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (sideTriangle t₀ δ)) :
    EqOn (flatL0 (sideTriangle t₀ δ) (sideS h)) h (sideTriangle t₀ δ) := by
  obtain ⟨hS,hEq,hΓ⟩ := gtCtS0_epd_positiveWidth hδ hh
  have hv : ContDiffOn ℝ 1 (partialV (sideTriangle t₀ δ) (sideS h)) (sideTriangle t₀ δ) :=
    contDiffOn_dirD (e := (0,1)) (uniqueDiffOn_sideTriangle hδ) hS
  have hzV : ∀ t, (0,t) ∈ sideTriangle t₀ δ → partialV (sideTriangle t₀ δ) (sideS h) (0,t)=0 :=
    fun t ht => centre_tangent_zero hδ (hS.differentiableOn two_ne_zero)
      (fun t ht => (hΓ t ht).1) ht
  intro p hp
  by_cases he : p.1=0
  · have ep : p=(0,p.2) := Prod.ext he rfl
    have ht := ep ▸ hp
    have hzVV := centre_tangent_zero hδ (hv.differentiableOn one_ne_zero) hzV ht
    rw [ep]
    simp only [flatL0,ite_true,(hΓ p.2 ht).2.2,hzVV]
    ring
  · simp only [flatL0,ite_eq_right he]
    exact hEq p hp (lt_of_le_of_ne hp.1 (Ne.symm he))

/-- Graph node GT-CT-S0R (L.285–296): EPD(1) uniqueness for two C²
solutions with the same extended source and zero centre data. -/
theorem epd_uniqueness {t₀ δ : ℝ} (hδ : 0 < δ) {w v : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hv : ContDiffOn ℝ 2 v (sideTriangle t₀ δ))
    (hwz : ∀ t, (0,t) ∈ sideTriangle t₀ δ →
      w (0,t)=0 ∧ partialU (sideTriangle t₀ δ) w (0,t)=0)
    (hvz : ∀ t, (0,t) ∈ sideTriangle t₀ δ →
      v (0,t)=0 ∧ partialU (sideTriangle t₀ δ) v (0,t)=0)
    (heq : EqOn (flatL0 (sideTriangle t₀ δ) w) (flatL0 (sideTriangle t₀ δ) v)
      (sideTriangle t₀ δ)) :
    EqOn w v (sideTriangle t₀ δ) := by
  have hU := partialU_sub (uniqueDiffOn_sideTriangle hδ)
    (hw.differentiableOn two_ne_zero) (hv.differentiableOn two_ne_zero)
  dsimp only [EqOn] at hU
  have hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ →
      (w (0,t)-v (0,t))=0 ∧ partialU (sideTriangle t₀ δ) (fun p => w p-v p) (0,t)=0 := by
    intro t ht
    exact ⟨by rw [(hwz t ht).1,(hvz t ht).1,sub_self],by rw [hU ht,(hwz t ht).2,(hvz t ht).2,sub_self]⟩
  have h := epd_homogeneous_zero hδ (hw.sub hv) hz (fun p hp => by
    have hsub := flatL0_sub hδ hw hv hp
    dsimp only at hsub
    rw [hsub,heq hp,sub_self])
  intro p hp
  exact sub_eq_zero.mp (h hp)

/-- Graph node GT-CT-S0R (L.281–296), smooth-source intermediate:
when the extended source happens to be C¹, S0 and EPD uniqueness give
the representation directly. The main theorem below removes this extra regularity. -/
theorem gtCtS0R_of_C1_source {t₀ δ : ℝ} (hδ : 0 < δ) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ →
      w (0,t)=0 ∧ partialU (sideTriangle t₀ δ) w (0,t)=0)
    (hg : ContDiffOn ℝ 1 (flatL0 (sideTriangle t₀ δ) w) (sideTriangle t₀ δ)) :
    EqOn w (sideS (flatL0 (sideTriangle t₀ δ) w)) (sideTriangle t₀ δ) := by
  obtain ⟨hS,_,hΓ⟩ := gtCtS0_epd_positiveWidth hδ hg
  exact epd_uniqueness hδ hw hS hz (fun t ht => ⟨(hΓ t ht).1,(hΓ t ht).2.1⟩)
    (fun p hp => (flatL0_sideS hδ hg hp).symm)

/-- Graph node GT-CT-S0R: every C²
function with zero centre value and zero radial centre derivative equals `S[L₀w]`.
Only continuity of the extended source is used; it follows from C² regularity. -/
theorem gtCtS0R_representation_positiveWidth {t₀ δ : ℝ} (hδ : 0 < δ) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ →
      w (0,t)=0 ∧ partialU (sideTriangle t₀ δ) w (0,t)=0) :
    EqOn w (sideS (flatL0 (sideTriangle t₀ δ) w)) (sideTriangle t₀ δ) := by
  let D := sideTriangle t₀ δ
  let g := flatL0 D w
  have hg : ContinuousOn g D := continuousOn_flatL0 hδ hw (fun t ht => (hz t ht).2)
  intro p hp
  by_contra hne
  have hA : 0 < |w p-sideS g p| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := |w p-sideS g p|/(p.1^2+1)
  have hε : 0 < ε := div_pos hA (by positivity)
  obtain ⟨h,hh,he⟩ := smooth_source_approx hδ.le hε hg
  obtain ⟨hS,_,hΓ⟩ := gtCtS0_epd_positiveWidth hδ hh
  have hU := partialU_sub (uniqueDiffOn_sideTriangle hδ)
    (hw.differentiableOn two_ne_zero) (hS.differentiableOn two_ne_zero)
  dsimp only [EqOn] at hU
  have hresz : ∀ t, (0,t) ∈ D →
      (w (0,t)-sideS h (0,t))=0 ∧ partialU D (fun q => w q-sideS h q) (0,t)=0 := by
    intro t ht
    exact ⟨by rw [(hz t ht).1,(hΓ t ht).1,sub_self],
      by rw [hU ht,(hz t ht).2,(hΓ t ht).2.1,sub_self]⟩
  have hres : ∀ q ∈ D, |flatL0 D (fun q => w q-sideS h q) q| ≤ ε := by
    intro q hq
    have hsub := flatL0_sub hδ hw hS hq
    dsimp only at hsub
    rw [hsub,flatL0_sideS hδ hh hq]
    exact (abs_sub_comm _ _).le.trans (he q hq)
  have hW := (epd_source_stability hδ hε.le (hw.sub hS) hresz hres).2.2 p hp
  have hT := sideS_sub_bound hh.continuousOn hg he hp
  have htriangle : |w p-sideS g p| ≤ |w p-sideS h p|+|sideS h p-sideS g p| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (w p-sideS h p) (sideS h p-sideS g p)
  have hεeq : ε*(p.1^2+1)=|w p-sideS g p| := by
    dsimp [ε]
    exact div_mul_cancel₀ _ (by positivity)
  nlinarith [sq_nonneg p.1]

/-- Graph node GT-CT-S0R (L.281–296): the representation on every closed
sideways triangle. Nonpositive widths reduce to the centre or the empty set. -/
theorem gtCtS0R_representation {t₀ δ : ℝ} {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ →
      w (0,t)=0 ∧ partialU (sideTriangle t₀ δ) w (0,t)=0) :
    EqOn w (sideS (flatL0 (sideTriangle t₀ δ) w)) (sideTriangle t₀ δ) := by
  by_cases hδ : 0 < δ
  · exact gtCtS0R_representation_positiveWidth hδ hw hz
  · intro p hp
    have hρ : p.1=0 := by linarith [hp.1,hp.2.1]
    have ep : p=(0,p.2) := Prod.ext hρ rfl
    rw [ep,(hz p.2 (ep ▸ hp)).1]
    simp [sideS]

end CriticalCollapse.S0R
