module

public import CriticalCollapse.Proofs.MiscBGB.CommonRegionIBounds
public import CriticalCollapse.Proofs.MiscBGB.CommonRegionIIBounds
public import CriticalCollapse.Proofs.MiscBGB.FirstStripCurveTrace
public import CriticalCollapse.Proofs.MiscBGB.FirstStripCurveSize
public import CriticalCollapse.Proofs.MiscBGB.SourceSplit

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Ri211 Gt36 NCData

/-- IIF-BG common-coefficient support (II-F-CLOSE section 2.1):
enlarging the coefficient preserves all six background rows, including
the exact lapse identity and the fixed radius normalization. -/
theorem firstStrip_background_rows_enlarge {n : ℕ} {a C C' U V r ru O rv g pu pv : ℝ}
    (hC : C ≤ C')
    (h : |U|/3 ≤ r ∧ r ≤ |U| ∧ |ru| ≤ 1 ∧
      O = g*rv ∧ O ≤ C * |U|^a ∧
      rv ≤ C * (|U|^(a+2)+|V|^(2*(n:ℝ)-1)) ∧
      g ≤ C * |U|^a/(|U|^(a+2)+|V|^(2*(n:ℝ)-1)) ∧
      |pu| ≤ C * |U|^(-1:ℝ) ∧
      |pv| ≤ C * (|V|^((n:ℝ)-1)*|U|^(-1/2:ℝ)+|U|^(a+1))) :
    |U|/3 ≤ r ∧ r ≤ |U| ∧ |ru| ≤ 1 ∧
      O = g*rv ∧ O ≤ C' * |U|^a ∧
      rv ≤ C' * (|U|^(a+2)+|V|^(2*(n:ℝ)-1)) ∧
      g ≤ C' * |U|^a/(|U|^(a+2)+|V|^(2*(n:ℝ)-1)) ∧
      |pu| ≤ C' * |U|^(-1:ℝ) ∧
      |pv| ≤ C' * (|V|^((n:ℝ)-1)*|U|^(-1/2:ℝ)+|U|^(a+1)) := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_,?_,?_,?_,?_⟩
  · exact h.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · exact h.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · exact h.2.2.2.2.2.2.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))
  · exact h.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · exact h.2.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hC (by positivity))

/-- Graph node IIF-BG (II-F-CLOSE section 2.1 S1-S7): the actual
selected background obeys all seven source rows on the first strip,
including its raw C-epsilon scalar trace. Complete U9 and physical
Region II conclusions, source splitting, width and all derivative
restrictions are instantiated internally. A single coefficient and both
cutoffs precede epsilon, the cone and every point. This stronger
background-only statement needs no epsilon bootstrap estimate and holds
throughout the stated small epsilon range. -/
theorem iifBg {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ E > 0, E ≤ 1/16 ∧ ∃ C > 0, ∀ eps uIn : ℝ,
      0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 →
      let D := B0.toUV n '' B0.b0D uIn
      let O := bgCommonLapse hn hΛ uIn
      let r := bgCommonRadius hn hΛ uIn
      let phi := bgCommonScalar hn hΛ uIn
      let g := bondiGamma D O r
      (∀ u v : ℝ, u ∈ Icc uIn (Elem.uEps eps) →
        vCurveEps (b0c n) Λ eps u ≤ v →
        v ≤ vCurveEps (b0c n) Λ eps (Elem.uEps eps) →
        let p : ℝ × ℝ := (u,B0.b0Vchart n v)
        |u|/3 ≤ r p ∧ r p ≤ |u| ∧ |partialU D r p| ≤ 1 ∧
        O p = g p * partialV D r p ∧ O p ≤ C * |u|^(b0c n^2) ∧
        partialV D r p ≤ C * (|u|^(b0c n^2+2)+|p.2|^(2*(n:ℝ)-1)) ∧
        g p ≤ C * |u|^(b0c n^2)/( |u|^(b0c n^2+2)+|p.2|^(2*(n:ℝ)-1)) ∧
        |partialU D phi p| ≤ C * |u|^(-1:ℝ) ∧
        |partialV D phi p| ≤ C *
          (|p.2|^((n:ℝ)-1)*|u|^(-1/2:ℝ)+|u|^(b0c n^2+1))) ∧
      (∀ u ∈ Icc uIn (Elem.uEps eps),
        |partialV (B0.b0D uIn) (bgSourceScalar hn hΛ uIn)
            (u,vCurveEps (b0c n) Λ eps u)| ≤
          C * |u|^(-1/2:ℝ) * |vCurveEps (b0c n) Λ eps u|^(-1/2:ℝ)) := by
  obtain ⟨UI,hUI,hUI1,hUIS,CI,hCI,HI⟩ := bgCommon_regionI_firstStripBounds hn hΛ
  obtain ⟨UII,hUII,_,_,CII,hCII,HII⟩ := bgCommon_regionII_firstStripBounds hn hΛ
  obtain ⟨UT,hUT,_,_,ET,hET,hET16,CT,hCT,HT⟩ := bgSource_epsilonCurve_scalar_bound hn hΛ
  obtain ⟨US,hUS,_,ES,hES,hES16,HS⟩ :=
    iifBg_firstStrip_source_split hn (b0Par_c_sq n hn) hΛ
  obtain ⟨UW,hUW,_,HW⟩ := epsilon_curve_sixth hn (b0Par_c_sq n hn) hΛ
  let U := min UI (min UII (min UT (min US UW)))
  have hU : 0 < U := lt_min hUI (lt_min hUII (lt_min hUT (lt_min hUS hUW)))
  have hUI' : U ≤ UI := min_le_left _ _
  have hUII' : U ≤ UII := (min_le_right _ _).trans (min_le_left _ _)
  have hUT' : U ≤ UT := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUS' : U ≤ US := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hUW' : U ≤ UW := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let E := min ET ES
  have hE : 0 < E := lt_min hET hES
  have hE16 : E ≤ 1/16 := (min_le_left _ _).trans hET16
  let C := CI+CII+CT
  have hC : 0 < C := by dsimp [C]; positivity
  have hCIC : CI ≤ C := by dsimp [C]; linarith only [hCII,hCT]
  have hCIIC : CII ≤ C := by dsimp [C]; linarith only [hCI,hCT]
  have hCTC : CT ≤ C := by dsimp [C]; linarith only [hCI,hCII]
  refine ⟨U,hU,hUI'.trans hUI1,hUI'.trans hUIS,E,hE,hE16,C,hC,?_⟩
  intro eps uIn he heE huIn D O r phi g
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have h16 := heE.trans hE16
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith only [huIn.1,hUI'],huIn.2⟩
  have huII : uIn ∈ Ico (-UII) 0 := ⟨by linarith only [huIn.1,hUII'],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith only [huIn.1,hUT'],huIn.2⟩
  constructor
  · intro u v hu hvlo hvhi p
    have hs := HS eps uIn u v he (heE.trans (min_le_right _ _)) (hcut.trans hUS') hu hvlo hvhi
    rcases hs.1 with hpI | hpII
    · have hp := hs.2 hpI
      have hv0 : v < 0 := (bgSource_regionI_subset hn hΛ uIn hp).2.2
      have hwidth : |v| ≤ |u|/6 := by
        have hh := HW eps uIn u he h16 (hcut.trans hUW') hu
        have hcneg : vCurveEps (b0c n) Λ eps u < 0 := hvlo.trans_lt hv0
        rw [abs_of_neg hcneg] at hh
        rw [abs_of_neg hv0]
        linarith only [hh,hvlo]
      have hb := HI uIn huI (u,v) hp hwidth
      exact firstStrip_background_rows_enlarge hCIC hb
    · have hc : 0 < b0c n^2 := sq_pos_of_pos (b0Par_c_pos n hn)
      have hexp : 1+alphaC (b0c n)/b0c n^2 = b0c n^2+2 := by
        rw [alphaC,mul_div_cancel_left₀ _ hc.ne']
        ring
      have hreg : B0.regionII n Λ uIn = CriticalCollapse.regionII (b0c n) Λ uIn := by
        simp only [B0.regionII,CriticalCollapse.regionII,b0vC,b0K,b0z,zC,hexp,neg_mul]
      have hp : (u,v) ∈ B0.regionII n Λ uIn := by rwa [hreg]
      have hb := HII uIn huII (B0.toUV n (u,v)) ⟨(u,v),hp,rfl⟩
      exact firstStrip_background_rows_enlarge hCIIC hb
  · intro u hu
    have hh := HT eps uIn he (heE.trans (min_le_left _ _)) huT u hu
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCTC (by positivity)) (by positivity))

end CriticalCollapse.MiscBGB
