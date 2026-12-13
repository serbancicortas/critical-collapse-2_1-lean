module

public import CriticalCollapse.Proofs.MiscBGB.ActualRegionI

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Elem Ri211 GarfExact

/-- IIF-BG source radius refinement (II-F-CLOSE section 2.1 S1): the
complete U9 source supplies the cubic radius error and quadratic u-error
for the actual background. Constants precede the cone and point. -/
theorem bgSource_regionI_radius_errors {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      let D := regionK (b0c n ^ 2)
        ((4 : ℝ) ^ (zC (b0c n)-1) * |Λ| ^ (1 / b0c n ^ 2)) uIn
      let r := bgSourceRadius hn hΛ uIn
      ∀ p ∈ D,
        |r p - (p.2-p.1)/2| ≤ C * |p.1|^3 ∧
        |partialU D r p + 1/2| ≤ C * |p.1|^2 := by
  obtain ⟨C0,_,C,hC,U,hU,hU1,hUS,e,_,_,_,H⟩ := u9Bg hn hΛ
  refine ⟨C,hC,U,hU,hU1,hUS,?_⟩
  intro uIn huIn hcut D r p hp
  obtain ⟨Ox,rx,phix,HS,_,HID⟩ :=
    H 0 uIn (by norm_num) (by norm_num) huIn hcut (b0c n) (Or.inl rfl)
  obtain ⟨_,hr,_,_⟩ := HID rfl
  have hru := Calc.partialU_congr hr hp
  have hb := HS.2.2.2.2.2.2.1 p hp
  have hL := (HS.2.2.2.2.2.2.2.2.1.1 p hp).1
  have hK : 0 < (4 : ℝ) ^ (zC (b0c n)-1) * |Λ| ^ (1 / b0c n ^ 2) := by
    have := abs_pos.mpr hΛ.ne
    positivity
  have hv : p.2 < 0 := hp.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
  have hrad : 0 ≤ rx p ∧ rx p ≤ |p.1| := by
    constructor
    · exact (by linarith only [hp.2.2.1] : 0 ≤ (p.2-p.1)/4).trans hL.2.2.2.2.1
    · rw [abs_of_neg hp.2.1]
      linarith only [hL.2.2.2.2.2.1,hv,hp.2.2.1]
  have hrErr := hb.2.2.2.2.2.2.2.2.2.1
  have huErr := hb.2.2.2.2.2.2.2.2.1
  have hminR := mul_le_mul_of_nonneg_left (min_le_right
    ((rx p)^3*(|p.1|/|p.2|)^(b0c n^2)) ((rx p)^2*|p.1|)) hC.le
  have hminU := mul_le_mul_of_nonneg_left (min_le_right
    ((rx p)^2*(|p.1|/|p.2|)^(b0c n^2)) (rx p*|p.1|)) hC.le
  constructor
  · dsimp only [r]
    rw [← hr hp]
    change |rx p - radius p| ≤ _
    apply (hrErr.trans hminR).trans
    calc
      C * ((rx p)^2 * |p.1|) ≤ C * (|p.1|^2 * |p.1|) := by gcongr <;> linarith only [hrad.1,hrad.2]
      _ = _ := by ring
  · dsimp only [r,D]
    rw [← hru]
    apply (huErr.trans hminU).trans
    calc
      C * (rx p * |p.1|) ≤ C * (|p.1| * |p.1|) := by gcongr <;> linarith only [hrad.1,hrad.2]
      _ = _ := by ring

/-- IIF-BG radius normalization (II-F-CLOSE S1): the actual cubic
source error gives U/3 <= r <= U away from the centre, under explicit
smallness thresholds. This is numerical support, not a node hypothesis. -/
theorem regionI_source_radius_normalized {U T C r : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hT : 0 ≤ T) (hTU : T ≤ U/6)
    (hC : 0 ≤ C) (hCU : C*U ≤ 1/12)
    (hErr : |r-(U-T)/2| ≤ C*U^3) :
    U/3 ≤ r ∧ r ≤ U := by
  have hs : U^2 ≤ U := by nlinarith only [hU,hU1]
  have he : C*U^3 ≤ U/12 := by
    have hh := mul_le_mul_of_nonneg_left hs hC
    have hh' := mul_le_mul_of_nonneg_right (hh.trans hCU) hU.le
    nlinarith only [hh']
  have hE := abs_le.mp (hErr.trans he)
  constructor <;> linarith only [hE.1,hE.2,hT,hTU,hU]

end CriticalCollapse.MiscBGB
