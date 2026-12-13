module

public import CriticalCollapse.Proofs.MiscBGB.U9Closed
public import CriticalCollapse.Proofs.Riabc272.Threshold

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Ri211 Riabc272 MiscBGB GarfExact

/-- Graph node R63B-5(c), background input (RR-63B-STEPS L182,
RR-63A-CLOSE section 7): the actual source background has the sharp
closed gap bounds throughout the epsilon region. The full proved U9-BG
export supplies the enlarged-region solution and source identification;
one cutoff, depending only on n and Lambda, absorbs its radius error.
No background estimate or identification is assumed. -/
theorem r63b5_backgroundGap {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ epsP4 > 0, epsP4 ≤ 1/16 ∧
      ∀ eps uIn : ℝ, 0 < eps → eps ≤ epsP4 → uIn < 0 → |uIn| ≤ U →
      ∀ p ∈ regionIEps uIn (uEps eps) (b0c n) Λ eps,
        (p.2-p.1)/3 ≤ bgSourceRadius hn hΛ uIn p ∧
        bgSourceRadius hn hΛ uIn p ≤ 3*(p.2-p.1)/4 := by
  obtain ⟨C0,hC0,C,hC,U0,hU0,hU01,hUB,e,he,he16,H⟩ := u9Bg hn hΛ
  let c := b0c n
  let β := (2-c^2*(c^2+1))/2
  have hc1 : c^2 < 1 := (b0Par_c_sq_mem n hn).1.2
  have hβ : 0 < β := by
    dsimp [β]
    nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < c^2+2 by positivity)]
  let U := min U0 ((1/(6*C))^(1/β))
  have hU : 0 < U := lt_min hU0 (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨U,hU,(min_le_left _ _).trans hU01,(min_le_left _ _).trans hUB,e,he,he16,?_⟩
  intro eps uIn heps hecut huIn hcut p hp
  have hcut0 : |uIn| ≤ U0 := hcut.trans (min_le_left _ _)
  have hpD := H.1 eps uIn heps hecut hcut0 hp
  obtain ⟨Ω,r,φ,HE,_,HB⟩ := H.2 0 uIn (by norm_num) (by norm_num) huIn hcut0 c (Or.inl rfl)
  have hlow := HE.2.2.2.2.2.2.1 p hpD
  have herr := hlow.2.2.2.1
  have hreq := (HB rfl).2.1 hpD
  have hu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg heps)
  have hmag : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hu,abs_of_neg huIn]
    linarith only [hp.1]
  have hsmall := riaBc_power_cutoff (show 0 < 6*C by positivity) hβ (abs_nonneg p.1)
    (hmag.trans (hcut.trans (min_le_right _ _)))
  have hcoef : C*|p.1|^β ≤ 1/6 := by nlinarith only [hsmall]
  have hgap : 0 ≤ p.2-p.1 := sub_nonneg.mpr hp.2.2.1
  have he := mul_le_mul_of_nonneg_right hcoef hgap
  rw [hreq,abs_of_nonneg hgap] at herr
  change |bgSourceRadius hn hΛ uIn p - (p.2-p.1)/2| ≤ C*(|p.1|^β*(p.2-p.1)) at herr
  have hlo := (abs_le.mp herr).1
  have hhi := (abs_le.mp herr).2
  constructor <;> nlinarith only [hlo,hhi,he,hgap]

end CriticalCollapse.RrChainA
