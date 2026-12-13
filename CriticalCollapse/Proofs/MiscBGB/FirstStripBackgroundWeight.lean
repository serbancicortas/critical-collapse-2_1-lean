module

public import CriticalCollapse.Proofs.MiscBGB.CommonRegionIWeight
public import CriticalCollapse.Proofs.MiscBGB.SourceSplit

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Ri211 NCData

/-- IIF-GAM actual background multiplier (II-F-CLOSE section 5):
the actual selected background has W <= C U^(c^2+1)/(X+Y)^2 on the
entire source first strip. The true radial-Jacobian bounds, matching
coefficient, both source cases and all chart restrictions are internal.
No lower-Jacobian or W premise is assumed. One coefficient and cutoffs
precede epsilon, the cone and every point. -/
theorem iifBg_firstStrip_W_bound {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ E > 0, E ≤ 1/16 ∧ ∃ C > 0, ∀ eps uIn : ℝ,
      0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 →
      let D := B0.toUV n '' B0.b0D uIn
      let O := bgCommonLapse hn hΛ uIn
      let r := bgCommonRadius hn hΛ uIn
      ∀ u v : ℝ, u ∈ Icc uIn (Elem.uEps eps) →
        vCurveEps (b0c n) Λ eps u ≤ v →
        v ≤ vCurveEps (b0c n) Λ eps (Elem.uEps eps) →
        let p : ℝ × ℝ := (u,B0.b0Vchart n v)
        O p / partialV D r p * r p / partialV D r p ≤
          C * |u|^(b0c n^2+1)/
            (|u|^(b0c n^2+2)+|p.2|^(2*(n:ℝ)-1))^2 := by
  obtain ⟨CI,hCI,UI,hUI,hUI1,hUIS,HI⟩ := bgCommon_regionI_W_bound hn hΛ
  obtain ⟨US,hUS,_,E,hE,hE16,HS⟩ :=
    iifBg_firstStrip_source_split hn (b0Par_c_sq n hn) hΛ
  let U := min UI US
  have hU : 0 < U := lt_min hUI hUS
  let C := CI+(bgSourceCoefficient hn hΛ)^4
  have hCS := bgSourceCoefficient_pos hn hΛ
  have hC : 0 < C := by dsimp [C]; positivity
  have hCIC : CI ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  have hCIIC : (bgSourceCoefficient hn hΛ)^4 ≤ C := by dsimp [C]; linarith only [hCI]
  refine ⟨U,hU,(min_le_left _ _).trans hUI1,(min_le_left _ _).trans hUIS,
    E,hE,hE16,C,hC,?_⟩
  intro eps uIn he heE huIn D O r u v hu hvlo hvhi p
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hUI' : |uIn| ≤ UI := hcut.trans (min_le_left _ _)
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨by linarith only [huIn.1,(min_le_left UI US).trans hUIS],huIn.2⟩
  have hs := HS eps uIn u v he heE (hcut.trans (min_le_right _ _)) hu hvlo hvhi
  rcases hs.1 with hpI | hpII
  · have hb := HI uIn huIn.2 hUI' (B0.toUV n (u,v)) ⟨(u,v),hs.2 hpI,rfl⟩
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCIC (by positivity)) (by positivity))
  · have hc : 0 < b0c n^2 := sq_pos_of_pos (b0Par_c_pos n hn)
    have hexp : 1+alphaC (b0c n)/b0c n^2 = b0c n^2+2 := by
      rw [alphaC,mul_div_cancel_left₀ _ hc.ne']
      ring
    have hreg : B0.regionII n Λ uIn = CriticalCollapse.regionII (b0c n) Λ uIn := by
      simp only [B0.regionII,CriticalCollapse.regionII,b0vC,b0K,b0z,zC,hexp,neg_mul]
    have hp : (u,v) ∈ B0.regionII n Λ uIn := by rwa [hreg]
    have hb := (bgCommon_regionII_W_bound hn hΛ uIn huS
      (B0.toUV n (u,v)) ⟨(u,v),hp,rfl⟩).2.2
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCIIC (by positivity)) (by positivity))

end CriticalCollapse.MiscBGB
