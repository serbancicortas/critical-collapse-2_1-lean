module

public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapClosureStep

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull Riixi300

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3 BS3): the actual geometric
sublevels give the qualitative continuation bounds uniformly over the
bootstrap set. Region I contributes its already proved bounds; Region II
uses the preliminary estimates and radius lower bound on each source past.
The finite lapse majorant depends on the compact cutoff, while U and C are
chosen before that cutoff and the fields. -/
theorem bootstrapQII_continuation_bounds (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ s M : ℝ, s < 0 → ∀ D Q G : Set (ℝ × ℝ),
      ∀ Ω r φ φa : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ D Ω r φ → regionI c Λ uIn ⊆ D →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      (∀ t ∈ Ico uIn 0, t < vCurve c Λ t) →
      G ⊆ D → G ⊆ CentreExt.centreTriangle uIn s →
      (∀ p ∈ G ∩ regionII c Λ uIn, regionIIBootXi c Λ uIn p.1 p.2 ⊆ G) →
      (∀ p ∈ G ∩ regionII c Λ uIn,
        bootstrapQII n c Λ D Q Ω r φ φa 2 p ≤ 1 ∧
        bootstrapQII n c Λ D Q Ω r φ φa 3 p ≤ 1) →
      (∀ p ∈ G ∩ regionI c Λ uIn, (p.2-p.1)/4 ≤ r p ∧ Ω p ≤ M) →
      ∀ p ∈ G, (p.2-p.1)/4 ≤ r p ∧
        Ω p ≤ max M (C * |uIn| ^ (c^2) * |s| ^ (-c^2)) := by
  obtain ⟨UP,hUP,C,hC,HP⟩ := Rii283.Universal.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  obtain ⟨UL,hUL,HL⟩ := bootstrap_radius_lower n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := bootstrapQII_geometric_sublevels n hn Λ hΛ
  obtain ⟨UR,hUR,HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UC,hUC,HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  obtain ⟨U,hU,HU⟩ := common_positive_cutoff [UP,UL,UG,UR,UC] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn s M hs D Q G Ω r φ φa hSol hRID hData hcurve
    hGD hGP hpast hsub hknown p hp
  have hpP := hGP hp
  have hu0 : p.1 < 0 := (hpP.2.1.trans hpP.2.2).trans_lt hs
  by_cases hpI : p ∈ regionI c Λ uIn
  · exact ⟨(hknown p ⟨hp,hpI⟩).1,(hknown p ⟨hp,hpI⟩).2.trans (le_max_left _ _)⟩
  have hpR : p ∈ regionII c Λ uIn := by
    have hv : vCurve c Λ p.1 ≤ p.2 := by
      by_contra h
      exact hpI ⟨hpP.1,hu0,hpP.2.1,(lt_of_not_ge h).le⟩
    exact ⟨hpP.1,hu0,hv,hpP.2.2.trans_lt hs⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,HU UP (by simp)],huIn.2⟩
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1,HU UL (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1,HU UR (by simp)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have hRI := HR c hc uIn huR D Ω r φ hRID hSol
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  let E := regionIIBootXi c Λ uIn p.1 p.2
  let L := regionI c Λ uIn ∪ E
  have hEG : E ⊆ G := hpast p ⟨hp,hpR⟩
  have hLD : L ⊆ D := union_subset hRID (hEG.trans hGD)
  have hL := riiBc_source_union_uniqueDiff hcne hΛ hpR hRI.2.1 hcurve
  have hSolL : IsDoubleNullSolution 2 Λ L Ω r φ := Model2.isDoubleNullSolution_mono hSol hLD hL
  have hvEq (q : ℝ × ℝ) (hq : q ∈ E) : partialV L r q = partialV D r q :=
    Model2.partialV_subset hLD hL (Or.inr hq)
      (hSol.2.2.2.1.differentiableOn (by norm_num) q (hGD (hEG hq)))
  have hboot : ∀ q ∈ E,
      |Ω q / partialV L r q - gammaA c Λ q| ≤ |q.1| ^ ((2-alphaC c)/2) *
        (|q.2| ^ (c^2) * |q.1| ^ (-c^2) + |q.1| ^ (2:ℕ))⁻¹ ∧
      |partialV L r q - dvRA c Λ q| ≤ |q.1| ^ ((2-alphaC c)/2) *
        (1+|q.1| ^ (c^2+2) * |q.2| ^ (-c^2)) := by
    intro q hq
    have H := HG c hc uIn huG D Q Ω r φ φa q hq.1
      (hsub q ⟨hEG hq,hq.1⟩).1 (hsub q ⟨hEG hq,hq.1⟩).2
    simpa only [hvEq q hq] using H.2.2
  have hself : p ∈ E := ⟨hpR,le_rfl,
    (xi_vCurve_le_iff_le_uCurve hcne hΛ hpR.2.1 hpR.2.2.2).1 hpR.2.2.1,le_rfl⟩
  have hlow := HL c hc uIn huL Ω r φ p.1 p.2 hpR hSolL hData hboot p hself
  have hcurveRI : curveC c Λ uIn ⊆ regionI c Λ uIn :=
    fun q hq => (HC c hc uIn huC Ω r φ hData q hq).1
  have hDataL := Rii283.Xi.hasCurveCData_extension hSolL hRI.2.1 subset_union_left hcurveRI hData
  have HPre := HP c hc uIn huP L Ω r φ p.1 p.2 hpR
    (by rw [Rii283.regionIIUVRect_eq_sourceSet]; exact subset_union_right)
    hSolL hDataL (by rw [Rii283.regionIIUVRect_eq_sourceSet]; exact hboot) p
    (by rw [Rii283.regionIIUVRect_eq_sourceSet]; exact hself)
  have hΩ := HPre.2.2.2.2.2.1
  rw [← mul_assoc] at hΩ
  have hpu : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hpR.2.1,abs_of_neg huIn.2]
    linarith [hpP.1]
  have hpv : |s| ≤ |p.2| := by
    rw [abs_of_neg hs,abs_of_neg hpR.2.2.2]
    exact neg_le_neg hpP.2.2
  have hpowu := Real.rpow_le_rpow (abs_nonneg _) hpu (sq_nonneg c)
  have hpowv := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hs.ne) hpv (neg_nonpos.mpr (sq_nonneg c))
  refine ⟨?_,hΩ.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left hpowu hC.le) hpowv (by positivity) (by positivity)).trans (le_max_right _ _))⟩
  rw [abs_of_neg hpR.2.1] at hlow
  linarith [hpR.2.2.2]

end CriticalCollapse.RiiOwnerA
