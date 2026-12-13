module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerComparisons
public import CriticalCollapse.Proofs.RrChainD.FirstStripCoveredRadiusImprovement

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Elem NCData EpsChainB RrChainC

/-- RR-64-B1 (B1-C0), source L.1680–1685. The physical strip bounds
give the radius, lapse and radius slope comparisons on the actual
uncorrected power image of a common classical development. -/
theorem rr64b1_finitePowerGeometry
    (n : ℕ) (c Λ L : ℝ) (hn : 4 ≤ n)
    (hc : c^2 = 1-1/(2*(n:ℝ))) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E₀ > 0, ∃ gl > 0, ∃ gh > 0, ∃ lo > 0, ∃ hi > 0,
      ∀ eps ∈ Ioo (0:ℝ) E₀, ∀ uIn ∈ Ico (-U) 0,
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC d
      let S := firstStrip c Λ uIn eps
      let F := fun z : ℝ × ℝ => (z.1,negativePowerChart b z.2)
      let E := F '' S
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let O := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
      let γ := Model2.renormLapse D Ω r
      S ⊆ D → UniqueDiffOn ℝ S → IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ p ∈ S,
        |γ p-gammaA d Λ p| ≤ |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        |partialV D r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a)) ∧
        |r p-|p.1|/2| ≤ L*|p.1|^(a+2) ∧ |partialU D r p+1/2| ≤ L*|p.1|^2) →
      IsDoubleNullSolution 3 Λ E O (r ∘ w) (φ ∘ w) ∧
      ∀ q ∈ E,
        let W := |q.1|^(a+2)+|q.2|^(2*m-1)
        let G := (|q.1|^2+|q.2|^(2*m-1)*|q.1|^(-a))⁻¹
        |r (w q)-|q.1|/2| ≤ L*|q.1|^(a+2) ∧
        |partialU E (r ∘ w) q+1/2| ≤ L*|q.1|^2 ∧
        gl*G ≤ γ (w q) ∧ γ (w q) ≤ gh*G ∧
        lo*W ≤ partialV E (r ∘ w) q ∧ partialV E (r ∘ w) q ≤ hi*W ∧
        lo*|q.1|^a ≤ O q ∧ O q ≤ hi*|q.1|^a := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hc' : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := by
    rw [hc]
    field_simp [show (n:ℝ) ≠ 0 by positivity]
  obtain ⟨UG,hUG,gl,hgl,gh,hgh,dl,hdl,dh,hdh,HG⟩ :=
    rr64b1_uniformWeakCoefficients hn hΛ
  obtain ⟨UC,hUC,EC,hEC,lo,hlo,hi,hhi,HC⟩ := firstStrip_powerComparisons n c Λ hn hc hΛ
  obtain ⟨EI,hEI,_,HI⟩ := firstStrip_perturbedIndexWindow (n:ℝ) hn'
  refine ⟨min UG UC,lt_min hUG hUC,min EC (min EI (1/16)),lt_min hEC (lt_min hEI (by norm_num)),
    gl,hgl,gh,hgh,lo,hlo,hi,hhi,?_⟩
  intro eps he uIn hu D Ω r φ d a b m β S F E w O γ hSub hDiff hSol hRows
  have hS := Model2.isDoubleNullSolution_mono hSol hSub hDiff
  have heC : eps ∈ Ioo (0:ℝ) EC := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have heI : eps ≤ EI := he.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he16 : eps ≤ (1:ℝ)/16 := he.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have huG : uIn ∈ Ico (-UG) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  obtain ⟨ha,ha₁,_,_,_⟩ := HI c hc eps ⟨he.1.le,heI⟩
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hb := sub_pos.mpr ha₁
  have hDiffR := hSol.2.2.2.1.differentiableOn (by norm_num)
  have hV (p : ℝ × ℝ) (hp : p ∈ S) : partialV S r p = partialV D r p :=
    Model2.partialV_subset hSub hDiff hp (hDiffR p (hSub hp))
  have hWeak (p : ℝ × ℝ) (hp : p ∈ S) :
      |Model2.renormLapse S Ω r p-gammaA d Λ p| ≤
        |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
      |partialV S r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a)) := by
    simpa only [γ,Model2.renormLapse,hV p hp] using
      And.intro (hRows p hp).1 (hRows p hp).2.1
  have hPower := HC eps heC uIn huC Ω r φ hS hWeak
  refine ⟨(firstStripPower_solution_iff hΛ he.1 hd ha₁ 3).mpr hS,?_⟩
  rintro q ⟨p,hp,rfl⟩ W G
  have hpV := firstStrip_negativeOutgoing hΛ he.1 hd p hp
  have hRegion := Eps290.regionIIEps_mem_regionII (uEps_neg he.1) hp.1 hpV
  have hGamma := (HG hc' ⟨he.1.le,he16⟩ huG p hRegion (Ω p) (partialV D r p)
    (hRows p hp).1 (hRows p hp).2.1).1
  have hInv : w (F p) = p := by
    dsimp only [w,F]
    rw [negativePowerChart_inverse hb.ne' hpV]
  have hExp : b*(2*m-1) = a := by
    have hm : 2*m = b⁻¹ := by
      change 2*(1/(2*b)) = b⁻¹
      field_simp [show b ≠ 0 from hb.ne']
    rw [hm,mul_sub,mul_inv_cancel₀ (show b ≠ 0 from hb.ne'),mul_one]
    dsimp only [b]
    ring
  have hOut : |(F p).2|^(2*m-1) = |p.2|^a := by
    dsimp only [F,negativePowerChart]
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hpV.le) _),
      ← Real.rpow_mul (neg_nonneg.mpr hpV.le),hExp,abs_of_neg hpV]
  have hG : G = (|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ := by
    dsimp only [G]
    rw [hOut,add_comm]
  have hIn := (firstStripPower_partials (f := r) hΛ he.1 hd ha₁ hS p hp
    (hDiffR p (hSub hp) |>.mono hSub)).1
  have hIn' : partialU E (r ∘ w) (F p) = partialU D r p :=
    hIn.trans (Model2.partialU_subset hSub hDiff hp (hDiffR p (hSub hp)))
  rw [hInv,hIn',hG]
  exact ⟨(hRows p hp).2.2.1,(hRows p hp).2.2.2,hGamma.1,hGamma.2,
    hPower (F p) (mem_image_of_mem F hp)⟩

end CriticalCollapse.RrChainD
