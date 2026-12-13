module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BackgroundCoefficients
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData O2Chain

/-- Simplify the background lapse majorant using its incoming summand. -/
private theorem firstStrip_bondiLapseMajorant {A x y a : ℝ} (hA : 0 < A) (hx : 0 < x)
    (hy : 0 ≤ y) : A*x^a/(x^(a+2)+y) ≤ A*x^(-2:ℝ) := by
  calc
    _ ≤ A*x^a/x^(a+2) := div_le_div_of_nonneg_left
      (mul_nonneg hA.le (Real.rpow_nonneg hx.le _)) (Real.rpow_pos_of_pos hx _) (le_add_of_nonneg_right hy)
    _ = _ := by
      rw [Real.rpow_add hx,Real.rpow_neg hx.le]
      field_simp

/-- Proposition 6.4 (L.2614–2623). In the first premise of the
Bondi C² estimate the only additional background derivative bound is the
second radial derivative of the scalar. The other background rows follow
from the C¹ coefficient estimates on the same strip. -/
theorem firstStrip_prescribedBondiCoefficients {n : ℕ} (hn : 4 ≤ n) {Λ B M : ℝ}
    (hΛ : Λ < 0) (hB : 0 < B) (hM : 0 < M) :
    let c := b0c n
    ∃ C > 0, ∃ U > 0, ∃ E > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo (0:ℝ) E,
        let d := cEps c ε
        let DB := b0D uIn
        let r := rb ∘ toUV n
        let φ := φb ∘ toUV n
        let γ := Gt36.bondiGamma DB (paperLapse n Ωb) r
        let dv := chartVPartial n (c^2) DB
        let Dr := BdBondi.radial DB r
        ∀ (D : Set (ℝ × ℝ)) (Ωe re : ℝ × ℝ → ℝ),
        let γε := Gt36.bondiGamma D Ωe re
        let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) D
        ∀ p ∈ RrChainC.firstStrip c Λ uIn ε,
          let x := |p.1|
          let y := |b0Vchart n p.2|
          let ℓ := 1 + Real.log (1/x)
          let δm := Real.log (dve re p) - Real.log (dv r p)
          B⁻¹*x ≤ re p → re p ≤ B*x → 0 < partialV D re p →
          |Gt36.bondiGammabar D re p| ≤ B →
          |Dr (Dr φ) p| ≤ B*(x^(-2:ℝ)+y*x^(-(13/2:ℝ))) →
          |Real.log (γε p / γ p)| ≤ M*ε*ℓ → |δm| ≤ M*ε*ℓ →
          x / C ≤ r p ∧ r p ≤ C * x ∧ x / C ≤ re p ∧ re p ≤ C * x ∧
          0 < dv r p ∧ 0 < dve re p ∧
          (x^(c^2+2) + y^(2*(n:ℝ)-1)) / C ≤ dv r p ∧
          0 < γ p ∧ γ p ≤ C * x^(-2 : ℝ) ∧
          |Gt36.bondiGammabar DB r p| ≤ C ∧ |Gt36.bondiGammabar D re p| ≤ C ∧
          |partialU DB φ p| ≤ C * x^(-1 : ℝ) ∧
          |dv φ p| ≤ C * (y^((n:ℝ)-1)*x^(-(1/2:ℝ)) + x^(c^2+1)) ∧
          |Dr (Dr φ) p| ≤ C*(x^(-2:ℝ)+y*x^(-(13/2:ℝ))) ∧
          |Real.log (γε p / γ p)| ≤ C*ε*ℓ ∧ |δm| ≤ C*ε*ℓ := by
  intro c
  obtain ⟨A,hA,U,hU,E,hE,HA⟩ := firstStrip_c1BackgroundCoefficients hn hΛ
  let C := max 3 (max A (max B M))
  have h3 : 3 ≤ C := le_max_left _ _
  have hAC : A ≤ C := by simp [C,le_max_iff]
  have hBC : B ≤ C := by simp [C,le_max_iff]
  have hMC : M ≤ C := by simp [C,le_max_iff]
  refine ⟨C,hA.trans_le hAC,U,hU,min E (1/16),lt_min hE (by norm_num),?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hctr ε he d DB r φ γ dv Dr D Ωe re γε dve p hp x y ℓ δm
    rlo rhi hve hgbe h₂ hlog hm
  obtain ⟨hpD,hv,hlo,hhi,hu',hdlo,_,_,hg,hφu,hφv⟩ := HA uIn hu V₀ hV₀ Ωb rb φb hsol hctr ε
    ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ p hp
  have hx : 0 < x := abs_pos.mpr (hpD.2.1.trans_lt hpD.2.2).ne
  have hpn : 0 < |p.2| := abs_pos.mpr hpD.2.2.ne
  have h16 := he.2.le.trans (min_le_right _ _)
  have hI := (o2C2w_logChartRatio n hn c ε (b0Par_c_sq n hn) he.1.le (h16.trans (by norm_num))).1
  have hphys := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hsol).1
  have enlarge {z k w : ℝ} (hk : 0 < k) (hkC : k ≤ C) (h : |z| ≤ k*w) : |z| ≤ C*w :=
    h.trans (mul_le_mul_of_nonneg_right hkC (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) hk))
  refine ⟨(div_le_div_of_nonneg_left hx.le (by norm_num) h3).trans hlo,
    hhi.trans (le_mul_of_one_le_left hx.le (by linarith only [h3])),
    (div_le_div_of_nonneg_left hx.le hB hBC).trans (by simpa only [div_eq_inv_mul] using rlo),
    rhi.trans (mul_le_mul_of_nonneg_right hBC hx.le),
    mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hpn _)) hv,
    mul_pos (mul_pos (mul_pos two_pos hI) (Real.rpow_pos_of_pos hpn _)) hve,?_,
    div_pos (hphys.2.2.2.2.2.1 p hpD) hv,?_,?_,hgbe.trans hBC,
    enlarge hA hAC hφu,enlarge hA hAC hφv,enlarge hB hBC h₂,?_,?_⟩
  · dsimp only [y]
    rw [MiscBGB.background_chart_power_weight hn]
    exact (div_le_div_of_nonneg_left (by positivity) hA hAC).trans hdlo
  · exact (hg.trans (firstStrip_bondiLapseMajorant hA hx (Real.rpow_nonneg (abs_nonneg _) _))).trans
      (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg hx.le _))
  · dsimp only [Gt36.bondiGammabar]
    rw [abs_mul,abs_neg,abs_of_pos two_pos]
    linarith only [hu',h3]
  · simpa only [mul_assoc] using enlarge hM hMC (by simpa only [mul_assoc] using hlog)
  · simpa only [mul_assoc] using enlarge hM hMC (by simpa only [mul_assoc] using hm)

end CriticalCollapse.Cond
