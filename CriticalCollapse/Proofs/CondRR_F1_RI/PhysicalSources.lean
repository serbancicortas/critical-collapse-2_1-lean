module

public import CriticalCollapse.Proofs.CondRR_F1_RI.InheritedRange
public import CriticalCollapse.Proofs.CondRR_F1_RI.CommutedRadius
public import CriticalCollapse.Proofs.CondRR_F1_RI.SignedLapse
public import CriticalCollapse.Proofs.CondRR_F1_RI.LapseControl

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Elem GammaCe NCData Ri211 RrChainA Rrx294

set_option autoImplicit false

/-- I-1 and I-4, the two physical lapse source errors for the prescribed
Region I fields, at the fixed RR-P and RR-F1-L1 cutoffs. -/
theorem rrF1RI_physicalLapseOnInheritedRange {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let L1 := rrF1L1_source hn hΛ
    let params := rrP_source hn hΛ hη.1
    let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    let U := min params.choose L1.choose_spec.2.choose
    let e := min cut.choose L1.choose_spec.2.choose_spec.2.choose
    ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn → D.domainEps = G →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
        let Ω := D.OmegaEpsSq
        let h₁ := fun v => eps*(2-eps)*
          (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
        let h₂ := fun v => eps*(2-eps)*
          (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
            partialV D.domain D.radius (a,v)-
            (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))^2)
        let active := fun (h : ℝ → ℝ) v => if a < v then h v else 0
        let V := partialV G
        let logΩ := fun p => Real.log (Ω p)
        ∀ p ∈ G,
          let q := (|p.1|/|p.2|)^(ce^2)
          let F := eps*|a|^(2-c^2*(c^2+1))
          let ℓ₁ := V logΩ p-active h₁ p.2
          let ℓ₂ := V (V logΩ) p-active h₂ p.2
          |V Ω p-Ω p*ℓ₁| ≤ C*F*q*|p.2|⁻¹ ∧
          |V (V Ω) p-Ω p*(ℓ₂+ℓ₁^2)| ≤ C*F*q*|p.2|^(-2 : ℝ) := by
  intro L1 params cut U e
  let M := L1.choose
  let A := Real.exp (M*(2+4*Real.log 2))
  let C := A*(M+(3*M+M^2)*(M+1)^2)
  have hM : 0 < M := L1.choose_spec.1
  have hA : 0 < A := Real.exp_pos _
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨_,hU1,_,heCap,_,hNum⟩ := rrF1RI_inheritedRange hn hΛ hη
  refine ⟨C,hC,?_⟩
  intro c hc uIn hu eps he a z G ce D hDB hDG hdB hdG Ω h₁ h₂ active V logΩ p hp q F ℓ₁ ℓ₂
  have hu1 : -1 ≤ uIn := (neg_le_neg hU1).trans hu.1
  have he' := he.2.trans_le (min_le_left _ _)
  have he16 := he'.le.trans heCap
  have huTop := rrF1RI_beforeEpsilonEnd hu1 hu.2 he.1 (he.2.trans_le (min_le_right _ _))
  have hUL := (min_le_right params.choose L1.choose_spec.2.choose)
  have heL := he'.trans_le (min_le_right cut.choose L1.choose_spec.2.choose_spec.2.choose)
  have hRows := rrF1RI_signedLapseOnPrescribedFields hn hΛ c hc uIn hu.2
    (by rw [abs_of_neg hu.2]; exact (neg_le_of_neg_le hu.1).trans hUL) eps he.1 heL huTop D hDB hDG hdB hdG
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hshift := rrP_parameterShifts hc₀ hc₁ he.1.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hshift.2.2.2.1])
  have hce1 : ce^2 ≤ 1 := hshift.2.2.2.2.1.trans hc₁.le
  have hF : 0 ≤ F := mul_nonneg he.1.le (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨hFe,hLog⟩ := hNum c eps hc he.1 he'.le
  have hs : IsDoubleNullSolution 3 Λ G Ω D.radiusEps D.phiEps := hDG ▸ D.solutionEps
  have hG0 : G ⊆ GarfExact.D0 := by
    intro x hx
    exact ⟨hx.2.2.1, hx.2.2.2.trans_lt
      (vCurveEps_neg c Λ eps x.1 hΛ hce (hx.2.1.trans_lt (uEps_neg he.1)))⟩
  have hp0 := hG0 hp
  have hpu : |p.1| ≤ 1 := by rw [abs_of_neg (hp0.1.trans_lt hp0.2)]; linarith only [hp.1,hu1]
  have hseg (x : ℝ) (hx : x ∈ Icc p.1 p.2) : (p.1,x) ∈ G :=
    ⟨hp.1,hp.2.1,hx.1,hx.2.trans hp.2.2.2⟩
  have hcO : Ω (p.1,p.1) = 1 :=
    (hdG.2 _ (hseg p.1 ⟨le_rfl,hp0.1⟩) rfl).2.2.2.2.1
  have hLog' : F*Real.log (|p.1|/|p.2|) ≤ 4*Real.log 2 :=
    (mul_le_mul_of_nonneg_right hFe (Real.log_nonneg ((one_le_div (abs_pos.mpr hp0.2.ne)).2
      (by rw [abs_of_neg hp0.2, abs_of_neg (hp0.1.trans_lt hp0.2)]; exact neg_le_neg hp0.1)))).trans
      (hLog uIn hu p hp)
  have hΩ : Ω p ≤ A*q := by
    let L := Rij276.logLapseError Ω ce
    obtain ⟨u,v⟩ := p
    apply rrF1RI_crudeLapseFromSignedJet hs hG0 hM.le hce1 hp0.1 hp0.2 hpu hseg hcO hLog'
    intro x hx
    obtain ⟨b,_,_,_,_,b₁,_⟩ := hRows.2 (u,x) (hseg x hx)
    have htri := abs_add_le (partialV G L (u,x)-active h₁ x) (active h₁ x)
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add b b₁)
  obtain ⟨b,_,_,_,_,b₁,b₂⟩ := hRows.2 p hp
  exact rrF1RI_physicalLapseErrors hs hG0 hM.le hF (hFe.trans (he16.trans (by norm_num))) hce1 hp hpu
    (active h₁ p.2) (active h₂ p.2) hΩ b b₁ b₂

end CriticalCollapse.Cond
