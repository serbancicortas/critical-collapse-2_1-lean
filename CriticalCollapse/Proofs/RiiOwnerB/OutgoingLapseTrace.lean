module

public import CriticalCollapse.Proofs.RiiOwnerB.IncomingLapseTrace
public import CriticalCollapse.Proofs.RiiOwnerB.LapseDecomposition

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull GarfExact

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1774–1779): differentiating the renormalized physical lapse cancels
the singular Garfinkle weight, on the original within-domain carrier. -/
theorem renormalized_lapse_partialV {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hD0 : D ⊆ D0) (hΩ : DifferentiableOn ℝ Ω D)
    (hpos : ∀ p ∈ D, 0 < Ω p) (c N : ℝ) (hN : 0 < N) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (fun q => Real.log (2*N*|q.2|^(c^2)*Ω q)) p =
      partialV D (fun q => Real.log (Ω q)-logLapse c q) p + logV c p + c^2/p.2 := by
  have heq : EqOn (fun q => Real.log (2*N*|q.2|^(c^2)*Ω q))
      (fun q => Real.log (Ω q)+c^2*Real.log (-q.2)+Real.log (2*N)) D := by
    intro q hq
    dsimp only
    have hy : 0 < |q.2| := abs_pos.mpr (hD0 hq).2.ne
    rw [Real.log_mul (mul_ne_zero (by positivity : 2*N ≠ 0) (Real.rpow_pos_of_pos hy _).ne') (hpos q hq).ne',
      Real.log_mul (by positivity : 2*N ≠ 0) (Real.rpow_pos_of_pos hy _).ne',Real.log_rpow hy,
      abs_of_neg (hD0 hq).2]
    ring
  have ho := (hΩ p hp).hasFDerivWithinAt.log (hpos p hp).ne'
  have hv := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).neg.log
    (neg_ne_zero.mpr (hD0 hp).2.ne)
  have hf := ((ho.add (hv.hasFDerivWithinAt.const_mul (c^2))).add
    (hasFDerivWithinAt_const (Real.log (2*N)) p D))
  change HasFDerivWithinAt (fun q => Real.log (Ω q)+c^2*Real.log (-q.2)+Real.log (2*N)) _ D p at hf
  have hj := garfExact_log_jet c (hD0 hp)
  have he := ho.sub hj.hasFDerivWithinAt
  change HasFDerivWithinAt (fun q => Real.log (Ω q)-logLapse c q) _ D p at he
  rw [partialV_congr heq hp,partialV_eq_of_hasFDerivWithinAt hf (hD p hp),
    partialV_eq_of_hasFDerivWithinAt he (hD p hp)]
  simp only [add_apply,sub_apply,smul_apply,neg_apply,zero_apply,smul_eq_mul,Pi.neg_apply]
  change (Ω p)⁻¹*(fderivWithin ℝ Ω D p) (0,1) + c^2*((-p.2)⁻¹*(-1))+0 =
    (Ω p)⁻¹*(fderivWithin ℝ Ω D p) (0,1)-(logU c p*0+logV c p*1)+logV c p+c^2/p.2
  field_simp [(hD0 hp).2.ne]
  ring

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1778–1779): the actual RI logarithmic lapse has the renormalized
outgoing derivative bound. The entire landed RI theorem is instantiated;
no matching-curve derivative estimate is a premise. -/
theorem outgoing_lapse_trace_bound {n : ℕ} (hn : 4 ≤ n) (c Λ : ℝ)
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
      ∀ p ∈ regionI c Λ uIn,
        |partialV (regionI c Λ uIn) (fun q => Real.log (2*(n:ℝ)*|q.2|^(c^2)*Ω q)) p| ≤
          C*|p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ) := by
  have hcB := Phia285.canonicalParameter_bounds hn hc
  obtain ⟨C,hC,UI,hUI,HI⟩ := Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hcB.1 hcB.2.1
  refine ⟨min 1 UI,lt_min one_pos hUI,C+2,by positivity,?_⟩
  intro uIn huIn Ω r φ hSol hData p hp
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,min_le_right (1:ℝ) UI],huIn.2⟩
  have hx : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith [huIn.1,min_le_left (1:ℝ) UI,hp.1]
  have hD0 : regionI c Λ uIn ⊆ D0 := fun q hq =>
    ⟨hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hq.2.1)⟩
  have heq : EqOn (fun q => Real.log (Ω q)-Real.log (garfinkleOmega2 c q))
      (fun q => Real.log (Ω q)-logLapse c q) (regionI c Λ uIn) := by
    intro q hq
    dsimp only
    rw [GarfProv.lapse_eq c (hD0 hq)]
    simp only [lapse,Real.log_exp]
  have H := (HI uIn huI Ω r φ hSol hData p hp).1
  rw [partialV_congr heq hp] at H
  have hδ := (Ria279.improveA1_exponent hcB.1 hcB.2.1).2.1
  have hpw := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [hδ] :
    (-(1/2):ℝ) ≤ (1+alphaC c/(2*c^2)-alphaC c)+1/2)
  have HE := H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw hC.le) (by positivity))
  obtain ⟨ha,hb,hau,hbv⟩ := garfExact_roots (hD0 hp)
  have hs := add_pos ha hb
  have hg : logV c p+c^2/p.2 = -2*c^2/(b p*(a p+b p)) := by
    rw [logV,show p.2 = -(b p)^2 by linarith [hbv]]
    field_simp [ha.ne',hb.ne',hs.ne']
    ring
  have hw : |p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ) = 1/(a p*b p) := by
    rw [abs_of_neg hp.2.1,abs_of_neg (hD0 hp).2,← hau,← hbv]
    rw [← Real.rpow_natCast (a p) 2,← Real.rpow_natCast (b p) 2,
      ← Real.rpow_mul ha.le,← Real.rpow_mul hb.le]
    norm_num [Real.rpow_neg_one]
    ring
  have HG : |logV c p+c^2/p.2| ≤ 2*(|p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ)) := by
    rw [hg,abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg c),
      abs_of_pos hb,abs_of_pos hs,hw,mul_one_div]
    norm_num only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      2*c^2/(b p*(a p+b p)) ≤ 2/(b p*(a p+b p)) :=
        div_le_div_of_nonneg_right (by nlinarith [hcB.2.1]) (mul_pos hb hs).le
      _ ≤ 2/(a p*b p) := div_le_div_of_nonneg_left (by norm_num)
        (mul_pos ha hb) (by nlinarith [sq_nonneg (b p)])
  rw [renormalized_lapse_partialV hSol.2.1 hD0 (hSol.2.2.1.differentiableOn (by norm_num))
    hSol.2.2.2.2.2.1 c (n:ℝ) (by exact_mod_cast (by omega : 0 < n)) hp]
  have HT := abs_add_le
    (partialV (regionI c Λ uIn) (fun q => Real.log (Ω q)-logLapse c q) p)
    (logV c p+c^2/p.2)
  rw [← add_assoc] at HT
  exact HT.trans ((add_le_add HE HG).trans_eq (by ring))

end CriticalCollapse.RiiOwnerB
