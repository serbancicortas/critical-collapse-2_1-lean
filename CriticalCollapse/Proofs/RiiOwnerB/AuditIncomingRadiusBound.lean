module

public import CriticalCollapse.Proofs.RiiOwnerB.IncomingRadiusTransport
public import CriticalCollapse.Proofs.RiiOwnerB.RegionExtension

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r
(arXiv v1 L.1791): the differentiated radius wave equation propagates the
Region I incoming second-radius trace. The source exponent makes the
integrated error O(|u|), and the same equation constructs a joint extension. -/
theorem incomingRadius_bound_and_extension {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn C L M T K : ℝ} (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1:ℝ) 0) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hK : 0 < K) (HK : ∀ u : ℝ, coordV n (vCurve c Λ u) = -(K*|u|^(2-alphaC c)))
    {O R Φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (regionIIV n c Λ uIn) O R Φ)
    (hO : ∀ p ∈ regionIIV n c Λ uIn, |O p| ≤ C*|p.1|^(c^2))
    (hR : ∀ p ∈ regionIIV n c Λ uIn, |R p| ≤ |p.1|)
    (hRU : ∀ p ∈ regionIIV n c Λ uIn, |partialU (regionIIV n c Λ uIn) R p| ≤ M)
    (hLU : ∀ p ∈ regionIIV n c Λ uIn,
      |partialU (regionIIV n c Λ uIn) (fun q => Real.log (O q)) p| ≤ L*|p.1|^(-1:ℝ))
    (htrace : ∀ p ∈ regionIIV n c Λ uIn,
      |partialU (regionIIV n c Λ uIn) (partialU (regionIIV n c Λ uIn) R)
        (p.1,coordV n (vCurve c Λ p.1))| ≤ T*|p.1|) :
    (∀ p ∈ regionIIV n c Λ uIn,
        |partialU (regionIIV n c Λ uIn) (partialU (regionIIV n c Λ uIn) R) p| ≤ (T+(|Λ|/2*C*(L+M))*K+1)*|p.1|) ∧
      ∃ E : ℝ × ℝ → ℝ, ContinuousOn E (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
        EqOn E (partialU (regionIIV n c Λ uIn) (partialU (regionIIV n c Λ uIn) R)) (regionIIV n c Λ uIn) := by
  let P := regionIIV n c Λ uIn
  let G := |Λ|/2*C*(L+M)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hcal := regionIIV_calculus hn hc hΛ (uIn := uIn)
  have hX (p : ℝ × ℝ) (hp : p ∈ P) : 0 < |p.1| ∧ |p.1| ≤ 1 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    refine ⟨abs_pos.mpr H.2.1.ne,?_⟩
    rw [abs_of_neg H.2.1]
    linarith [huIn.1,H.1]
  have hpoint (p : ℝ × ℝ) (hp : p ∈ P) :
      |(Λ/2)*O p*(partialU P (fun q => Real.log (O q)) p*R p+partialU P R p)| ≤ G*|p.1|^(c^2) := by
    have hx := (hX p hp).1
    have H₁ := mul_le_mul (hLU p hp) (hR p hp) (abs_nonneg _) (by positivity : 0 ≤ L*|p.1|^(-1:ℝ))
    rw [← abs_mul,Real.rpow_neg_one] at H₁
    have H₁' : |partialU P (fun q => Real.log (O q)) p*R p| ≤ L := by
      apply H₁.trans_eq
      field_simp
    have H₂ := (abs_add_le _ _).trans (add_le_add H₁' (hRU p hp))
    rw [abs_mul,abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have H := mul_le_mul (mul_le_mul_of_nonneg_left (hO p hp) (by positivity : 0 ≤ |Λ|/2))
      H₂ (abs_nonneg _) (by positivity : 0 ≤ |Λ|/2*(C*|p.1|^(c^2)))
    exact H.trans_eq (by dsimp [G]; ring)
  have hRR : ContDiffOn ℝ 1 (partialU P (partialU P R)) P :=
    contDiffOn_partialU (contDiffOn_partialU hsol.2.2.2.1 hsol.2.1) hsol.2.1
  have hboundD (p : ℝ × ℝ) (hp : p ∈ P) : |partialV P (partialU P (partialU P R)) p| ≤ G := by
    rw [incomingRadius_second_transport hsol hcal.2 hp]
    exact (hpoint p hp).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (hX p hp).1.le (hX p hp).2 (sq_nonneg c)) hG).trans_eq (mul_one _))
  obtain ⟨E,hE,eE⟩ := regionII_extension_of_weighted_derivative hn hc hΛ hRR
    (W := fun _ => 1) continuousOn_const (fun _ _ => one_pos) hG
    (by intro p hp; simpa only [one_mul] using hboundD p hp)
  refine ⟨?_,E,hE,eE⟩
  intro p hp
  let b := coordV n (vCurve c Λ p.1)
  have hs := regionIIV_vertical (by omega : 1 ≤ n) hp
  have hform := incomingRadius_second_integral hsol hcal.2 hs.1 hs.2
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := p.2)
    (f := fun W => (Λ/2)*O (p.1,W)*(partialU P (fun q => Real.log (O q)) (p.1,W)*R (p.1,W)+partialU P R (p.1,W)))
    (C := G*|p.1|^(c^2)) (by
      intro W hW
      rw [uIoc_of_le hs.1] at hW
      simpa only [Real.norm_eq_abs] using hpoint (p.1,W) (hs.2 W ⟨hW.1.le,hW.2⟩))
  have hlen : |p.2-b| ≤ K*|p.1|^(2-alphaC c) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1),HK p.1]
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    linarith [H.2.2.2]
  have hpow : c^2+(2-alphaC c) ≥ 1 := by
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hcb : c^2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith)
    have H := mul_nonneg (show 0 ≤ 1-c^2 by linarith) (show 0 ≤ 1+c^2 by positivity)
    dsimp [alphaC]
    nlinarith
  have hint' := hint.trans (mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ G*|p.1|^(c^2)))
  have he : (G*|p.1|^(c^2))*(K*|p.1|^(2-alphaC c)) = G*K*|p.1|^(c^2+(2-alphaC c)) := by
    rw [← mul_assoc,mul_right_comm _ _ K,mul_assoc,← Real.rpow_add (hX p hp).1]
  rw [he,Real.norm_eq_abs] at hint'
  have hint'' := hint'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (hX p hp).1 (hX p hp).2 hpow) (mul_nonneg hG hK.le))
  rw [Real.rpow_one] at hint''
  rw [hform]
  have H := (abs_add_le _ _).trans (add_le_add (htrace p hp) hint'')
  change _ ≤ (T+G*K+1)*|p.1|
  dsimp only [b] at H
  nlinarith only [H,(hX p hp).1]

end CriticalCollapse.RiiOwnerB.AuditFix
