module

public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1799):
the actual second outgoing chart derivative, including the differentiated
Jacobian, with both physical derivatives frozen within the source carrier. -/
theorem chart_outgoing_second {n : ℕ} (hn : 1 ≤ n)
    {D P : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hP : UniqueDiffOn ℝ P)
    (hneg : ∀ q ∈ P, q.2 < 0) (hmap : MapsTo (Eiib299.chartW n) P D)
    (hF : ContDiffOn ℝ 2 F D) {p : ℝ × ℝ} (hp : p ∈ P) :
    partialV P (partialV P (fun q => F (Eiib299.chartW n q))) p =
      -(2*(n:ℝ)*(2*(n:ℝ)-1)*|p.2|^(2*(n:ℝ)-2))*partialV D F (Eiib299.chartW n p)+
        (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))^2*partialV D (partialV D F) (Eiib299.chartW n p) := by
  let J : ℝ × ℝ → ℝ := fun q => 2*(n:ℝ)*(-q.2)^(2*(n:ℝ)-1)
  have hncast : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]; push_cast; rfl
  have heJ (q : ℝ × ℝ) (hq : q ∈ P) : J q = 2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1) := by
    dsimp [J]
    rw [abs_of_neg (hneg q hq)]
  have hfirst : EqOn (partialV P (fun q => F (Eiib299.chartW n q)))
      (fun q => J q*partialV D F (Eiib299.chartW n q)) P := by
    intro q hq
    dsimp only
    rw [(chart_partials hP hneg hmap (hF.differentiableOn (by norm_num)) hq).2,heJ q hq,
      ← hncast,Real.rpow_natCast]
  have hJ := (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).neg.rpow_const
    (p := 2*(n:ℝ)-1) (Or.inl (neg_ne_zero.mpr (hneg p hp).ne))).const_mul (2*(n:ℝ))).hasFDerivWithinAt (s := P)
  change HasFDerivWithinAt J _ P p at hJ
  have hJV : partialV P J p = -(2*(n:ℝ)*(2*(n:ℝ)-1)*|p.2|^(2*(n:ℝ)-2)) := by
    rw [partialV_eq_of_hasFDerivWithinAt hJ (hP p hp),abs_of_neg (hneg p hp)]
    simp only [smul_apply,smul_eq_mul,Pi.neg_apply]
    change 2*(n:ℝ)*(((2*(n:ℝ)-1)*(-p.2)^(2*(n:ℝ)-1-1))*(-1)) = _
    rw [show 2*(n:ℝ)-1-1 = 2*(n:ℝ)-2 by ring]
    ring
  have hFV : ContDiffOn ℝ 1 (partialV D F) D := contDiffOn_partialV hF hD
  have hdFV := (hFV.differentiableOn (by norm_num) _ (hmap hp)).hasFDerivWithinAt.comp p
    (Eiib299.chartW_hasFDerivAt (hneg p hp)).hasFDerivWithinAt hmap
  change HasFDerivWithinAt (fun q => partialV D F (Eiib299.chartW n q)) _ P p at hdFV
  rw [partialV_congr hfirst hp,partialV_mul (hP p hp) hJ.differentiableWithinAt hdFV.differentiableWithinAt,
    hJV,(chart_partials hP hneg hmap (hFV.differentiableOn (by norm_num)) hp).2,heJ p hp,
    ← hncast,Real.rpow_natCast]
  ring

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1799):
restriction to Region I preserves the actual second outgoing partial. -/
theorem outgoing_second_subset {D S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D)
    (hF : ContDiffOn ℝ 2 F D) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialV S (partialV S F) p = partialV D (partialV D F) p := by
  have heq : EqOn (partialV S F) (partialV D F) S := fun q hq =>
    Model2.partialV_subset hSD hS hq (hF.differentiableOn (by norm_num) q (hSD hq))
  rw [partialV_congr heq hp]
  exact Model2.partialV_subset hSD hS hp
    ((contDiffOn_partialV (n := 1) hF hD).differentiableOn (by norm_num) p (hSD hp))

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1794–1802):
the exact weighted scalar second derivative separates its scalar and
radius terms within the source carrier. -/
theorem weightedSecond_scalar_expansion {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {O R Φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D O R Φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 < R p) :
    partialV D (fun q => Real.sqrt (R q)*partialV D Φ q) p =
      partialV D R p/(2*Real.sqrt (R p))*partialV D Φ p+
        Real.sqrt (R p)*partialV D (partialV D Φ) p := by
  have hdR := (hsol.2.2.2.1.differentiableOn (by norm_num)) p hp
  have hs := hdR.hasFDerivWithinAt.sqrt hr.ne'
  have hdV := differentiableWithinAt_partialV hsol.2.2.2.2.1 hsol.2.1 hp
  rw [partialV_mul (hsol.2.1 p hp) hs.differentiableWithinAt hdV,
    partialV_eq_of_hasFDerivWithinAt hs (hsol.2.1 p hp)]
  simp only [partialV,smul_apply,smul_eq_mul]
  ring

end CriticalCollapse.RiiOwnerB
