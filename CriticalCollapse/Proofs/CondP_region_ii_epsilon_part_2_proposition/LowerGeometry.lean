module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.LowerSeamEstimates
public import CriticalCollapse.Proofs.RrChainB.I2CoveredDevelopment
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder
public import CriticalCollapse.Proofs.MiscBGB.SourceSeam

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom Gt36 NCData RiEps Rrx294

/-- The mixed polygon has the carrier and the Region I differentiability
needed by the closed first-strip bootstrap, including its terminal edge. -/
theorem regionIIEpsilonPart2_lowerGeometry {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    let c := b0c n
    ∃ U > 0, U ≤ 1 ∧ ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo 0 (min (1/16) (eps1 uIn)),
      let t := uEps ε
      let s := epsilonSeam c Λ ε
      let I := regionIEps uIn t c Λ ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let Q := kM uIn t s
      uIn < t ∧ t < s ∧ s < 0 ∧ I ∪ S = Q ∧ Q ⊆ b0D uIn ∧ UniqueDiffOn ℝ I ∧
      (∀ u ∈ Icc uIn t, (u,vCurve (cEps c ε) Λ u) ∈ I) := by
  intro c
  obtain ⟨U,hU,order⟩ := epsilonRegion_uniform_order hn hΛ
  refine ⟨U,hU.1,hU.2.trans (by norm_num),?_⟩
  intro uIn hu ε he t s I S Q
  obtain ⟨hut,wider,_⟩ := order c (b0c_sq_eq n hn) uIn hu ε he
  have hd : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [he.2.trans_le (min_le_left _ _)]) (b0Par_c_pos n hn).ne'
  have ht : t < 0 := uEps_neg he.1
  have hs : s < 0 := vCurveEps_neg c Λ ε _ hΛ hd ht
  have hts : t < s := wider t ⟨hut.le,le_rfl⟩
  have cap u (h : u ≤ t) : vCurveEps c Λ ε u ≤ s :=
    MiscBGB.epsilon_curve_monotone hΛ hd (h.trans_lt ht) ht h
  refine ⟨hut,hts,hs,?_,fun p hp => ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt hs⟩,
    RrChainB.rr63Dc2I2_regionUniqueDiff hut ht hΛ hd hts,?_⟩
  · ext p
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (cap _ h.2.1)⟩
      · exact ⟨h.1.1,h.1.2.1,(wider _ ⟨h.1.1,h.1.2.1⟩).le.trans h.1.2.2.1,h.2⟩
    · intro h
      rcases le_total p.2 (vCurveEps c Λ ε p.1) with lo | hi
      · exact Or.inl ⟨h.1,h.2.1,h.2.2.1,lo⟩
      · exact Or.inr ⟨⟨h.1,h.2.1,hi,h.2.2.2.trans hs.le⟩,h.2.2.2⟩
  · intro u hu'
    have e : vCurveEps c Λ ε u = vCurve (cEps c ε) Λ u := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) u
    exact ⟨hu'.1,hu'.2,(wider u hu').le.trans_eq e,e.ge⟩

/-- The absolute radius and incoming slope estimates imply the structural
Bondi bounds after shrinking the common incoming cutoff. -/
theorem regionIIEpsilonPart2_lowerRadiusSize {x A a r ru : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hA : 0 < A) (hsmall : x ≤ 1/(4*A)) (ha : 0 ≤ a)
    (hr : |r-x/2| ≤ A*x^(a+2)) (hu : |ru+1/2| ≤ A*x^2) :
    (4:ℝ)⁻¹*x ≤ r ∧ r ≤ x ∧ |(-2)*ru| ≤ 2*(A+1) := by
  have hw := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show (2:ℝ) ≤ a+2 by linarith)
  rw [Real.rpow_two] at hw
  have hAx := (le_div_iff₀ (show 0 < 4*A by positivity)).mp hsmall
  have hsq : A*x^2 ≤ x/4 := by nlinarith only [mul_le_mul_of_nonneg_right hAx hx.le]
  have hrr := abs_le.mp (hr.trans ((mul_le_mul_of_nonneg_left hw hA.le).trans hsq))
  have huu := abs_le.mp (hu.trans hsq)
  rw [abs_le]
  exact ⟨by linarith only [hrr.1],by linarith only [hrr.2,hx],by linarith only [huu.2,hx1,hA],by linarith only [huu.1,hx1,hA]⟩

end CriticalCollapse.Cond
