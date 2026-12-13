module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenDefinitions
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.BondiJets
public import CriticalCollapse.Proofs.RrChainD.StripSourceJets

@[expose] public section

namespace CriticalCollapse.Cond

open Set Gt36 Rrx294 RrChainD

/-- Transfer the actual-image radial jet bounds to the frozen recursive
Bondi operators on the closed second strip. -/
theorem regionIIEpsilonPart2_frozenBondiC3
    {uIn t w Λ K C : ℝ} {Ω2Tε rTε φTε : ℝ × ℝ → ℝ}
    (hu : uIn < t) (hw : w < 0) (hKC : K ≤ C) :
    let S2T := strip2 uIn t w
    IsDoubleNullSolution 3 Λ S2T Ω2Tε rTε φTε →
    (∀ p ∈ S2T, 0 < rTε p ∧ 0 < partialV S2T rTε p) →
    (∀ p ∈ S2T, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |sourceRadialJet S2T rTε (bondiGamma S2T Ω2Tε rTε) j p| ≤
        K * (|p.1| ^ (-2 - (j : ℝ)) + |p.2| ^ (1 / 2 : ℝ) * |p.1| ^ (-20 : ℝ)) ∧
      |sourceRadialJet S2T rTε (bondiGammabar S2T rTε) j p| ≤
        K * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ (1 / 2 : ℝ) * |p.1| ^ (-20 : ℝ)) ∧
      |sourceRadialJet S2T rTε (bondiGammabar S2T rTε) 0 p| ≤ K ∧
      |sourceRadialJet S2T rTε φTε j p| ≤
        K * (|p.1| ^ (-(j : ℝ)) + |p.2| ^ (1 / 2 : ℝ) * |p.1| ^ (-20 : ℝ)) ∧
      |sourceRadialJet S2T rTε (partialU S2T φTε) j p| ≤
        K * (|p.1| ^ (-1 - (j : ℝ)) + |p.2| ^ (1 / 2 : ℝ) * |p.1| ^ (-20 : ℝ)) ∧
      |sourceRadialJet S2T rTε (partialU S2T φTε) 0 p| ≤ K * |p.1| ^ (-1 : ℝ)) →
    (∀ q ∈ S2T,
            let γTε := lapseGamma S2T Ω2Tε rTε
            let γBarTε := lapseGammaBar S2T rTε
            |bondiDr1 S2T rTε γTε q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε γTε q| ≤
              C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε γTε q| ≤
              C * (|q.1| ^ (-5 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |γBarTε q| ≤ C ∧
            |bondiDr1 S2T rTε γBarTε q| ≤
              C * (|q.1| ^ (-1 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε γBarTε q| ≤
              C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε γBarTε q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr1 S2T rTε φTε q| ≤
              C * (|q.1| ^ (-1 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε φTε q| ≤
              C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε φTε q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |partialU S2T φTε q| ≤ C * |q.1| ^ (-1 : ℝ) ∧
            |bondiDr1 S2T rTε (partialU S2T φTε) q| ≤
              C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε (partialU S2T φTε) q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε (partialU S2T φTε) q| ≤
              C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ))) := by
  intro S2T hs hPos hBounds q hq γTε γBarTε
  have hr (p : ℝ × ℝ) (hp : p ∈ S2T) := (hPos p hp).1
  have hv (p : ℝ × ℝ) (hp : p ∈ S2T) := (hPos p hp).2
  have hGamma : ContDiffOn ℝ 3 γTε S2T :=
    hs.2.2.1.div (DoubleNull.contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1)
      (fun p hp => (hv p hp).ne')
  have hBar : ContDiffOn ℝ 3 γBarTε S2T := by
    change ContDiffOn ℝ 3 (fun p => (-2 : ℝ) * partialU S2T rTε p) S2T
    exact contDiffOn_const.mul (Calc.contDiffOn_partialU (n := 3) hs.2.1 hs.2.2.2.1)
  have hNull : ContDiffOn ℝ 2 (partialU S2T φTε) S2T :=
    Calc.contDiffOn_partialU (n := 2) hs.2.1 hs.2.2.2.2.1
  have pull {f : ℝ × ℝ → ℝ} {m j : ℕ} (hjm : j ≤ m) (hm : m ≤ 3)
      (hf : ContDiffOn ℝ m f S2T) :
      sourceRadialJet S2T rTε f j q = (BdBondi.radial S2T rTε)^[j] f q :=
    strip2_sourceRadialJet_iterate hw hs hv hjm hm hf hq
  have hSize {x weight : ℝ} (hx : |x| ≤ K * weight) (hWeight : 0 ≤ weight) :
      |x| ≤ C * weight := hx.trans (mul_le_mul_of_nonneg_right hKC hWeight)
  obtain ⟨g1,b1,b0,f1,n1,n0⟩ := hBounds q hq 1 le_rfl (by omega)
  obtain ⟨g2,b2,_,f2,n2,_⟩ := hBounds q hq 2 (by omega) (by omega)
  obtain ⟨g3,b3,_,f3,n3,_⟩ := hBounds q hq 3 (by omega) le_rfl
  change |sourceRadialJet S2T rTε γTε 1 q| ≤ _ at g1
  change |sourceRadialJet S2T rTε γTε 2 q| ≤ _ at g2
  change |sourceRadialJet S2T rTε γTε 3 q| ≤ _ at g3
  change |sourceRadialJet S2T rTε γBarTε 0 q| ≤ _ at b0
  change |sourceRadialJet S2T rTε γBarTε 1 q| ≤ _ at b1
  change |sourceRadialJet S2T rTε γBarTε 2 q| ≤ _ at b2
  change |sourceRadialJet S2T rTε γBarTε 3 q| ≤ _ at b3
  rw [pull (by omega : 1 ≤ 3) le_rfl hGamma] at g1
  rw [pull (by omega : 2 ≤ 3) le_rfl hGamma] at g2
  rw [pull (le_rfl : 3 ≤ 3) le_rfl hGamma] at g3
  rw [pull (by omega : 0 ≤ 3) le_rfl hBar] at b0
  rw [pull (by omega : 1 ≤ 3) le_rfl hBar] at b1
  rw [pull (by omega : 2 ≤ 3) le_rfl hBar] at b2
  rw [pull (le_rfl : 3 ≤ 3) le_rfl hBar] at b3
  rw [pull (by omega : 1 ≤ 3) le_rfl hs.2.2.2.2.1] at f1
  rw [pull (by omega : 2 ≤ 3) le_rfl hs.2.2.2.2.1] at f2
  rw [pull (le_rfl : 3 ≤ 3) le_rfl hs.2.2.2.2.1] at f3
  rw [pull (by omega : 0 ≤ 2) (by omega) hNull] at n0
  rw [pull (by omega : 1 ≤ 2) (by omega) hNull] at n1
  rw [pull (le_rfl : 2 ≤ 2) (by omega) hNull] at n2
  rw [regionIIEpsilonPart2_radialNullThird hu hw hs hr hv hq] at n3
  refine ⟨?_,?_,?_,b0.trans hKC,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hSize (by convert g1 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)
  · exact hSize (by convert g2 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)
  · exact hSize (by convert g3 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)
  · exact hSize (by convert b1 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)
  · exact hSize (by convert b2 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)
  · exact hSize (by convert b3 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)
  · exact hSize (by convert f1 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)
  · exact hSize (by convert f2 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)
  · exact hSize (by convert f3 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)
  · exact hSize n0 (by positivity)
  · exact hSize (by convert n1 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)
  · exact hSize (by convert n2 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)
  · exact hSize (by convert n3 using 3 <;> first | rfl | norm_num [bondiDr1, bondiDr2, bondiDr3, BdBondi.radial]) (by positivity)

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenBondiC3
