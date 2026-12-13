module

public import CriticalCollapse.Proofs.BdFam.LandedEndpointFamilies
public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenDefinitions
public import CriticalCollapse.Proofs.Prio14.BondiRestriction
import CriticalCollapse.Proofs.Prio14.ChartDensity
import CriticalCollapse.Proofs.RiiOwnerC.FrozenBridge
import CriticalCollapse.Proofs.RiiOwnerC.Extension

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Gt36

/-- Background half of the C₈ premise on the corrected full cone, including the
incoming endpoint. The uniform coefficient precedes the cone and fields. -/
theorem regionIIEpsilonPart2_fullBackgroundEndpoint {n : ℕ} {Λ A : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hA : 0 < A) :
    let c := b0c n
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ωb rb φb,
      let X := b0D uIn
      let D := b0P n uIn V0
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      CriticalCollapse.regionI c Λ uIn ∪ CriticalCollapse.regionII c Λ uIn ⊆ X →
      IsDoubleNullSolution 2 Λ X Ω r φ → HasCenterData X (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      IsDoubleNullSolution 3 Λ D Ωb rb φb → (∀ p ∈ D, 0 < partialV D rb p) →
      ∀ u ∈ Ico uIn 0, ∀ q : BdFam.KFamily,
        |q.value D Ωb rb φb (u,0)| ≤ C*|u|^(-q.weight) := by
  intro c
  obtain ⟨U,hU,C,hC,hBackground⟩ := BdFam.Landed.backgroundEndpointFamilies_source n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn hInB V0 hV0 Ωb rb φb X D Ω r φ hDom hTwo hCentre hCurve hSol hPos
  have hc := b0c_sq_eq n hn
  let P := regionIIV n c Λ uIn
  let B := P ∪ coneC0Minus uIn
  have hR := RiiOwnerC.b0Region_eq_regionIIV hn hc Λ uIn
  have hC := RiiOwnerC.b0Cone_eq_coneC0Minus (uIn := uIn)
  have hDiffB : UniqueDiffOn ℝ B := by
    change UniqueDiffOn ℝ (P ∪ coneC0Minus uIn)
    rw [show P = _ from hR.symm,← hC]
    apply RiiOwnerC.reg41_uniqueDiffOn_union hn hΛ
    rw [hR]
    exact (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hSubB : B ⊆ b0P n uIn V0 := by
    intro p hp
    rcases hp with hp | hp
    · obtain ⟨z,hz,rfl⟩ := hp
      have hzD : z ∈ b0D uIn := hDom (Or.inr hz)
      have hy := (toUV_image_b0D (show 1 ≤ n by omega) uIn).subset (mem_image_of_mem (toUV n) hzD)
      exact ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.le.trans hV0.le⟩
    · exact ⟨hp.1,hp.2.1,hp.2.2 ▸ (b0Vchart_neg (n := n) hp.2.1).le,hp.2.2 ▸ hV0.le⟩
  have hSolB := Model2.isDoubleNullSolution_mono hSol hSubB hDiffB
  have hChart : ∀ p ∈ P, toUV n (Eiib299.chartW n p) = p := by
    rintro p ⟨z,hz,rfl⟩
    change toUV n (Eiib299.chartW n (z.1,coordV n z.2)) = toUV n z
    rw [show Eiib299.chartW n (z.1,coordV n z.2) = z from
      Prod.ext rfl (SmallB151.negPow_coordV (by omega : 1 ≤ n) hz.2.2.2.le)]
  have hChartLapse : EqOn Ωb
      (fun p => (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) *
        paperLapse n Ωb (Eiib299.chartW n p)) P := by
    intro p hp
    have hpneg := ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.2.2
    have hJ : 0 < 2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hpneg.ne) _)
    have hSecond := congrArg Prod.snd (hChart p hp)
    change b0Vchart n (Eiib299.chartW n p).2 = p.2 at hSecond
    simp only [paperLapse]
    rw [hChart p hp,hSecond]
    exact (mul_div_cancel₀ (Ωb p) hJ.ne').symm
  have hEndpoint (u : ℝ) (hu : u ∈ Ico uIn 0) : (u,0) ∈ B :=
    Or.inr ⟨hu.1,hu.2,rfl⟩
  have hBack := hBackground c hc uIn hInB _ _ _ hTwo hCentre hCurve
    B Ωb rb φb (Ico uIn 0) subset_union_left
    (Prio14.regionIIV_cone_subset_closure (by omega) hΛ) hSolB hChartLapse
    (fun p hp => congrArg rb (hChart p hp).symm)
    (fun p hp => congrArg φb (hChart p hp).symm)
    (fun p hp => (hSubB hp).2.1.ne) (fun _ hu => hu.2) hEndpoint
  have hRpos p (hp : p ∈ B) : partialV B rb p ≠ 0 := by
    rw [Model2.partialV_subset hSubB hDiffB hp (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hSubB hp))]
    exact (hPos p (hSubB hp)).ne'
  have H := (Prio14.s2_bondiFamilies_restrict hSol hSubB hDiffB hRpos).2
  intro u hu q
  have hmove (q : BdFam.KFamily) : q.value B Ωb rb φb (u,0) = q.value D Ωb rb φb (u,0) := by
    cases q with
    | gamma i => exact (H (.gamma i)).1 (hEndpoint u hu)
    | gammabar i => exact (H (.gammabar i)).1 (hEndpoint u hu)
    | scalar i => exact (H (.scalar i)).1 (hEndpoint u hu)
    | radialNull => exact (H .radialNull).1 (hEndpoint u hu)
  rw [← hmove]
  exact hBack u hu q

/-- The eight frozen endpoint estimates in the family notation of the
two audited difference interfaces. -/
theorem regionIIEpsilonPart2_endpointFields {D : Set (ℝ × ℝ)}
    {O r φ : ℝ × ℝ → ℝ} {u C : ℝ}
    (hg : |lapseGamma D O r (u,0)| ≤ C*|u|^(-2:ℝ))
    (hg1 : |bondiDr1 D r (lapseGamma D O r) (u,0)| ≤ C*|u|^(-3:ℝ))
    (hg2 : |bondiDr2 D r (lapseGamma D O r) (u,0)| ≤ C*|u|^(-4:ℝ))
    (hb1 : |bondiDr1 D r (lapseGammaBar D r) (u,0)| ≤ C*|u|^(-1:ℝ))
    (hb2 : |bondiDr2 D r (lapseGammaBar D r) (u,0)| ≤ C*|u|^(-2:ℝ))
    (hf1 : |bondiDr1 D r φ (u,0)| ≤ C*|u|^(-1:ℝ))
    (hf2 : |bondiDr2 D r φ (u,0)| ≤ C*|u|^(-2:ℝ))
    (hn1 : |bondiDr1 D r (partialU D φ) (u,0)| ≤ C*|u|^(-2:ℝ)) :
    ∀ q : BdFam.KFamily, |q.value D O r φ (u,0)| ≤ C*|u|^(-q.weight) := by
  intro q
  norm_num at hg hg1 hg2 hb1 hb2 hf1 hf2 hn1
  cases q with
  | gamma i => fin_cases i <;> norm_num [BdFam.KFamily.weight,BdFam.KFamily.value] <;> assumption
  | gammabar i => fin_cases i <;> norm_num [BdFam.KFamily.weight,BdFam.KFamily.value] <;> assumption
  | scalar i => fin_cases i <;> norm_num [BdFam.KFamily.weight,BdFam.KFamily.value] <;> assumption
  | radialNull => norm_num [BdFam.KFamily.weight,BdFam.KFamily.value]; assumption

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_fullBackgroundEndpoint
