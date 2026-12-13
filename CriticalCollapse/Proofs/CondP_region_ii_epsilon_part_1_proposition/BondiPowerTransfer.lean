module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.QuantitativeBounds
public import CriticalCollapse.Proofs.BdBondi.Identities
import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Cond

open Set EpsChainB BdBondi Filter
open scoped Topology

/-- Differentiate a chart reading in the physical ambient domain, allowing the
regularity of each radial derivative to be supplied only at strip points. -/
private theorem powerRadialStep {D S : Set (ℝ × ℝ)} {b : ℝ}
    {r g G : ℝ × ℝ → ℝ} (hb : 0 < b) (hNeg : ∀ p ∈ S, p.2 < 0)
    (hSD : S ⊆ D) (hS : UniqueDiffOn ℝ S) (hr : DifferentiableOn ℝ r D) :
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let T := F '' S
    let w := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ p.2)
    EqOn (G ∘ F) g S → (∀ p ∈ S, DifferentiableWithinAt ℝ g D p) →
    EqOn (radial T (r ∘ w) G ∘ F) (radial D r g) S := by
  intro F T w hEq hg
  have hPull : EqOn G (g ∘ w) T := by
    rintro _ ⟨p,hp,rfl⟩
    simpa only [F,w,Function.comp_apply,negativePowerChart_inverse hb.ne' (hNeg p hp)]
      using hEq hp
  intro p hp
  have h := negativePowerChart_radial hb hNeg hS hp ((hr p (hSD hp)).mono hSD)
    ((hg p hp).mono hSD)
  exact (radial_congr hPull (mem_image_of_mem F hp)).trans (h.trans
    (congrArg₂ (· / ·) (Model2.partialV_subset hSD hS hp (hg p hp))
      (Model2.partialV_subset hSD hS hp (hr p (hSD hp)))))

/-- The radial derivative of the incoming scalar derivative is twice
differentiable off the centre, by the scalar wave equation (arXiv v1 L.2680).
This requires only three derivatives of the scalar. -/
private theorem radialNullRegular {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hi : D ⊆ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : r p ≠ 0) (hv : partialV D r p ≠ 0) :
    ContDiffWithinAt ℝ 2 (radial D r (partialU D φ)) D p := by
  let f := fun z => (-(partialU D r z * partialV D φ z +
    partialV D r z * partialU D φ z) / (2 * r z)) / partialV D r z
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ3 := hs.2.2.2.2.1
  have hx := ((Calc.contDiffOn_partialU hs.2.1 hr3 p hp).mul
    (Calc.contDiffOn_partialV hs.2.1 hφ3 p hp)).add
    ((Calc.contDiffOn_partialV hs.2.1 hr3 p hp).mul (Calc.contDiffOn_partialU hs.2.1 hφ3 p hp))
  have hy : ContDiffWithinAt ℝ 2 (fun z => 2 * r z) D p :=
    contDiffWithinAt_const.mul ((hr3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) p hp)
  have hf : ContDiffWithinAt ℝ 2 f D p :=
    (hx.neg.div hy (mul_ne_zero two_ne_zero hr)).div (Calc.contDiffOn_partialV hs.2.1 hr3 p hp) hv
  apply hf.congr_of_eventuallyEq_of_mem _ hp
  have hne := (hr3.continuousOn p hp).eventually_ne hr
  filter_upwards [self_mem_nhdsWithin,hne] with z hz hzr
  exact congrArg (· / partialV D r z) (bdBondi_nullPhi_w hs hz (hi hz) hzr)

/-- Proposition 6.4 (L.2562, 2614). The three physical radial derivatives of
each of the four Bondi fields agree with their power-chart readings everywhere
on the first strip, including its closed boundary. -/
theorem firstStrip_bondiPowerJets {D S : Set (ℝ × ℝ)} {Λ b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hb : 0 < b) (hn : ∀ p ∈ S, p.2 < 0) (hSD : S ⊆ D)
    (hs : IsDoubleNullSolution 3 Λ S Ω r φ) (hd : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hi : D ⊆ closure (interior D)) (hrpos : ∀ p ∈ S, 0 < r p)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let T := F '' S
    let w := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ p.2)
    let R := r ∘ w
    let Φ := φ ∘ w
    let L := fun p => Ω (w p)/(b*(-(w p).2)^(b-1))
    ∀ j ≤ 3, ∀ p ∈ S,
      ((radial T R)^[j]) (Gt36.bondiGamma T L R) (F p) =
        ((radial D r)^[j]) (Gt36.bondiGamma D Ω r) p ∧
      ((radial T R)^[j]) (Gt36.bondiGammabar T R) (F p) =
        ((radial D r)^[j]) (Gt36.bondiGammabar D r) p ∧
      ((radial T R)^[j]) Φ (F p) = ((radial D r)^[j]) φ p ∧
      ((radial T R)^[j]) (partialU T Φ) (F p) = ((radial D r)^[j]) (partialU D φ) p := by
  intro F T w R Φ L
  have hr4 := hd.2.2.2.1
  have hφ3 := hd.2.2.2.2.1
  have hr := hr4.differentiableOn (by norm_num)
  have slope := fun p hp => (hv p hp).ne'
  have step {G g : ℝ × ℝ → ℝ} (he : EqOn (G ∘ F) g S)
      (hg : ∀ p ∈ S, DifferentiableWithinAt ℝ g D p) :=
    powerRadialStep hb hn hSD hs.2.1 hr he hg
  have read {G g : ℝ × ℝ → ℝ} (he : EqOn (G ∘ F) g S) (hg : ContDiffOn ℝ 3 g D)
      (j : ℕ) (hj : j ≤ 3) (p : ℝ × ℝ) (hp : p ∈ S) :
      ((radial T R)^[j]) G (F p) = ((radial D r)^[j]) g p := by
    induction j generalizing p with
    | zero => exact he hp
    | succ j ih =>
      have hgj : ContDiffOn ℝ 1 ((radial D r)^[j] g) D :=
        physicalRadialJets_contDiffOn hd.2.1 slope 1 j
          (hr4.of_le (by exact_mod_cast (show 1+j+1 ≤ 3+1 by omega)))
          (hg.of_le (by exact_mod_cast (show 1+j ≤ 3 by omega)))
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact step (fun z hz => ih (by omega) z hz) (fun z hz =>
        hgj.differentiableOn one_ne_zero z (hSD hz)) hp
  have fields (p : ℝ × ℝ) (hp : p ∈ S) := solution_bondiFields_powerChart hb hn hs p hp
  have hγ : EqOn ((Gt36.bondiGamma T L R) ∘ F) (Gt36.bondiGamma D Ω r) S := fun p hp =>
    (fields p hp).1.trans (congrArg (Ω p / ·) (Model2.partialV_subset hSD hs.2.1 hp (hr p (hSD hp))))
  have hbar : EqOn ((Gt36.bondiGammabar T R) ∘ F) (Gt36.bondiGammabar D r) S := fun p hp =>
    (fields p hp).2.1.trans (congrArg (-2 * ·) (Model2.partialU_subset hSD hs.2.1 hp (hr p (hSD hp))))
  have hN : EqOn ((partialU T Φ) ∘ F) (partialU D φ) S := fun p hp =>
    (fields p hp).2.2.trans (Model2.partialU_subset hSD hs.2.1 hp
      (hφ3.differentiableOn (by norm_num) p (hSD hp)))
  have hN2 : ContDiffOn ℝ 2 (partialU D φ) D := Calc.contDiffOn_partialU hd.2.1 hφ3
  have hN₁ := step hN (fun z hz => hN2.differentiableOn (by norm_num) z (hSD hz))
  have hRN (z : ℝ × ℝ) (hz : z ∈ S) := radialNullRegular hd hi (hSD hz) (hrpos z hz).ne' (slope z (hSD hz))
  have hN₂ := step hN₁ (fun z hz => (hRN z hz).differentiableWithinAt (by norm_num))
  have hN₃ := step hN₂ (fun z hz => by
    have hnum : ContDiffWithinAt ℝ 1 (partialV D (radial D r (partialU D φ))) D z :=
      (hRN z hz).fderivWithin_right_apply contDiffWithinAt_const hd.2.1 (by norm_num) (hSD hz)
    have hden := Calc.contDiffOn_partialV (n := 1) hd.2.1 (hr4.of_le (by norm_num)) z (hSD hz)
    exact (hnum.div hden (slope z (hSD hz))).differentiableWithinAt one_ne_zero)
  intro j hj p hp
  refine ⟨read hγ (hd.2.2.1.div (Calc.contDiffOn_partialV hd.2.1 hr4) slope) j hj p hp,
    read hbar (contDiffOn_const.mul (Calc.contDiffOn_partialU hd.2.1 hr4)) j hj p hp,
    (firstStrip_physicalBondiTransport hb hn hSD hs hd hv p hp).2.2 j hj,?_⟩
  interval_cases j
  · exact hN hp
  · exact hN₁ hp
  · exact hN₂ hp
  · exact hN₃ hp

end CriticalCollapse.Cond
