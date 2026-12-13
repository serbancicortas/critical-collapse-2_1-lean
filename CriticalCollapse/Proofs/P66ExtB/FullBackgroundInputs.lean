module

public import CriticalCollapse.Proofs.P66ExtB.JacobianContract
public import CriticalCollapse.Proofs.Ren227.Taylor

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node B0-EXTPOS (BRANCH-ZERO L.431-435; corrected absolute
H7 coefficient): the complete lower/strict-positive conclusion follows
from H7 once CE*|u|^(2-alpha) is at most kappa/4. -/
theorem radialSlope_lower_of_error {CE κ q α u rv : ℝ}
    (hκ : 0 < κ) (hu : u < 0)
    (hSmall : CE*|u|^(2-α) ≤ κ/4)
    (hError : |rv-κ/2*|u|^(q+2)| ≤ CE*|u|^(q+2)*|u|^(2-α)) :
    κ/4*|u|^(q+2) ≤ rv ∧ 0 < κ/4*|u|^(q+2) := by
  have hp : 0 < |u|^(q+2) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have he := (abs_le.mp hError).1
  have hs := mul_le_mul_of_nonneg_right hSmall hp.le
  constructor
  · nlinarith
  · exact mul_pos (by linarith) hp

/-- Graph node P:main-proposition-exterior-region#jet-matching-on-c0
(STATEMENTS-S5-S6 §5.1): retain matching on every u in [a,0), with
all value clauses and all scalar/log-lapse/radius orders. Restrict to
actual local negative strips only in this proved bridge. The extension
is represented by the same total background fields, so value agreement
is definitional; transverse derivatives retain the original domains. -/
theorem backgroundStrip_restrictions {a V₀ ε₀ Λ : ℝ}
    (ha : a < 0) (hε₀ : 0 < ε₀)
    {Ω r φ : ℝ × ℝ → ℝ} {vneg : ℝ → ℝ} {Sminus : Set (ℝ × ℝ)}
    (hBg : IsDoubleNullSolution 3 Λ Sminus Ω r φ)
    (hDomain : ∀ ε ∈ Ioo 0 ε₀,
      vneg ε < 0 ∧ Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0 ⊆ Sminus)
    (hSlope : ∀ p ∈ Sminus, 0 < partialV Sminus r p)
    (hJetMatching : ∀ u ∈ Ico a 0,
      Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0) ∧
      (∀ j ≤ 3, ((partialV (Ico a 0 ×ˢ Icc 0 V₀))^[j] φ) (u,0) =
        ((partialV Sminus)^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV (Ico a 0 ×ˢ Icc 0 V₀))^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV Sminus)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV (Ico a 0 ×ˢ Icc 0 V₀))^[j] r) (u,0) =
        ((partialV Sminus)^[j] r) (u,0))) :
    ∃ θ > 0, θ ≤ ε₀ ∧
      (∀ ε ∈ Ioo 0 θ, vneg ε < 0) ∧
      (∀ ε ∈ Ioo 0 θ, IsDoubleNullSolution 3 Λ
        (Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0) Ω r φ) ∧
      (∀ ε ∈ Ioo 0 θ, ∀ p ∈ Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0,
        0 < partialV (Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0) r p) ∧
      (∀ ε ∈ Ioo 0 θ, ∀ u ∈ Icc a (Elem.uEps ε),
        (∀ j ≤ 3, ((partialV (Ico a 0 ×ˢ Icc 0 V₀))^[j] φ) (u,0) =
          ((partialV (Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0))^[j] φ) (u,0)) ∧
        (∀ j ≤ 3, ((partialV (Ico a 0 ×ˢ Icc 0 V₀))^[j] (fun p => Real.log (Ω p))) (u,0) =
          ((partialV (Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0))^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
        (∀ j ≤ 4, ((partialV (Ico a 0 ×ˢ Icc 0 V₀))^[j] r) (u,0) =
          ((partialV (Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0))^[j] r) (u,0))) := by
  obtain ⟨θ,hθ,hCut⟩ := cutoff_uniform_threshold (abs_pos.mpr ha.ne) hε₀
  have hθε : θ ≤ ε₀ := hθ.2.trans (min_le_left _ _)
  have hε {ε : ℝ} (he : ε ∈ Ioo 0 θ) : ε ∈ Ioo 0 ε₀ := (hCut ε he).1
  have hab {ε : ℝ} (he : ε ∈ Ioo 0 θ) : a < Elem.uEps ε := by
    have ht := (hCut ε he).2.2
    rw [abs_of_neg (Elem.uEps_neg he.1),abs_of_neg ha] at ht
    linarith
  have hQ {ε : ℝ} (he : ε ∈ Ioo 0 θ) :
      UniqueDiffOn ℝ (Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0) :=
    (uniqueDiffOn_Icc (hab he)).prod (uniqueDiffOn_Icc (hDomain ε (hε he)).1)
  have hNeg {ε : ℝ} (he : ε ∈ Ioo 0 θ) :=
    Model2.isDoubleNullSolution_mono hBg (hDomain ε (hε he)).2 (hQ he)
  refine ⟨θ,hθ.1,hθε,fun ε he => (hDomain ε (hε he)).1,fun ε he => hNeg he,?_,?_⟩
  · intro ε he p hp
    rw [Model2.partialV_subset (hDomain ε (hε he)).2 (hQ he) hp
      (hBg.2.2.2.1.differentiableOn (by norm_num) p ((hDomain ε (hε he)).2 hp))]
    exact hSlope p ((hDomain ε (hε he)).2 hp)
  · intro ε he u hu
    have huI : u ∈ Ico a (0 : ℝ) := ⟨hu.1,hu.2.trans_lt (Elem.uEps_neg he.1)⟩
    have hp : (u,0) ∈ Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0 :=
      ⟨hu,(hDomain ε (hε he)).1.le,le_rfl⟩
    have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) Sminus :=
      hBg.2.2.1.log (fun p hp => (hBg.2.2.2.2.2.1 p hp).ne')
    have ht := hJetMatching u huI
    refine ⟨?_,?_,?_⟩
    · intro j hj
      exact (ht.2.2.2.1 j hj).trans
        (Ren227.iterate_partialV_subset (hDomain ε (hε he)).2 (hQ he) hBg.2.1
          hBg.2.2.2.2.1 hj hp).symm
    · intro j hj
      exact (ht.2.2.2.2.1 j hj).trans
        (Ren227.iterate_partialV_subset (hDomain ε (hε he)).2 (hQ he) hBg.2.1 hω hj hp).symm
    · intro j hj
      exact (ht.2.2.2.2.2 j hj).trans
        (Ren227.iterate_partialV_subset (hDomain ε (hε he)).2 (hQ he) hBg.2.1
          hBg.2.2.2.1 hj hp).symm

/-- Graph node P66-JAC (P66-CLOSE §2; office audit correction):
the entire J0/J2/J3/J4/W conclusion for the actual integral chart.
Take the full original-domain jet-matching conclusion for every u<0,
including value agreement, and the full H1-H13 rows. Prove B0-EXTPOS
from H7 internally, then restrict the full background only inside the
proof. There is no restricted B0 or jet-matching predecessor premise. -/
theorem p66Jac_full_of_inputs {CE κ q α : ℝ}
    (hCE : 1 ≤ CE) (hκ : 0 < κ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hα : 0 < 2-α) :
    let A := max (max CE (4/κ)) 1
    ∀ (a V₀ ε₀ Λ : ℝ), a < 0 → 0 < V₀ → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (vneg : ℝ → ℝ) (Sminus : Set (ℝ × ℝ)),
    let I := Ico a (0 : ℝ)
    let D := I ×ˢ Icc 0 V₀
    let N := fun ε => Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0
    IsDoubleNullSolution 3 Λ D Ω r φ →
    IsDoubleNullSolution 3 Λ Sminus Ω r φ →
    (∀ ε ∈ Ioo 0 ε₀, vneg ε < 0 ∧ N ε ⊆ Sminus) →
    (∀ p ∈ Sminus, 0 < partialV Sminus r p) →
    ∀ (_hP51E3Lambda0 : ∀ a₁ ∈ I,
      let Q := Ico a₁ (0 : ℝ) ×ˢ Icc 0 V₀
      ∀ p ∈ Q,
      CE⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE*|Real.log (-p.1)| ∧
      CE⁻¹*|p.1|^(-1 : ℝ) ≤ |partialU Q φ p| ∧
      |partialU Q φ p| ≤ CE*|p.1|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)-1)) ∧
      |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
      |partialU Q r p+1/2| ≤ CE*|p.1|^(q+1) ∧
      |partialV Q r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-α) ∧
      (∀ i ≤ 4, |((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 4, |partialU Q ((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1))) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      |partialU Q Ω p| ≤ CE*|p.1|^(q-1) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤
          CE*|p.1|^((j : ℝ)*(q+1)-1))),
    ∀ (_hJetMatching : ∀ u ∈ I,
      Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0) ∧
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV Sminus)^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV Sminus)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV Sminus)^[j] r) (u,0))),
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      let u := Elem.uEps ε
      let U := |u|
      let S := Icc (vneg ε) V₀
      let γ := fun v => Ω (u,v) / derivWithin (fun v => r (u,v)) S v
      let F := fun v => ∫ t in (0 : ℝ)..v, (2*U^q/γ t)^(ε*(2-ε))
      let T := Icc (F (vneg ε)) (F V₀)
      let V := Function.invFunOn F S
      let l := fun v => Real.log (γ v)
      let κJ := 128*A^2
      u ∈ I ∧ ε < ε₀ ∧ F 0 = 0 ∧ F (vneg ε) < F V₀ ∧ F '' S = T ∧
      ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V T ∧
      LeftInvOn V F S ∧ RightInvOn V F T ∧
      MapsTo V (Icc 0 (F V₀)) (Icc 0 V₀) ∧
      κJ⁻¹*V₀ ≤ F V₀ ∧ F V₀ ≤ κJ*V₀ ∧
      ContDiffOn ℝ 4 (fun v => r (u,v)) S ∧ ContDiffOn ℝ 3 l S ∧
      ∀ w ∈ Icc 0 (F V₀),
        let J := derivWithin V T w
        κJ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ J ∧ J ≤ κJ ∧
        iteratedDerivWithin 2 V T w = ε*(2-ε)*J^2*derivWithin l S (V w) ∧
        |iteratedDerivWithin 2 V T w| ≤ 4*ε*κJ^2*A^2*U^(q+1) ∧
        iteratedDerivWithin 3 V T w = ε*(2-ε)*J^3*
          (2*(ε*(2-ε))*(derivWithin l S (V w))^2+iteratedDerivWithin 2 l S (V w)) ∧
        |iteratedDerivWithin 3 V T w| ≤ 22*ε*κJ^3*A^4*U^(2*(q+1)) := by
  dsimp only
  obtain ⟨UB,hUB,hSmall⟩ := finite_power_threshold (fun _ : Unit => CE)
    (fun _ => 2-α) (fun _ => κ/4) (fun _ => hα) (fun _ => by linarith)
  intro a V₀ ε₀ Λ ha hV₀ hε₀ Ω r φ vneg Sminus hPos hBg hDomain hSlope hRows hJets
  obtain ⟨θ,hθ,hθε,hVneg,hNeg,hNegSlope,hMatch⟩ :=
    backgroundStrip_restrictions ha hε₀ hBg hDomain hSlope hJets
  have hLower : ∀ a₁ ∈ Ico a (0 : ℝ), |a₁| ≤ UB →
      let Q := Ico a₁ (0 : ℝ) ×ˢ Icc 0 V₀
      ∀ p ∈ Q, κ/4*|p.1|^(q+2) ≤ partialV Q r p ∧ 0 < partialV Q r p := by
    intro a₁ ha₁ haUB
    dsimp only
    intro p hp
    have hu : p.1 < 0 := hp.1.2
    have hua : |p.1| ≤ |a₁| := by
      rw [abs_of_neg hu,abs_of_neg ha₁.2]
      linarith [hp.1.1]
    have hsmall := hSmall |p.1| ⟨abs_nonneg _,hua.trans haUB⟩ ()
    obtain ⟨_,_,_,_,_,_,_,_,hr,_⟩ := hRows a₁ ha₁ p hp
    obtain ⟨hl,hp⟩ := radialSlope_lower_of_error hκ hu hsmall hr
    exact ⟨hl,hp.trans_le hl⟩
  obtain ⟨δ,hδ,hJac⟩ := p66Jac_of_inputs hCE hκ hq hq1 hUB.1
    a V₀ θ Λ ha hV₀ hθ Ω r φ vneg hPos hVneg hNeg hNegSlope hRows hLower hMatch
  refine ⟨δ,hδ,?_⟩
  intro ε he
  obtain ⟨hu,heθ,hrest⟩ := hJac ε he
  exact ⟨hu,heθ.trans_le hθε,hrest⟩

end CriticalCollapse.P66ExtB
