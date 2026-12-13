module

public import CriticalCollapse.Proofs.RiiOwnerC.LapseSecondSource
public import CriticalCollapse.Proofs.RiiOwnerC.PointwiseAlgebra

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory Filter Topology

section SourceContracts

variable (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
  (C0 C1φ Cdu : ℝ)
  (c : ℝ) (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
  (uIn : ℝ) (huIn : uIn ∈ Ico (-1 : ℝ) 0)
  (Ω2 r φ : ℝ × ℝ → ℝ)

variable (hSolSource : IsDoubleNullSolution 2 Λ ((fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' (regionI c Λ uIn ∪ regionII c Λ uIn)) Ω2 r φ)


variable (hRiiC0B :
        0 < C0 ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          (C0⁻¹ * |p.1| ≤ r p ∧ r p ≤ C0 * |p.1|) ∧
          (C0⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
              Ω2 p / partialV (regionIIV n c Λ uIn) r p ∧
            Ω2 p / partialV (regionIIV n c Λ uIn) r p ≤
              C0 * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
          (C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (regionIIV n c Λ uIn) r p ∧
            partialV (regionIIV n c Λ uIn) r p ≤ C0 * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          (C0⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C0 * |p.1| ^ (c ^ 2)) ∧
          |partialU (regionIIV n c Λ uIn) r p + 1 / 2| ≤ C0 * |p.1| ^ 2 ∧
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) r) p| ≤ C0 * |p.1| ^ (c ^ 2 + 1)) ∧
        ∃ r0 ru0 : ℝ × ℝ → ℝ,
          ContinuousOn r0 ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          ContinuousOn ru0 ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          EqOn r0 r ((regionIIV n c Λ uIn)) ∧
          EqOn ru0 (partialU ((regionIIV n c Λ uIn)) r) ((regionIIV n c Λ uIn)) ∧
          ∀ p ∈ coneC0Minus uIn,
            (C0⁻¹ * |p.1| ≤ r0 p ∧ r0 p ≤ C0 * |p.1|) ∧
            |ru0 p + 1 / 2| ≤ C0 * |p.1| ^ 2)

variable (hRiiC0X :
        0 < C0 ∧
        ∃ r0 γ0 h0 Ω0 q0 : ℝ × ℝ → ℝ,
          EqOn r0 r (regionIIV n c Λ uIn) ∧
          ContinuousOn γ0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧ ContinuousOn h0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
          ContinuousOn Ω0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧ ContinuousOn q0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
          EqOn γ0 (fun p => Ω2 p / partialV (regionIIV n c Λ uIn) r p) (regionIIV n c Λ uIn) ∧ EqOn h0 (partialV (regionIIV n c Λ uIn) r) (regionIIV n c Λ uIn) ∧
          EqOn Ω0 Ω2 (regionIIV n c Λ uIn) ∧ EqOn q0 (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) r)) (regionIIV n c Λ uIn) ∧
          (∀ p ∈ coneC0Minus uIn, 0 < γ0 p ∧ 0 < h0 p ∧ 0 < Ω0 p) ∧
          (∀ p ∈ (regionIIV n c Λ uIn ∪ coneC0Minus uIn),
            (C0⁻¹ * |p.1| ≤ r0 p ∧ r0 p ≤ C0 * |p.1|) ∧
            (C0⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γ0 p ∧
              γ0 p ≤ C0 * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
            (C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ h0 p ∧
              h0 p ≤ C0 * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
            (C0⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω0 p ∧ Ω0 p ≤ C0 * |p.1| ^ (c ^ 2))))



variable (hScalarFirst :
        0 < C1φ ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          Real.sqrt (r p) * partialV (regionIIV n c Λ uIn) φ p = Real.sqrt (r (uC,p.2)) * partialV (regionIIV n c Λ uIn) φ (uC,p.2) -
            ∫ t in uC..p.1, (1 / (2 * Real.sqrt (r (t,p.2)))) * partialV (regionIIV n c Λ uIn) r (t,p.2) * partialU (regionIIV n c Λ uIn) φ (t,p.2) ∧
          |partialV (regionIIV n c Λ uIn) φ p| ≤ C1φ * (|p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-1/2 : ℝ) + |p.1| ^ (c^2+1)) ∧
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ) p| ≤ C1φ * (|p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-3/2 : ℝ) + |p.1| ^ (c^2))) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) φ) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ)) (regionIIV n c Λ uIn))


variable (hRiiDuphi :
    0 < Cdu ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      |partialU (regionIIV n c Λ uIn) φ p - c/(|p.1|)| ≤ Cdu*|p.1|^(1-alphaC c)) ∧
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialU (regionIIV n c Λ uIn) φ) (regionIIV n c Λ uIn) ∧
      ∀ p ∈ coneC0Minus uIn, |F p - c/(|p.1|)| ≤ Cdu*|p.1|^(1-alphaC c))

include hn hΛ hc huIn hSolSource hRiiC0B hRiiC0X hScalarFirst hRiiDuphi

/-- Mixed-lapse clause of #lapse-second-derivatives, arXiv v1 L.1806--1750:
the source wave equation and complete predecessor conclusions give the
printed two powers and joint continuous extension, with one parameter-only
coefficient. No second-lapse bound or boundary regularity is an input. -/
theorem lapseSecond_mixed_of_sourceInputs :
    let B := 1+|C0|+|1+Cdu|+|C1φ|
    let C := |Λ|/2*B+B^2
    let R := regionIIV n c Λ uIn
    0 < C ∧
    (∀ p ∈ R,
      |partialU R (partialV R (fun q => Real.log (Ω2 q))) p| ≤
        C*(|p.1|^(c^2)+|p.2|^((n:ℝ)-1)*|p.1|^(-3/2:ℝ))) ∧
    ∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (R ∪ coneC0Minus uIn) ∧
      EqOn F (partialU R (partialV R (fun q => Real.log (Ω2 q)))) R := by
  intro B C R
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hb0 : C0 ≤ B := by
    dsimp [B]
    linarith only [le_abs_self C0,abs_nonneg (1+Cdu),abs_nonneg C1φ]
  have hbU : 1+Cdu ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C0,le_abs_self (1+Cdu),abs_nonneg C1φ]
  have hb1 : C1φ ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C0,abs_nonneg (1+Cdu),le_abs_self C1φ]
  have hgeom := Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)
  have hsub : R ⊆ (fun p : ℝ × ℝ => (p.1,coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro p ⟨z,hz,rfl⟩; exact ⟨z,Or.inr hz,rfl⟩
  have hsol := Model2.isDoubleNullSolution_mono hSolSource hsub
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have heq : EqOn (partialU R (partialV R (fun q => Real.log (Ω2 q))))
      (fun p => (Λ/2)*Ω2 p-partialU R φ p*partialV R φ p) R := by
    intro p hp
    have H := (hsol.2.2.2.2.2.2 p hp).2.2.1
    dsimp only
    linarith only [H]
  refine ⟨hC,?_,?_⟩
  · intro p hp
    obtain ⟨hX,hX1,_,_,_,_⟩ := hgeom.2 c hc uIn huIn p hp
    have hO : |Ω2 p| ≤ B*|p.1|^(c^2) := by
      rw [abs_of_pos (hsol.2.2.2.2.2.1 p hp)]
      exact (hRiiC0B.2.1 p hp).2.2.2.1.2.trans (mul_le_mul_of_nonneg_right hb0 (by positivity))
    have hcn : |c| ≤ 1 := by
      have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
      have H : c^2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith)
      exact abs_le.2 ⟨by nlinarith only [H],by nlinarith only [H]⟩
    have hα := SmallB151.two_sub_alphaC_mem n hn c hc
    have hpu : |partialU R φ p| ≤ B/|p.1| := by
      have H := (RiiOwnerB.duPhi_bound_of_asymptotic hX hX1 hcn (by linarith only [hα.1])
        hRiiDuphi.1.le (hRiiDuphi.2.1 p hp)).trans
        (mul_le_mul_of_nonneg_right hbU (by positivity))
      simpa only [Real.rpow_neg_one,div_eq_mul_inv] using H
    have hpv : |partialV R φ p| ≤
        B*(|p.2|^((n:ℝ)-1)*|p.1|^(-1/2:ℝ)+|p.1|^(c^2)*|p.1|) := by
      have H := (hScalarFirst.2.1 p hp).2.1.trans (mul_le_mul_of_nonneg_right hb1 (by positivity))
      simpa only [Real.rpow_add_one hX.ne'] using H
    have H := lapse_uv_coefficient_bound (Λ:=Λ) hX hB.le hO hpu hpv
    rw [heq hp]
    have hw : B^2*(|p.2|^((n:ℝ)-1)*|p.1|^(-1/2:ℝ))/|p.1| =
        B^2*(|p.2|^((n:ℝ)-1)*|p.1|^(-3/2:ℝ)) := by
      rw [div_eq_mul_inv,← Real.rpow_neg_one |p.1|,
        show (-3/2:ℝ)=(-1/2)+(-1) by norm_num,Real.rpow_add hX]
      ring
    rw [hw] at H
    apply H.trans
    have hBC : B^2 ≤ C := by
      dsimp [C]
      exact le_add_of_nonneg_left (by positivity)
    have HH := mul_le_mul_of_nonneg_right hBC
      (show 0 ≤ |p.2|^((n:ℝ)-1)*|p.1|^(-3/2:ℝ) by positivity)
    dsimp only [C] at HH ⊢
    nlinarith only [HH]
  · obtain ⟨_,_,γ0,rv0,Ω0,q0,_,_,_,hΩc,_,_,_,hΩe,_⟩ := hRiiC0X
    obtain ⟨pu0,hpuc,hpue,_⟩ := hRiiDuphi.2.2
    obtain ⟨pv0,puv0,hpvc,_,hpve,_⟩ := hScalarFirst.2.2
    refine ⟨fun p => (Λ/2)*Ω0 p-pu0 p*pv0 p,
      (hΩc.const_mul (Λ/2)).sub (hpuc.mul hpvc),?_⟩
    intro p hp
    dsimp only
    rw [hΩe hp,hpue hp,hpve hp]
    exact (heq hp).symm

end SourceContracts

end CriticalCollapse.RiiOwnerC
