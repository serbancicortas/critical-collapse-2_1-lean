module

public import CriticalCollapse.Proofs.RiiOwnerC.LapseSecondBounds
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory Filter Topology
open scoped ContDiff

section SourceContracts

variable (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
  (C0 Cv C1φ C2φ Cdu : ℝ)
  (c : ℝ) (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
  (uIn : ℝ) (huIn : uIn ∈ Ico (-1 : ℝ) 0)
  (Ω2 r φ Ω2I : ℝ × ℝ → ℝ)

variable (hSolSource : IsDoubleNullSolution 2 Λ ((fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' (regionI c Λ uIn ∪ regionII c Λ uIn)) Ω2 r φ)

variable (hRiiSm : ContDiffOn ℝ ∞ Ω2 ((fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' (regionI c Λ uIn ∪ regionII c Λ uIn)) ∧ ContDiffOn ℝ ∞ r ((fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' (regionI c Λ uIn ∪ regionII c Λ uIn)) ∧ ContDiffOn ℝ ∞ φ ((fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' (regionI c Λ uIn ∪ regionII c Λ uIn)))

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


variable (hLapseV :
        0 < Cv ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let l := fun q => Real.log (Ω2 q)
          let uC := uCurve c Λ (-|p.2| ^ (2 * n))
          partialV (regionIIV n c Λ uIn) l p = partialV (regionIIV n c Λ uIn) l (uC, p.2) +
            ∫ t in uC..p.1, (Λ / 2) * Ω2 (t, p.2) - partialU (regionIIV n c Λ uIn) φ (t, p.2) * partialV (regionIIV n c Λ uIn) φ (t, p.2) ∧
          |partialV (regionIIV n c Λ uIn) l p| + |partialV (regionIIV n c Λ uIn) l (uC, p.2)| ≤
            Cv * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (n - 1) * |uC| ^ (-1 / 2 : ℝ))) ∧
        (∀ p ∈ regionI c Λ uIn,
          Real.log ((2 * (n : ℝ)) * |p.2| ^ (c ^ 2) * Ω2I p) =
            4 * c ^ 2 * Real.log (1 + Real.sqrt (p.2 / p.1)) +
              (Real.log (Ω2I p) - Real.log (GarfExact.lapse c p)) +
              Real.log (2 * (n : ℝ) * (4 : ℝ) ^ (-2 * c ^ 2) * |p.1| ^ (c ^ 2)) ∧
          |partialV (regionI c Λ uIn)
              (fun q => Real.log ((2 * (n : ℝ)) * |q.2| ^ (c ^ 2) * Ω2I q)) p| ≤
            Cv * |p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-1 / 2 : ℝ)) ∧
        ∃ F : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          EqOn F (partialV ((regionIIV n c Λ uIn)) (fun p => Real.log (Ω2 p)))
            ((regionIIV n c Λ uIn)))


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

variable (hScalarSecond :
        0 < C2φ ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (r q) * partialV (regionIIV n c Λ uIn) φ q) p =
            partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (r q) * partialV (regionIIV n c Λ uIn) φ q) (uC,p.2) -
              ∫ t in uC..p.1, partialV (regionIIV n c Λ uIn)
                (fun q => (1/(2*Real.sqrt (r q))) * partialV (regionIIV n c Λ uIn) r q * partialU (regionIIV n c Λ uIn) φ q) (t,p.2) ∧
          |partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (r q) * partialV (regionIIV n c Λ uIn) φ q) (uC,p.2)| ≤ C2φ * |p.2| ^ ((n:ℝ)-2) ∧
          |Real.sqrt (r p) * partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ) p| ≤ C2φ *
            (|p.2| ^ ((n:ℝ)-2) + |p.1| ^ (2*c^2+5/2)) ∧
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ)) p| ≤ C2φ *
            (|p.1| ^ (-3/2 : ℝ) * |p.2| ^ ((n:ℝ)-2) + |p.1| ^ (2*c^2+1))) ∧
        Tendsto (fun V : ℝ => partialV ((regionIIV n c Λ uIn))
          (fun q => Real.sqrt (r q) * partialV ((regionIIV n c Λ uIn)) φ q)
            (uCurve c Λ (-|V| ^ (2*n)), V)) (𝓝[<] 0) (𝓝 0) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ)) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ))) (regionIIV n c Λ uIn))


variable (hRiiDuphi :
    0 < Cdu ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      |partialU (regionIIV n c Λ uIn) φ p - c/(|p.1|)| ≤ Cdu*|p.1|^(1-alphaC c)) ∧
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialU (regionIIV n c Λ uIn) φ) (regionIIV n c Λ uIn) ∧
      ∀ p ∈ coneC0Minus uIn, |F p - c/(|p.1|)| ≤ Cdu*|p.1|^(1-alphaC c))

include hn hΛ hc huIn hSolSource hRiiSm hRiiC0B hRiiC0X hLapseV
  hScalarFirst hScalarSecond hRiiDuphi

/-- Source assembly for #lapse-second-derivatives, arXiv v1 L.1811--1754:
all actual differentiated lapse-source coefficients satisfy the five-monomial
bound and extend jointly to the limiting cone. Each named input retains its
complete predecessor conclusion. -/
theorem lapseSecond_source_estimate :
    let B := 1+|Λ/2|+|C0|+|Cv|+|1+Cdu|+|C1φ|+|C2φ*(C0⁻¹)^(-1/2:ℝ)|
    let R := regionIIV n c Λ uIn
    let g := fun p => (Λ/2)*partialV R Ω2 p -
      partialU R (partialV R φ) p * partialV R φ p -
      partialU R φ p * partialV R (partialV R φ) p
    (∀ p ∈ R, let X := |p.1|; let Y := |p.2|;
      let m := |uCurve c Λ (-|p.2|^(2*n))|;
      |g p| ≤ 3*B^3*(X^(2*c^2+1) + X^(c^2)*Y^((n:ℝ)-1)*m^(-1/2:ℝ) +
        X^(-2:ℝ)*Y^(2*(n:ℝ)-2) + 2*X^(c^2-1/2)*Y^((n:ℝ)-1) +
        X^(-3/2:ℝ)*Y^((n:ℝ)-2))) ∧
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (R ∪ coneC0Minus uIn) ∧ EqOn G g R := by
  intro B R g
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg (Λ/2),abs_nonneg C0,abs_nonneg Cv,
      abs_nonneg (1+Cdu),abs_nonneg C1φ,abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hbL : |Λ/2| ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C0,abs_nonneg Cv,
      abs_nonneg (1+Cdu),abs_nonneg C1φ,abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hb0 : C0 ≤ B := by
    dsimp [B]
    linarith only [le_abs_self C0,abs_nonneg (Λ/2),
      abs_nonneg Cv,abs_nonneg (1+Cdu),abs_nonneg C1φ,abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hbV : Cv ≤ B := by
    dsimp [B]
    linarith only [le_abs_self Cv,abs_nonneg (Λ/2),
      abs_nonneg C0,abs_nonneg (1+Cdu),abs_nonneg C1φ,abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hbU : 1+Cdu ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (1+Cdu),abs_nonneg (Λ/2),
      abs_nonneg C0,abs_nonneg Cv,abs_nonneg C1φ,abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hb1 : C1φ ≤ B := by
    dsimp [B]
    linarith only [le_abs_self C1φ,abs_nonneg (Λ/2),
      abs_nonneg C0,abs_nonneg Cv,abs_nonneg (1+Cdu),abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hb2 : C2φ*(C0⁻¹)^(-1/2:ℝ) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (C2φ*(C0⁻¹)^(-1/2:ℝ)),abs_nonneg (Λ/2),
      abs_nonneg C0,abs_nonneg Cv,abs_nonneg (1+Cdu),abs_nonneg C1φ]
  have hgeom := Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)
  have hsub : R ⊆ (fun p : ℝ × ℝ => (p.1, coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro p ⟨z,hz,rfl⟩; exact ⟨z,Or.inr hz,rfl⟩
  have hsol := Model2.isDoubleNullSolution_mono
    (solution_all_orders hSolSource hRiiSm 3 (by omega)) hsub
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hΩv (p : ℝ × ℝ) (hp : p ∈ R) : partialV R Ω2 p =
      Ω2 p * partialV R (fun q => Real.log (Ω2 q)) p := by
    rw [GT03.partialV_log (hsol.2.1 p hp)
      (hsol.2.2.1.differentiableOn (by norm_num) p hp) (hsol.2.2.2.2.2.1 p hp).ne']
    field_simp [(hsol.2.2.2.2.2.1 p hp).ne']
  refine ⟨?_,?_⟩
  · intro p hp X Y m
    obtain ⟨hX,hX1,hY,hm,_,_⟩ := hgeom.2 c hc uIn huIn p hp
    have hOp := hsol.2.2.2.2.2.1 p hp
    have hO : |Ω2 p| ≤ B*X^(c^2) := by
      rw [abs_of_pos hOp]
      exact (hRiiC0B.2.1 p hp).2.2.2.1.2.trans (mul_le_mul_of_nonneg_right hb0 (by positivity))
    have hlv : |partialV R (fun q => Real.log (Ω2 q)) p| ≤
        B*(X^(c^2+1)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)) := by
      have H := (hLapseV.2.1 p hp).2
      have he : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [← Real.rpow_natCast |p.2| (n-1),he] at H
      exact (le_trans (le_add_of_nonneg_right (abs_nonneg _)) H).trans
        (mul_le_mul_of_nonneg_right hbV (by positivity))
    have hcn : |c| ≤ 1 := by
      have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
      have H : c^2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith)
      exact abs_le.2 ⟨by nlinarith only [H],by nlinarith only [H]⟩
    have hα := SmallB151.two_sub_alphaC_mem n hn c hc
    have hpu : |partialU R φ p| ≤ B*X^(-1:ℝ) :=
      (RiiOwnerB.duPhi_bound_of_asymptotic hX hX1 hcn (by linarith only [hα.1])
        hRiiDuphi.1.le (hRiiDuphi.2.1 p hp)).trans
        (mul_le_mul_of_nonneg_right hbU (by positivity))
    have hpv : |partialV R φ p| ≤ B*(X^(c^2+1)+Y^((n:ℝ)-1)*X^(-1/2:ℝ)) := by
      have H := (hScalarFirst.2.1 p hp).2.1.trans (mul_le_mul_of_nonneg_right hb1 (by positivity))
      convert H using 1; ring
    have hpuv : |partialU R (partialV R φ) p| ≤ B*(X^(c^2)+Y^((n:ℝ)-1)*X^(-3/2:ℝ)) := by
      have H := (hScalarFirst.2.1 p hp).2.2.trans (mul_le_mul_of_nonneg_right hb1 (by positivity))
      convert H using 1; ring
    have hpvv : |partialV R (partialV R φ) p| ≤
        B*(X^(2*c^2+2)+Y^((n:ℝ)-2)*X^(-1/2:ℝ)) := by
      have H := unweight_sqrt_bound hX (inv_pos.2 hRiiC0B.1)
        (hRiiC0B.2.1 p hp).1.1 (hScalarSecond.2.1 p hp).2.2.1
      have he : (C0⁻¹)^(-1/2:ℝ)*X^(-1/2:ℝ)*
          (C2φ*(Y^((n:ℝ)-2)+X^(2*c^2+5/2))) =
          (C2φ*(C0⁻¹)^(-1/2:ℝ))*(X^(2*c^2+2)+Y^((n:ℝ)-2)*X^(-1/2:ℝ)) := by
        rw [show 2*c^2+5/2 = (2*c^2+2)+(1/2:ℝ) by ring,Real.rpow_add hX]
        have hx : X^(-1/2:ℝ)*X^(1/2:ℝ)=1 := by rw [← Real.rpow_add hX]; norm_num
        linear_combination (C2φ*(C0⁻¹)^(-1/2:ℝ)*X^(2*c^2+2))*hx
      rw [he] at H
      exact H.trans (mul_le_mul_of_nonneg_right hb2 (by positivity))
    dsimp only [g]
    rw [hΩv p hp]
    convert lapseSecond_polynomial_bound (L:=Λ/2) hB hX hY hm hbL hO hlv hpu hpv hpuv hpvv using 1; ring_nf
  · obtain ⟨_,_,γ0,rv0,Ω0,q0,_,_,_,hΩc,_,_,_,hΩe,_⟩ := hRiiC0X
    obtain ⟨lv0,hlvc,hlve⟩ := hLapseV.2.2.2
    obtain ⟨pu0,hpuc,hpue,_⟩ := hRiiDuphi.2.2
    obtain ⟨pv0,puv0,hpvc,hpuvc,hpve,hpuve⟩ := hScalarFirst.2.2
    obtain ⟨pvv0,puvv0,hpvvc,_,hpvve,_⟩ := hScalarSecond.2.2.2
    refine ⟨fun p => (Λ/2)*Ω0 p*lv0 p-puv0 p*pv0 p-pu0 p*pvv0 p,
      (((hΩc.const_mul (Λ/2)).mul hlvc).sub (hpuvc.mul hpvc)).sub (hpuc.mul hpvvc),?_⟩
    intro p hp
    dsimp only [g]
    rw [hΩe hp,hlve hp,hpue hp,hpve hp,hpuve hp,hpvve hp,hΩv p hp]
    ring

end SourceContracts

end CriticalCollapse.RiiOwnerC
