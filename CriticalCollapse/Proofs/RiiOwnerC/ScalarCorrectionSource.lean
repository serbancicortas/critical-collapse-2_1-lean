module

public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdCorrection
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdWeighted
public import CriticalCollapse.Proofs.RiiOwnerC.RadialPolynomialBounds
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory Filter Topology

section SourceContracts

variable (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
  (C0 C1φ C2r C2φ : ℝ)
  (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n))
  (uIn : ℝ) (huIn : uIn ∈ Ico (-1:ℝ) 0) (Ω2 r φ : ℝ × ℝ → ℝ)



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

variable (hRadiusSecond :
        0 < C2r ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) r) p| ≤ C2r *
            (|p.1| ^ (2*c^2+3) + |p.1| ^ (c^2+2) * |p.2| ^ ((n:ℝ)-1) *
              |uCurve c Λ (-|p.2| ^ (2*n))| ^ (-1/2 : ℝ) + |p.2| ^ (2*(n:ℝ)-2)) ∧
          |partialU (regionIIV n c Λ uIn) (partialU (regionIIV n c Λ uIn) r) p| ≤ C2r * |p.1|) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) r)) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialU (regionIIV n c Λ uIn) r)) (regionIIV n c Λ uIn))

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


include hn hΛ hc huIn hRiiC0B hRiiC0X hRadiusSecond hScalarFirst hScalarSecond

/-- Actual lower-jet correction in #dV3-phi, arXiv v1 L.1846:
the complete earlier predecessor conclusions give the exact three-weight
bound and joint continuous extension of the correction in the weighted
reconstruction identity. No weighted trace or third-scalar bound is assumed.
The single coefficient precedes both canonical signs, fields and points. -/
theorem scalarThird_correction_of_sourceInputs :
    let K := Classical.choose (regionII_monomial_geometry n hn Λ hΛ)
    let B := 1+|C0|+|(C0⁻¹)^(-1/2:ℝ)|+|(C0⁻¹)^(-3/2:ℝ)|+
      |C2r|+|C1φ|+|C2φ*(C0⁻¹)^(-1/2:ℝ)|
    let C := B^4*18*(1+K)^(6*(n:ℝ))
    let R := regionIIV n c Λ uIn
    let g := fun p => (r p)^(-1/2:ℝ)*partialV R r p*partialV R (partialV R φ) p +
      ((1/2:ℝ)*(r p)^(-1/2:ℝ)*partialV R (partialV R r) p -
        (1/4:ℝ)*(r p)^(-3/2:ℝ)*(partialV R r p)^2)*partialV R φ p
    0 < C ∧
    (∀ p ∈ R,
      |g p| ≤ C*(|p.1|^(3*c^2+7/2)+|p.2|^(2*(n:ℝ)-3)*
        |uCurve c Λ (-|p.2|^(2*n))|^(-1:ℝ) +
        |p.1|^(c^2+3/2)*|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ))) ∧
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (R ∪ coneC0Minus uIn) ∧ EqOn G g R := by
  intro K B C R g
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C0,abs_nonneg ((C0⁻¹)^(-1/2:ℝ)),
      abs_nonneg ((C0⁻¹)^(-3/2:ℝ)),abs_nonneg C2r,abs_nonneg C1φ,
      abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hb0 : C0 ≤ B := by
    dsimp [B]
    linarith only [le_abs_self C0,abs_nonneg ((C0⁻¹)^(-1/2:ℝ)),
      abs_nonneg ((C0⁻¹)^(-3/2:ℝ)),abs_nonneg C2r,abs_nonneg C1φ,
      abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hbi1 : (C0⁻¹)^(-1/2:ℝ) ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C0,le_abs_self ((C0⁻¹)^(-1/2:ℝ)),
      abs_nonneg ((C0⁻¹)^(-3/2:ℝ)),abs_nonneg C2r,abs_nonneg C1φ,
      abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hbi3 : (C0⁻¹)^(-3/2:ℝ) ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C0,abs_nonneg ((C0⁻¹)^(-1/2:ℝ)),
      le_abs_self ((C0⁻¹)^(-3/2:ℝ)),abs_nonneg C2r,abs_nonneg C1φ,
      abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hb2r : C2r ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C0,abs_nonneg ((C0⁻¹)^(-1/2:ℝ)),
      abs_nonneg ((C0⁻¹)^(-3/2:ℝ)),le_abs_self C2r,abs_nonneg C1φ,
      abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hb1 : C1φ ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C0,abs_nonneg ((C0⁻¹)^(-1/2:ℝ)),
      abs_nonneg ((C0⁻¹)^(-3/2:ℝ)),abs_nonneg C2r,le_abs_self C1φ,
      abs_nonneg (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hb2 : C2φ*(C0⁻¹)^(-1/2:ℝ) ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C0,abs_nonneg ((C0⁻¹)^(-1/2:ℝ)),
      abs_nonneg ((C0⁻¹)^(-3/2:ℝ)),abs_nonneg C2r,abs_nonneg C1φ,
      le_abs_self (C2φ*(C0⁻¹)^(-1/2:ℝ))]
  have hgeom := Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)
  have hK : 0 < K := hgeom.1
  have hC0 : 0 < C0 := hRiiC0B.1
  have hrpos : ∀ p ∈ R, 0 < r p := by
    intro p hp
    exact (mul_pos (inv_pos.2 hRiiC0B.1) (hgeom.2 c hc uIn huIn p hp).1).trans_le
      (hRiiC0B.2.1 p hp).1.1
  have hB0 : 0 < B := by linarith only [hB]
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨hC,?_,?_⟩
  · intro p hp
    obtain ⟨hX,hX1,hY,hm,hmX,hcurve⟩ := hgeom.2 c hc uIn huIn p hp
    let X := |p.1|
    let Y := |p.2|
    let m := |uCurve c Λ (-|p.2|^(2*n))|
    have hinv (a : ℝ) (ha : a ≤ 0) (hb : (C0⁻¹)^a ≤ B) : |(r p)^a| ≤ B*X^a := by
      rw [abs_of_nonneg (Real.rpow_nonneg (hrpos p hp).le _)]
      have H := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.2 hRiiC0B.1) hX)
        (hRiiC0B.2.1 p hp).1.1 ha
      rw [Real.mul_rpow (inv_pos.2 hRiiC0B.1).le hX.le] at H
      exact H.trans (mul_le_mul_of_nonneg_right hb (by positivity))
    have hrv : |partialV R r p| ≤ B*(X^(c^2+2)+Y^(2*(n:ℝ)-1)) := by
      have H := (hRiiC0B.2.1 p hp).2.2.1
      have hpos : 0 < partialV R r p := (by positivity :
        0 < C0⁻¹*(X^(c^2+2)+Y^(2*(n:ℝ)-1))).trans_le H.1
      rw [abs_of_pos hpos]
      exact H.2.trans (mul_le_mul_of_nonneg_right hb0 (by positivity))
    have hrvv : |partialV R (partialV R r) p| ≤
        B*(X^(2*c^2+3)+X^(c^2+2)*Y^((n:ℝ)-1)*m^(-1/2:ℝ)+Y^(2*(n:ℝ)-2)) :=
      (hRadiusSecond.2.1 p hp).1.trans (mul_le_mul_of_nonneg_right hb2r (by positivity))
    have hpv : |partialV R φ p| ≤ B*(X^(c^2+1)+X^(-1/2:ℝ)*Y^((n:ℝ)-1)) := by
      have H := (hScalarFirst.2.1 p hp).2.1.trans (mul_le_mul_of_nonneg_right hb1 (by positivity))
      convert H using 1; ring
    have hpvv : |partialV R (partialV R φ) p| ≤ B*(X^(2*c^2+2)+X^(-1/2:ℝ)*Y^((n:ℝ)-2)) := by
      have H := unweight_sqrt_bound hX (inv_pos.2 hRiiC0B.1)
        (hRiiC0B.2.1 p hp).1.1 (hScalarSecond.2.1 p hp).2.2.1
      have he : (C0⁻¹)^(-1/2:ℝ)*X^(-1/2:ℝ)*
          (C2φ*(Y^((n:ℝ)-2)+X^(2*c^2+5/2))) =
          (C2φ*(C0⁻¹)^(-1/2:ℝ))*(X^(2*c^2+2)+X^(-1/2:ℝ)*Y^((n:ℝ)-2)) := by
        rw [show 2*c^2+5/2=(2*c^2+2)+(1/2:ℝ) by ring,Real.rpow_add hX]
        have hx : X^(-1/2:ℝ)*X^(1/2:ℝ)=1 := by rw [← Real.rpow_add hX]; norm_num
        linear_combination (C2φ*(C0⁻¹)^(-1/2:ℝ)*X^(2*c^2+2))*hx
      rw [he] at H
      exact H.trans (mul_le_mul_of_nonneg_right hb2 (by positivity))
    have HP := scalarThird_correction_polynomial hB
      (by positivity : 0 ≤ X^(-1/2:ℝ)) (by positivity : 0 ≤ X^(-3/2:ℝ))
      (by positivity : 0 ≤ X^(c^2+2)+Y^(2*(n:ℝ)-1))
      (by positivity : 0 ≤ X^(2*c^2+3)+X^(c^2+2)*Y^((n:ℝ)-1)*m^(-1/2:ℝ)+Y^(2*(n:ℝ)-2))
      (by positivity : 0 ≤ X^(c^2+1)+X^(-1/2:ℝ)*Y^((n:ℝ)-1))
      (by positivity : 0 ≤ X^(2*c^2+2)+X^(-1/2:ℝ)*Y^((n:ℝ)-2))
      (hinv (-1/2) (by norm_num) hbi1) (hinv (-3/2) (by norm_num) hbi3) hrv hrvv hpv hpvv
    have HW := scalarThird_correction_weights (n:ℝ) (by exact_mod_cast hn)
      hX hX1 hY hm hmX hK hcurve
    rw [← hc] at HW
    have HH := HP.trans (mul_le_mul_of_nonneg_left HW (show 0 ≤ B^4 by positivity))
    simpa only [C,g,mul_assoc] using HH
  · obtain ⟨r0,ru0,hrc,_,hre,_,hrbd⟩ := hRiiC0B.2.2
    obtain ⟨_,_,γ0,rv0,Ω0,q0,_,_,hrvc,_,_,_,hrve,_⟩ := hRiiC0X
    obtain ⟨rvv0,ruu0,hrvvc,_,hrvve,_⟩ := hRadiusSecond.2.2
    obtain ⟨pv0,puv0,hpvc,_,hpve,_⟩ := hScalarFirst.2.2
    obtain ⟨pvv0,puvv0,hpvvc,_,hpvve,_⟩ := hScalarSecond.2.2.2
    have hr0pos : ∀ p ∈ R ∪ coneC0Minus uIn, 0 < r0 p := by
      intro p hp
      rcases hp with hp | hp
      · rw [hre hp]; exact hrpos p hp
      · exact (mul_pos (inv_pos.2 hRiiC0B.1) (abs_pos.2 hp.2.1.ne)).trans_le (hrbd p hp).1.1
    have hpow (a : ℝ) : ContinuousOn (fun p => (r0 p)^a) (R ∪ coneC0Minus uIn) :=
      hrc.rpow_const (fun p hp => Or.inl (hr0pos p hp).ne')
    refine ⟨fun p => (r0 p)^(-1/2:ℝ)*rv0 p*pvv0 p+
      ((1/2:ℝ)*(r0 p)^(-1/2:ℝ)*rvv0 p-(1/4:ℝ)*(r0 p)^(-3/2:ℝ)*(rv0 p)^2)*pv0 p,
      (((hpow (-1/2)).mul hrvc).mul hpvvc).add
        (((((hpow (-1/2)).const_mul (1/2)).mul hrvvc).sub
          (((hpow (-3/2)).const_mul (1/4)).mul (hrvc.pow 2))).mul hpvc),?_⟩
    intro p hp
    dsimp only [g]
    rw [hre hp,hrve hp,hrvve hp,hpve hp,hpvve hp]

end SourceContracts

end CriticalCollapse.RiiOwnerC
