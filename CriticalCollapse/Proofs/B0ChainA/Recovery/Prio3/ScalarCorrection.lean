module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.SourceC0Contracts
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarCorrectionSource
public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarClosedSource

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set MeasureTheory Filter Topology RiiOwnerC

/-- Actual lower-jet contribution to P:main-proposition-region-ii#dV3-phi
(arXiv v1 L.1846). All lower source exports are instantiated internally on the
caller's fields, giving the correction bound and continuous extension with
one coefficient before both signs, time and fields. Standing A is universal.
This is a correction contribution, not a full-node claim. -/
theorem scalarThird_correction_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let R := regionIIV n c Λ uIn
      let ρ : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      let g := fun p => (ρ p)^(-1/2:ℝ)*partialV R ρ p*partialV R (partialV R Φ) p +
        ((1/2:ℝ)*(ρ p)^(-1/2:ℝ)*partialV R (partialV R ρ) p -
          (1/4:ℝ)*(ρ p)^(-3/2:ℝ)*(partialV R ρ p)^2)*partialV R Φ p
      (∀ p ∈ R,
        |g p| ≤ C*(|p.1|^(3*c^2+7/2)+|p.2|^(2*(n:ℝ)-3)*
          |uCurve c Λ (-|p.2|^(2*n))|^(-1:ℝ) +
          |p.1|^(c^2+3/2)*|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ))) ∧
      ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (R ∪ coneC0Minus uIn) ∧ EqOn G g R := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨UR,hUR,C2r,hC2r,HR⟩ := RiiOwnerB.radiusSecond_of_centerData n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1φ,hC1φ,H1⟩ := RiiOwnerB.dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2φ,hC2φ,H2⟩ := RiiOwnerB.dV2Phi_of_centerData n hn Λ hΛ A hA
  let K := Classical.choose (regionII_monomial_geometry n hn Λ hΛ)
  let B := 1+|C0|+|(C0⁻¹)^(-1/2:ℝ)|+|(C0⁻¹)^(-3/2:ℝ)|+
    |C2r|+|C1φ|+|C2φ*(C0⁻¹)^(-1/2:ℝ)|
  let C := B^4*18*(1+K)^(6*(n:ℝ))
  have hK := (Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)).1
  have hC : 0 < C := by dsimp [C,B]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UR,U1,U2] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve R ρ Φ g
  have huIn1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1,HU UR (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith [huIn.1,HU U1 (by simp)],huIn.2⟩
  have hu2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith [huIn.1,HU U2 (by simp)],huIn.2⟩
  obtain ⟨hRiiC0B,hRiiC0X⟩ := HC c hc uIn huC Ω r φ hSol hData hCurve
  have HR' := HR c hc uIn huR Ω r φ hSol hData hCurve
  have H1' := H1 c hc uIn hu1 Ω r φ hSol hData hCurve
  have H2' := H2 c hc uIn hu2 Ω r φ hSol hData hCurve
  have hRadiusSecond :
    0 < C2r ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) ρ) p| ≤ C2r *
            (|p.1| ^ (2*c^2+3) + |p.1| ^ (c^2+2) * |p.2| ^ ((n:ℝ)-1) *
              |uCurve c Λ (-|p.2| ^ (2*n))| ^ (-1/2 : ℝ) + |p.2| ^ (2*(n:ℝ)-2)) ∧
          |partialU (regionIIV n c Λ uIn) (partialU (regionIIV n c Λ uIn) ρ) p| ≤ C2r * |p.1|) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) ρ)) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialU (regionIIV n c Λ uIn) ρ)) (regionIIV n c Λ uIn) := by
    obtain ⟨F,G,hF,eF,hG,eG⟩ := HR'.2
    refine ⟨hC2r,?_,F,G,hF,hG,eF,eG⟩
    intro p hp
    simpa only [mul_assoc,neg_div] using HR'.1 p hp
  have hScalarFirst :
    0 < C1φ ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          Real.sqrt (ρ p) * partialV (regionIIV n c Λ uIn) Φ p = Real.sqrt (ρ (uC,p.2)) * partialV (regionIIV n c Λ uIn) Φ (uC,p.2) -
            ∫ t in uC..p.1, (1 / (2 * Real.sqrt (ρ (t,p.2)))) * partialV (regionIIV n c Λ uIn) ρ (t,p.2) * partialU (regionIIV n c Λ uIn) Φ (t,p.2) ∧
          |partialV (regionIIV n c Λ uIn) Φ p| ≤ C1φ * (|p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-1/2 : ℝ) + |p.1| ^ (c^2+1)) ∧
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ) p| ≤ C1φ * (|p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-3/2 : ℝ) + |p.1| ^ (c^2))) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) Φ) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ)) (regionIIV n c Λ uIn) := by
    obtain ⟨F,G,hF,eF,hG,eG⟩ := H1'.2.2
    refine ⟨hC1φ,?_,F,G,hF,hG,eF,eG⟩
    intro p hp
    simpa only [neg_div] using And.intro (H1'.1 p hp) (H1'.2.1 p hp)
  have hScalarSecond :
    0 < C2φ ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (ρ q) * partialV (regionIIV n c Λ uIn) Φ q) p =
            partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (ρ q) * partialV (regionIIV n c Λ uIn) Φ q) (uC,p.2) -
              ∫ t in uC..p.1, partialV (regionIIV n c Λ uIn)
                (fun q => (1/(2*Real.sqrt (ρ q))) * partialV (regionIIV n c Λ uIn) ρ q * partialU (regionIIV n c Λ uIn) Φ q) (t,p.2) ∧
          |partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (ρ q) * partialV (regionIIV n c Λ uIn) Φ q) (uC,p.2)| ≤ C2φ * |p.2| ^ ((n:ℝ)-2) ∧
          |Real.sqrt (ρ p) * partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ) p| ≤ C2φ *
            (|p.2| ^ ((n:ℝ)-2) + |p.1| ^ (2*c^2+5/2)) ∧
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ)) p| ≤ C2φ *
            (|p.1| ^ (-3/2 : ℝ) * |p.2| ^ ((n:ℝ)-2) + |p.1| ^ (2*c^2+1))) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ)) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ))) (regionIIV n c Λ uIn) := by
    obtain ⟨F,G,hF,eF,hG,eG⟩ := H2'.2.2.2.2
    refine ⟨hC2φ,?_,F,G,hF,hG,eF,eG⟩
    intro p hp
    simpa only [neg_div] using And.intro (H2'.1 p hp)
      (And.intro (H2'.2.1 p hp) (H2'.2.2.2.1 p hp))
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
  have hrpos : ∀ p ∈ R, 0 < ρ p := by
    intro p hp
    exact (mul_pos (inv_pos.2 hRiiC0B.1) (hgeom.2 c hc uIn huIn1 p hp).1).trans_le
      (hRiiC0B.2.1 p hp).1.1
  have hB0 : 0 < B := by linarith only [hB]
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨hX,hX1,hY,hm,hmX,hcurve⟩ := hgeom.2 c hc uIn huIn1 p hp
    let X := |p.1|
    let Y := |p.2|
    let m := |uCurve c Λ (-|p.2|^(2*n))|
    have hinv (a : ℝ) (ha : a ≤ 0) (hb : (C0⁻¹)^a ≤ B) : |(ρ p)^a| ≤ B*X^a := by
      rw [abs_of_nonneg (Real.rpow_nonneg (hrpos p hp).le _)]
      have H := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.2 hRiiC0B.1) hX)
        (hRiiC0B.2.1 p hp).1.1 ha
      rw [Real.mul_rpow (inv_pos.2 hRiiC0B.1).le hX.le] at H
      exact H.trans (mul_le_mul_of_nonneg_right hb (by positivity))
    have hrv : |partialV R ρ p| ≤ B*(X^(c^2+2)+Y^(2*(n:ℝ)-1)) := by
      have H := (hRiiC0B.2.1 p hp).2.2.1
      have hpos : 0 < partialV R ρ p := (by positivity :
        0 < C0⁻¹*(X^(c^2+2)+Y^(2*(n:ℝ)-1))).trans_le H.1
      rw [abs_of_pos hpos]
      exact H.2.trans (mul_le_mul_of_nonneg_right hb0 (by positivity))
    have hrvv : |partialV R (partialV R ρ) p| ≤
        B*(X^(2*c^2+3)+X^(c^2+2)*Y^((n:ℝ)-1)*m^(-1/2:ℝ)+Y^(2*(n:ℝ)-2)) :=
      (hRadiusSecond.2.1 p hp).1.trans (mul_le_mul_of_nonneg_right hb2r (by positivity))
    have hpv : |partialV R Φ p| ≤ B*(X^(c^2+1)+X^(-1/2:ℝ)*Y^((n:ℝ)-1)) := by
      have H := (hScalarFirst.2.1 p hp).2.1.trans (mul_le_mul_of_nonneg_right hb1 (by positivity))
      convert H using 1; ring
    have hpvv : |partialV R (partialV R Φ) p| ≤ B*(X^(2*c^2+2)+X^(-1/2:ℝ)*Y^((n:ℝ)-2)) := by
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
    have HW := scalarThird_correction_weights (K:=K) (X:=X) (Y:=Y) (m:=m) (n:ℝ) (by exact_mod_cast hn)
      hX hX1 hY hm hmX hK hcurve
    simp only [← hc] at HW
    have HH := HP.trans (mul_le_mul_of_nonneg_left HW (show 0 ≤ B^4 by positivity))
    simpa only [C,g,mul_assoc] using HH
  · obtain ⟨r0,ru0,hrc,_,hre,_,hrbd⟩ := hRiiC0B.2.2
    obtain ⟨_,_,γ0,rv0,Ω0,q0,_,_,hrvc,_,_,_,hrve,_⟩ := hRiiC0X
    obtain ⟨rvv0,ruu0,hrvvc,_,hrvve,_⟩ := hRadiusSecond.2.2
    obtain ⟨pv0,puv0,hpvc,_,hpve,_⟩ := hScalarFirst.2.2
    obtain ⟨pvv0,puvv0,hpvvc,_,hpvve,_⟩ := hScalarSecond.2.2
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

end CriticalCollapse.B0ChainARecovery.Prio3
