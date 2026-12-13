module

public import CriticalCollapse.Proofs.Prio12.FirstStripGeometricBulk
public import CriticalCollapse.Proofs.Prio12.FirstStripEndpointRows
public import CriticalCollapse.Proofs.Prio12.FirstStripOutgoingBulk
public import CriticalCollapse.Proofs.Prio12.FirstStripIncomingRows
public import CriticalCollapse.Proofs.EpsChainB.RealEnergyAbsorption

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory Prio12

/-- Pointwise majorants for the two scalar energy integrands on the
negative power chart. The incoming damping term has a favorable sign. -/
private theorem firstStrip_energyIntegrand_le
    {m a α κ C u v f g fa ga R S F : ℝ}
    (hm₀ : 0 ≤ m) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hκC : κ ≤ C) (hmC : 2*m ≤ C)
    (hu : 0 < u) (hv : 0 < v)
    (bfa : |fa| ≤ C*u⁻¹) (bga : |ga| ≤ C*(u^(-(1/2:ℝ))*v^(m-1)))
    (bR : |R| ≤ C*u^a) (bS : |S| ≤ C*(u^(1-α)*(v^(2*m-1)+u^(a+2)))) :
    let B := 2*m*(u⁻¹*v^(2*m-1))+κ*u^(a+1)
    let cross := |f*g|
    let P₁ := u^(a+1)*cross
    let P₂ := u⁻¹*v^(2*m-1)*cross
    let P₃ := |F*g|
    let P₄ := u^a*g^2
    let P₅ := u^(a-1/2)*v^(m-1)*|g|
    let P₆ := u^(1-α)*v^(2*m-1)*cross+u^(a+3-α)*cross
    let P₇ := u^(-α)*v^(2*m-1)*|g|+u^(a+2-α)*|g|
    let Q₁ := u^(a-1)*cross
    let Q₂ := u^a*|F*f|
    let Q₃ := u^(2*a-1/2)*v^(m-1)*|f|
    let Q₄ := u^(2*a)*cross
    let Q₅ := u^(a+1-α)*v^(2*m-1)*f^2+u^(2*a+3-α)*f^2
    let Q₆ := u^(a-α)*v^(2*m-1)*|f|+u^(2*a+2-α)*|f|
    let T := F+R*(g+ga)+S*(f+fa)
    let A₁ := B*f*g+T*g
    let A₂ := u^a*(-B*f^2+u⁻¹*f*g-T*f)
    let Lout := C*P₁+C*P₂+P₃+C*P₄+C^2*P₅+C*P₆+C^2*P₇
    let Lin := Q₁+Q₂+C^2*Q₃+C*Q₄+C*Q₅+C^2*Q₆
    A₁ ≤ Lout ∧ A₂ ≤ Lin := by
  intro B cross P₁ P₂ P₃ P₄ P₅ P₆ P₇ Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ T A₁ A₂ Lout Lin
  let W := u^(1-α)*(v^(2*m-1)+u^(a+2))
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB' : B ≤ C*(u⁻¹*v^(2*m-1))+C*u^(a+1) := by
    dsimp only [B]
    gcongr
  have hres (x : ℝ) : (F+R*(g+ga)+S*(f+fa))*x ≤
      |F*x|+|R| *(|g|+|ga|)*|x|+|S| *(|f|+|fa|)*|x| := by
    calc
      _ ≤ |(F+R*(g+ga)+S*(f+fa))*x| := le_abs_self _
      _ ≤ _ := by
        rw [add_mul,add_mul]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
          rw [abs_mul,abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)) (abs_nonneg _)
        · rw [abs_mul,abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)) (abs_nonneg _)
  have hout := hres g
  have hin := hres (-f)
  simp only [mul_neg, abs_neg] at hin
  have hout' : T*g ≤ |F*g|+
      C*u^a*(|g|+C*(u^(-(1/2:ℝ))*v^(m-1)))*|g|+
      C*W*(|f|+C*u⁻¹)*|g| := by
    exact hout.trans (by gcongr)
  have hin' : -(T*f) ≤ |F*f|+
      C*u^a*(|g|+C*(u^(-(1/2:ℝ))*v^(m-1)))*|f|+
      C*W*(|f|+C*u⁻¹)*|f| := by
    exact hin.trans (by gcongr)
  have hcross : f*g ≤ cross := le_abs_self _
  have hfirst := mul_le_mul_of_nonneg_right hB' (abs_nonneg (f*g))
  have hsecond := mul_le_mul_of_nonneg_left hcross hB0
  have hmain := mul_le_mul_of_nonneg_left hcross (show 0 ≤ u⁻¹ by positivity)
  have hdrop₂ : -B*f^2 ≤ 0 := by
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hB0 (sq_nonneg _))
  have hpow (i j : ℝ) : u^i*u^j = u^(i+j) := (Real.rpow_add hu _ _).symm
  have hinv : u⁻¹ = u^(-1:ℝ) := (Real.rpow_neg_one _).symm
  have hnegOne (i : ℝ) : u^i*u⁻¹ = u^(i-1) := by
    rw [hinv,hpow,sub_eq_add_neg]
  have habsf : |f| *|f| = f^2 := by rw [← sq_abs]; ring
  have habsg : |g| *|g| = g^2 := by rw [← sq_abs]; ring
  have hOutEq :
      (C*(u⁻¹*v^(2*m-1))+C*u^(a+1))*cross+
      (|F*g|+C*u^a*(|g|+C*(u^(-(1/2:ℝ))*v^(m-1)))*|g|+
      C*W*(|f|+C*u⁻¹)*|g|) = Lout := by
    dsimp only [Lout,P₁,P₂,P₃,P₄,P₅,P₆,P₇,W,cross]
    simp only [abs_mul]
    calc
      _ = C*(u^(a+1)*(|f| *|g|))+C*(u⁻¹*v^(2*m-1)*(|f| *|g|))+
          |F| *|g|+C*(u^a*(|g| *|g|))+
          C^2*((u^a*u^(-(1/2:ℝ)))*v^(m-1)*|g|)+
          C*(u^(1-α)*v^(2*m-1)*(|f| *|g|)+
            (u^(1-α)*u^(a+2))*(|f| *|g|))+
          C^2*((u^(1-α)*u⁻¹)*v^(2*m-1)*|g|+
            ((u^(1-α)*u^(a+2))*u⁻¹)*|g|) := by ring
      _ = _ := by
        rw [habsg,hpow,hpow,hnegOne,hnegOne]
        rw [show a+ -(1/2:ℝ) = a-1/2 by ring, show 1-α+(a+2) = a+3-α by ring,
          show 1-α-1 = -α by ring, show a+3-α-1 = a+2-α by ring]
  have hInEq :
      u^a*(u⁻¹*cross+(|F*f|+
      C*u^a*(|g|+C*(u^(-(1/2:ℝ))*v^(m-1)))*|f|+
      C*W*(|f|+C*u⁻¹)*|f|)) = Lin := by
    dsimp only [Lin,Q₁,Q₂,Q₃,Q₄,Q₅,Q₆,W,cross]
    simp only [abs_mul]
    calc
      _ = (u^a*u⁻¹)*(|f| *|g|)+u^a*(|F| *|f|)+
          C^2*((u^a*u^a*u^(-(1/2:ℝ)))*v^(m-1)*|f|)+
          C*((u^a*u^a)*(|f| *|g|))+
          C*((u^a*u^(1-α))*v^(2*m-1)*(|f| *|f|)+
            ((u^a*u^(1-α))*u^(a+2))*(|f| *|f|))+
          C^2*((u^a*u^(1-α)*u⁻¹)*v^(2*m-1)*|f|+
            ((u^a*u^(1-α)*u^(a+2))*u⁻¹)*|f|) := by ring
      _ = _ := by
        rw [habsf,hnegOne]
        simp only [hpow,hnegOne]
        rw [show a+a+ -(1/2:ℝ) = 2*a-1/2 by ring, show a+a = 2*a by ring,
          show a+(1-α) = a+1-α by ring, show a+1-α+(a+2) = 2*a+3-α by ring,
          show a+1-α-1 = a-α by ring, show 2*a+3-α-1 = 2*a+2-α by ring]
  constructor
  · calc
      A₁ ≤ _ := by
        simpa only [A₁,mul_assoc] using add_le_add (hsecond.trans hfirst) hout'
      _ = Lout := hOutEq
  · calc
      A₂ ≤ u^a*(0+u⁻¹*cross+(|F*f|+
        C*u^a*(|g|+C*(u^(-(1/2:ℝ))*v^(m-1)))*|f|+
        C*W*(|f|+C*u⁻¹)*|f|)) := by
        simpa only [A₂,sub_eq_add_neg,mul_assoc] using
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hdrop₂ hmain) hin')
            (Real.rpow_nonneg hu.le a)
      _ = Lin := by rw [zero_add,hInEq]

/-- A single coefficient dominates the boundary and bulk row constants. -/
private theorem firstStrip_energyCoefficient_bounds {C M N : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    let H := (1+C)^2*(1+4*M+5*N)
    C ≤ H ∧ C*M ≤ H ∧ C^2*M ≤ H ∧ C*(3*N) ≤ H ∧
      C^2*(2*M) ≤ H ∧ 2*N ≤ H ∧ C^2*(4*M) ≤ H := by
  dsimp only
  have hb₁ : 1 ≤ (1+C)^2 := by nlinarith only [hC,sq_nonneg C]
  have hb₂ : C ≤ (1+C)^2 := by nlinarith only [hC,sq_nonneg C]
  have hb₃ : C^2 ≤ (1+C)^2 := by nlinarith only [hC]
  refine ⟨?_,
    mul_le_mul hb₂ (by linarith only [hM,hN]) hM (by positivity),
    mul_le_mul hb₃ (by linarith only [hM,hN]) hM (by positivity),
    mul_le_mul hb₂ (by linarith only [hM,hN]) (by positivity) (by positivity),
    mul_le_mul hb₃ (by linarith only [hM,hN]) (by positivity) (by positivity),
    ?_,
    mul_le_mul hb₃ (by linarith only [hM,hN]) (by positivity) (by positivity)⟩
  · simpa using mul_le_mul hb₂ (show 1 ≤ 1+4*M+5*N by linarith only [hM,hN])
      zero_le_one (by positivity)
  · simpa using mul_le_mul hb₁ (show 2*N ≤ 1+4*M+5*N by linarith only [hM,hN])
      (by positivity) (by positivity)

/-- RR-64-B1 (RR64B-CLOSE §§3.2–3.4): scalar energy improvement on the
real-power first strip, with the source
coefficient and approximate-scalar bounds on its curved past. The boundary
fluxes and the residual integrals have the source powers. The two energy
identities use the outgoing and incoming orders, respectively. The outgoing
energy includes the positive spacetime term moved to the left-hand side. -/
theorem realFirstStrip_scalarEnergyImprovement
    (n Kmax C : ℝ) (hn : 4 ≤ n) (hKmax : 1 ≤ Kmax) (hC : 0 ≤ C) :
    ∃ U > 0, ∀ {m K κ uIn uE : ℝ}, n-0.02 ≤ m → m ≤ n → 0 < K → K ≤ Kmax →
      uE < 0 → 0 ≤ κ → κ ≤ C → 2*m ≤ C →
      let a := RiiEps.squareParameter m
      let α := RiiEps.alphaParameter m
      let β := 2-α
      let d₁ := RiiEps.energyOne m
      let d₂ := RiiEps.energyTwo m
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun V : ℝ => -(|V|/K)^(1/β)
      ∀ p : ℝ × ℝ, p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ VC uE} →
      |p.1| ≤ U →
      let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
      let I := fun F : ℝ × ℝ → ℝ => ∫ z in D, F z ∂(volume.prod volume)
      let B := fun q : ℝ × ℝ => 2*m*(|q.1|⁻¹*|q.2|^(2*m-1))+κ*|q.1|^(a+1)
      ∀ f g fa ga R S F : ℝ × ℝ → ℝ,
      ContinuousOn f D → ContinuousOn g D → ContinuousOn fa D → ContinuousOn ga D →
      ContinuousOn R D → ContinuousOn S D → ContinuousOn F D →
      (∀ q ∈ D, |fa q| ≤ C*|q.1|⁻¹ ∧
        |ga q| ≤ C*(|q.1|^( -(1/2:ℝ))*|q.2|^(m-1)) ∧
        |R q| ≤ C*|q.1|^a ∧
        |S q| ≤ C*(|q.1|^(1-α)*(|q.2|^(2*m-1)+|q.1|^(a+2)))) →
      I (fun q => |q.1|⁻¹*(g q)^2) ≤ |p.1|^d₁ →
      (∀ w ∈ Icc (VC p.1) p.2, (∫ s in p.1..uC w, |s|^a*(f (s,w))^2) ≤ |p.1|^d₂) →
      I (fun q => |F q*g q|) ≤ C*|p.1|^(d₁/2+1+(4*m-1)/(8*m^2)) →
      I (fun q => |q.1|^a*|F q*f q|) ≤ C*|p.1|^(d₂/2+a+2-α) →
      ∀ E₁ E₂ L₁ L₂ : ℝ,
      L₁ ≤ C*|p.1|^(2+(4*m-1)/(4*m^2)) → L₂ ≤ C*|p.1|^((5*m-1)/(2*m^2)) →
      (E₁-L₁ = ∫ w in VC p.1..p.2, ∫ s in p.1..uC w,
        -|s|⁻¹*(g (s,w))^2+B (s,w)*f (s,w)*g (s,w)+
          (F (s,w)+R (s,w)*(g (s,w)+ga (s,w))+S (s,w)*(f (s,w)+fa (s,w)))*g (s,w)) →
      (E₂-L₂ = ∫ s in p.1..uC p.2, ∫ w in VC s..p.2,
        |s|^a*(-B (s,w)*(f (s,w))^2+|s|⁻¹*f (s,w)*g (s,w)-
          (F (s,w)+R (s,w)*(g (s,w)+ga (s,w))+S (s,w)*(f (s,w)+fa (s,w)))*f (s,w))) →
      E₁+I (fun q => |q.1|⁻¹*(g q)^2) ≤ (1/2)*|p.1|^d₁ ∧ E₂ ≤ (1/2)*|p.1|^d₂ := by
  let M := Kmax^(2*n)
  let N := Kmax^(4*n)
  let H := (1+C)^2*(1+4*M+5*N)
  have hM : 0 ≤ M := Real.rpow_nonneg (by linarith only [hKmax]) _
  have hN : 0 ≤ N := Real.rpow_nonneg (by linarith only [hKmax]) _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨U,hU,hAbsorb⟩ := realFirstStrip_energyAbsorption n H hn hH
  refine ⟨min U 1,lt_min hU one_pos,?_⟩
  intro m K κ uIn uE hml hmn hK hKK huE hκ hκC hmC a α β d₁ d₂ VC uC
    p hp hpU D I B f g fa ga R S F hf hg hfa hga hR hS hF hCoeff hA hA₂ hF₁ hF₂
    E₁ E₂ L₁ L₂ hL₁ hL₂ hE₁ hE₂
  have hm := RiiEps.real_parameter_lower hn hml
  have hm₀ : 0 < m := by linarith only [hm]
  have ha : 2*m*(1-a) = 1 := by
    change 2*m*(1-(1-1/(2*m))) = 1
    field_simp; ring
  have haL : 3/4 ≤ a := by
    change 3/4 ≤ 1-1/(2*m)
    have := (div_le_iff₀ (by positivity : 0 < 2*m)).mpr (show (1:ℝ) ≤ (1/4)*(2*m) by linarith only [hm])
    linarith only [this]
  have haU : a < 1 := by
    change 1-1/(2*m) < 1
    linarith only [one_div_pos.mpr (show 0 < 2*m by positivity)]
  have hβ : 0 < β := by
    change 0 < 2-a*(a+1)
    nlinarith only [mul_pos (sub_pos.mpr haU) (show 0 < a+2 by linarith only [haL])]
  have hp1 := hpU.trans (min_le_right _ _)
  have hp0 := abs_pos.mpr (hp.2.1.trans_lt huE).ne
  obtain ⟨t,⟨ht,htEq⟩,_⟩ := realFirstStrip_matchingPoint huE hK hβ hp
  have htU : uC p.2 ≤ uE := (strip2B_realFirstStripMatchingTime hK hβ
    (ht.2.trans_lt huE) htEq).trans_le ht.2
  have hzU (q : ℝ × ℝ) (hq : q ∈ D) : 0 < |q.1| :=
    abs_pos.mpr ((hq.1.2.trans htU).trans_lt huE).ne
  have hzV (q : ℝ × ℝ) (hq : q ∈ D) : 0 < |q.2| :=
    abs_pos.mpr (hq.2.2.trans_lt (hp.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) _))))).ne
  have hUcont (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^e) D :=
    continuousOn_fst.abs.rpow_const (fun q hq => Or.inl (hzU q hq).ne')
  have hVcont (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.2|^e) D :=
    continuousOn_snd.abs.rpow_const (fun q hq => Or.inl (hzV q hq).ne')
  have hInv : ContinuousOn (fun q : ℝ × ℝ => |q.1|⁻¹) D :=
    continuousOn_fst.abs.inv₀ (fun q hq => (hzU q hq).ne')
  have hSwap {A : ℝ × ℝ → ℝ} (hA : ContinuousOn A D) :
      (∫ w in VC p.1..p.2, ∫ s in p.1..uC w, A (s,w)) = I A := by
    have hfub := strip2B_realFirstStripFubini huE hK hβ hp hA
    exact hfub.2.2.1.symm.trans hfub.2.2.2.1
  have hInter {A : ℝ × ℝ → ℝ} (hA : ContinuousOn A D) :
      (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, A (s,w)) = I A :=
    (strip2B_realFirstStripFubini huE hK hβ hp hA).2.2.2.1
  have hCompact : IsCompact D :=
    (strip2B_realFirstStripFubini huE hK hβ hp
      (continuousOn_const (c := (0 : ℝ)))).2.2.2.2
  have hInt {A : ℝ × ℝ → ℝ} (hA : ContinuousOn A D) :
      IntegrableOn A D (volume.prod volume) := hA.integrableOn_compact hCompact
  have hMono {A T : ℝ × ℝ → ℝ} (hA : ContinuousOn A D) (hT : ContinuousOn T D)
      (hle : ∀ q ∈ D, A q ≤ T q) : I A ≤ I T :=
    setIntegral_mono_on (hInt hA) (hInt hT) hCompact.measurableSet hle
  have hAdd {A T : ℝ × ℝ → ℝ} (hA : ContinuousOn A D) (hT : ContinuousOn T D) :
      I (fun q => A q+T q) = I A+I T := integral_add (hInt hA) (hInt hT)
  have hScale (k : ℝ) (A : ℝ × ℝ → ℝ) : I (fun q => k*A q) = k*I A :=
    integral_const_mul k A
  rw [← hInter (A := fun q => |q.1|⁻¹*(g q)^2) (hInv.mul (hg.pow 2))] at hA
  have hGeo := strip2B_realFirstStripGeometricBulk hKmax huE hK hKK
    (show (15:ℝ)/4 ≤ m by linarith only [hm]) hmn ha hp hf hg hA hA₂
  have hEnd := strip2B_realFirstStripEndpointRows hKmax huE hK hKK
    (show (15:ℝ)/4 ≤ m by linarith only [hm]) hmn ha hp hf hg hA hA₂
  have hTwo := strip2B_realFirstStripTwoTermBulk hKmax huE hK hKK
    (show (15:ℝ)/4 ≤ m by linarith only [hm]) hmn ha hp hp1 hf hg hA hA₂
  have hOut := strip2B_realFirstStripOutgoingRows hKmax huE hK hKK
    (show (15:ℝ)/4 ≤ m by linarith only [hm]) hmn ha hp hp1 hg hA
  have hIn := strip2B_realFirstStripIncomingLinearRows hKmax huE hK hKK
    (show (15:ℝ)/4 ≤ m by linarith only [hm]) hmn ha hp hp1 hf hA₂
  have hSq := strip2B_realFirstStripOutgoingSquare (a := a) huE hK hβ
    (by linarith only [haL]) hp hg hA
  let u := fun q : ℝ × ℝ => |q.1|
  let v := fun q : ℝ × ℝ => |q.2|
  let W := fun q => u q^(1-α)*(v q^(2*m-1)+u q^(a+2))
  let cross := fun q => |f q*g q|
  let P₁ := fun q => u q^(a+1)*cross q
  let P₂ := fun q => (u q)⁻¹*v q^(2*m-1)*cross q
  let P₃ := fun q => |F q*g q|
  let P₄ := fun q => u q^a*(g q)^2
  let P₅ := fun q => u q^(a-1/2)*v q^(m-1)*|g q|
  let P₆ := fun q => u q^(1-α)*v q^(2*m-1)*cross q+u q^(a+3-α)*cross q
  let P₇ := fun q => u q^(-α)*v q^(2*m-1)*|g q|+u q^(a+2-α)*|g q|
  let Q₁ := fun q => u q^(a-1)*cross q
  let Q₂ := fun q => u q^a*|F q*f q|
  let Q₃ := fun q => u q^(2*a-1/2)*v q^(m-1)*|f q|
  let Q₄ := fun q => u q^(2*a)*cross q
  let Q₅ := fun q => u q^(a+1-α)*v q^(2*m-1)*(f q)^2+u q^(2*a+3-α)*(f q)^2
  let Q₆ := fun q => u q^(a-α)*v q^(2*m-1)*|f q|+u q^(2*a+2-α)*|f q|
  have hc : ContinuousOn cross D := (hf.mul hg).abs
  have hP₁ : ContinuousOn P₁ D := (hUcont _).mul hc
  have hP₂ : ContinuousOn P₂ D := (hInv.mul (hVcont _)).mul hc
  have hP₃ : ContinuousOn P₃ D := (hF.mul hg).abs
  have hP₄ : ContinuousOn P₄ D := (hUcont _).mul (hg.pow 2)
  have hP₅ : ContinuousOn P₅ D := ((hUcont _).mul (hVcont _)).mul hg.abs
  have hP₆a : ContinuousOn (fun q => u q^(1-α)*v q^(2*m-1)*cross q) D :=
    ((hUcont _).mul (hVcont _)).mul hc
  have hP₆b : ContinuousOn (fun q => u q^(a+3-α)*cross q) D := (hUcont _).mul hc
  have hP₆ : ContinuousOn P₆ D := hP₆a.add hP₆b
  have hP₇a : ContinuousOn (fun q => u q^(-α)*v q^(2*m-1)*|g q|) D :=
    ((hUcont _).mul (hVcont _)).mul hg.abs
  have hP₇b : ContinuousOn (fun q => u q^(a+2-α)*|g q|) D := (hUcont _).mul hg.abs
  have hP₇ : ContinuousOn P₇ D := hP₇a.add hP₇b
  have hQ₁ : ContinuousOn Q₁ D := (hUcont _).mul hc
  have hQ₂ : ContinuousOn Q₂ D := (hUcont _).mul ((hF.mul hf).abs)
  have hQ₃ : ContinuousOn Q₃ D := ((hUcont _).mul (hVcont _)).mul hf.abs
  have hQ₄ : ContinuousOn Q₄ D := (hUcont _).mul hc
  have hQ₅a : ContinuousOn (fun q => u q^(a+1-α)*v q^(2*m-1)*(f q)^2) D :=
    ((hUcont _).mul (hVcont _)).mul (hf.pow 2)
  have hQ₅b : ContinuousOn (fun q => u q^(2*a+3-α)*(f q)^2) D := (hUcont _).mul (hf.pow 2)
  have hQ₅ : ContinuousOn Q₅ D := hQ₅a.add hQ₅b
  have hQ₆a : ContinuousOn (fun q => u q^(a-α)*v q^(2*m-1)*|f q|) D :=
    ((hUcont _).mul (hVcont _)).mul hf.abs
  have hQ₆b : ContinuousOn (fun q => u q^(2*a+2-α)*|f q|) D := (hUcont _).mul hf.abs
  have hQ₆ : ContinuousOn Q₆ D := hQ₆a.add hQ₆b
  have r₁ : I P₁ ≤ M*|p.1|^((d₁+d₂+a+5-α)/2) := by
    rw [← hInter hP₁]; exact hGeo.1
  have r₂ : I P₂ ≤ M*|p.1|^((d₁+d₂+a+1+α)/2) := by
    rw [← hInter hP₂]; exact hGeo.2.1
  have r₄ : I P₄ ≤ |p.1|^(d₁+a+1) := by rw [← hInter hP₄]; exact hSq
  have r₅ : I P₅ ≤ M*|p.1|^((d₁+3*a+α+1)/2) := by
    rw [← hInter hP₅]; exact hOut.1
  have r₆ : I P₆ ≤ 3*N*|p.1|^((d₁+d₂+a+5-α)/2) := by
    change I (fun q => _ + _) ≤ _
    rw [hAdd hP₆a hP₆b,← hInter hP₆a,← hInter hP₆b]
    exact hTwo.1
  have r₇ : I P₇ ≤ 2*M*|p.1|^((d₁+4+2*a-α)/2) := by
    change I (fun q => _ + _) ≤ _
    rw [hAdd hP₇a hP₇b,← hInter hP₇a,← hInter hP₇b]
    exact hOut.2
  have s₁ : I Q₁ ≤ 2*N*|p.1|^((d₁+d₂+a+1-α)/2) := by
    rw [← hInter hQ₁]; exact hEnd.2.1
  have s₃ : I Q₃ ≤ M*|p.1|^(d₂/2+2*a+1) := by
    rw [← hInter hQ₃]; exact hIn.1
  have s₄ : I Q₄ ≤ M*|p.1|^((d₁+d₂+3*a+3-α)/2) := by
    rw [← hInter hQ₄]; exact hGeo.2.2
  have s₅ : I Q₅ ≤ 3*N*|p.1|^(d₂+a+3-α) := by
    change I (fun q => _ + _) ≤ _
    rw [hAdd hQ₅a hQ₅b,← hInter hQ₅a,← hInter hQ₅b]
    exact hTwo.2
  have s₆ : I Q₆ ≤ 4*M*|p.1|^((d₂+3*a+5-2*α)/2) := by
    change I (fun q => _ + _) ≤ _
    rw [hAdd hQ₆a hQ₆b,← hInter hQ₆a,← hInter hQ₆b]
    exact hIn.2
  let T := fun q => F q+R q*(g q+ga q)+S q*(f q+fa q)
  let A₁ := fun q => B q*f q*g q+T q*g q
  let A₂ := fun q => u q^a*(-B q*(f q)^2+(u q)⁻¹*f q*g q-T q*f q)
  have hB : ContinuousOn B D :=
    ((hInv.mul (hVcont _)).const_mul _).add ((hUcont _).const_mul _)
  have hT : ContinuousOn T D := (hF.add (hR.mul (hg.add hga))).add (hS.mul (hf.add hfa))
  have hA₁ : ContinuousOn A₁ D :=
    ((hB.mul hf).mul hg).add (hT.mul hg)
  have hA₂c : ContinuousOn A₂ D :=
    (hUcont _).mul (((hB.neg.mul (hf.pow 2)).add ((hInv.mul hf).mul hg)).sub (hT.mul hf))
  let damping := fun q : ℝ × ℝ => |q.1|⁻¹*(g q)^2
  have hDamping : ContinuousOn damping D := hInv.mul (hg.pow 2)
  have hOutIdentity : E₁-L₁ = ∫ w in VC p.1..p.2, ∫ s in p.1..uC w,
      A₁ (s,w) - damping (s,w) := by
    rw [hE₁]
    apply intervalIntegral.integral_congr
    intro w _
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [A₁,damping,u,T]
    simp only [sub_eq_add_neg, neg_mul, add_comm, add_left_comm, add_assoc]
  rw [hSwap (A := fun q => A₁ q-damping q) (hA₁.sub hDamping)] at hOutIdentity
  have hSplit : I (fun q => A₁ q-damping q) = I A₁-I damping :=
    integral_sub (hInt hA₁) (hInt hDamping)
  rw [hSplit] at hOutIdentity
  have hE₁' : E₁+I damping-L₁ = I A₁ := by linarith only [hOutIdentity]
  change E₂-L₂ = ∫ s in p.1..uC p.2, ∫ w in VC s..p.2, A₂ (s,w) at hE₂
  rw [hInter hA₂c] at hE₂
  let Lout := fun q => C*P₁ q+C*P₂ q+P₃ q+C*P₄ q+C^2*P₅ q+C*P₆ q+C^2*P₇ q
  let Lin := fun q => Q₁ q+Q₂ q+C^2*Q₃ q+C*Q₄ q+C*Q₅ q+C^2*Q₆ q
  have hLout : ContinuousOn Lout D :=
    ((((((hP₁.const_mul C).add (hP₂.const_mul C)).add hP₃).add (hP₄.const_mul C)).add
      (hP₅.const_mul _)).add (hP₆.const_mul C)).add (hP₇.const_mul _)
  have hLin : ContinuousOn Lin D :=
    ((((hQ₁.add hQ₂).add (hQ₃.const_mul _)).add (hQ₄.const_mul C)).add
      (hQ₅.const_mul C)).add (hQ₆.const_mul _)
  have hpoint (q : ℝ × ℝ) (hq : q ∈ D) : A₁ q ≤ Lout q ∧ A₂ q ≤ Lin q := by
    obtain ⟨bfa,bga,bR,bS⟩ := hCoeff q hq
    exact firstStrip_energyIntegrand_le hm₀.le hκ hC hκC hmC (hzU q hq) (hzV q hq)
      bfa bga bR bS
  obtain ⟨b₀,b₁,b₂,b₃,b₄,b₅,b₆⟩ := firstStrip_energyCoefficient_bounds hC hM hN
  change C ≤ H at b₀
  change C*M ≤ H at b₁
  change C^2*M ≤ H at b₂
  change C*(3*N) ≤ H at b₃
  change C^2*(2*M) ≤ H at b₄
  change 2*N ≤ H at b₅
  change C^2*(4*M) ≤ H at b₆
  have hterm {X k b e : ℝ} (hk : 0 ≤ k) (hx : X ≤ b*|p.1|^e) (hb : k*b ≤ H) :
      k*X ≤ H*|p.1|^e :=
    (mul_le_mul_of_nonneg_left hx hk).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (by positivity))
  have hbound₁ := hMono hA₁ hLout (fun q hq => (hpoint q hq).1)
  have hbound₂ := hMono hA₂c hLin (fun q hq => (hpoint q hq).2)
  have o₁ := hP₁.const_mul C
  have o₂ : ContinuousOn (fun q => C*P₁ q+C*P₂ q) D :=
    o₁.add (hP₂.const_mul C)
  have o₃ : ContinuousOn (fun q => C*P₁ q+C*P₂ q+P₃ q) D := o₂.add hP₃
  have o₄ : ContinuousOn (fun q => C*P₁ q+C*P₂ q+P₃ q+C*P₄ q) D :=
    o₃.add (hP₄.const_mul C)
  have o₅ : ContinuousOn (fun q => C*P₁ q+C*P₂ q+P₃ q+C*P₄ q+C^2*P₅ q) D :=
    o₄.add (hP₅.const_mul (C^2))
  have o₆ : ContinuousOn (fun q => C*P₁ q+C*P₂ q+P₃ q+C*P₄ q+C^2*P₅ q+C*P₆ q) D :=
    o₅.add (hP₆.const_mul C)
  have i₂ : ContinuousOn (fun q => Q₁ q+Q₂ q) D := hQ₁.add hQ₂
  have i₃ : ContinuousOn (fun q => Q₁ q+Q₂ q+C^2*Q₃ q) D := i₂.add (hQ₃.const_mul (C^2))
  have i₄ : ContinuousOn (fun q => Q₁ q+Q₂ q+C^2*Q₃ q+C*Q₄ q) D :=
    i₃.add (hQ₄.const_mul C)
  have i₅ : ContinuousOn (fun q => Q₁ q+Q₂ q+C^2*Q₃ q+C*Q₄ q+C*Q₅ q) D :=
    i₄.add (hQ₅.const_mul C)
  change I A₁ ≤ I (fun q => C*P₁ q+C*P₂ q+P₃ q+C*P₄ q+C^2*P₅ q+C*P₆ q+C^2*P₇ q)
    at hbound₁
  change I A₂ ≤ I (fun q => Q₁ q+Q₂ q+C^2*Q₃ q+C*Q₄ q+C*Q₅ q+C^2*Q₆ q)
    at hbound₂
  rw [hAdd o₆ (hP₇.const_mul _),hAdd o₅ (hP₆.const_mul _),hAdd o₄ (hP₅.const_mul _),
    hAdd o₃ (hP₄.const_mul _),hAdd o₂ hP₃,hAdd o₁ (hP₂.const_mul _)] at hbound₁
  rw [hAdd i₅ (hQ₆.const_mul _),hAdd i₄ (hQ₅.const_mul _),hAdd i₃ (hQ₄.const_mul _),
    hAdd i₂ (hQ₃.const_mul _),hAdd hQ₁ hQ₂] at hbound₂
  simp only [hScale] at hbound₁ hbound₂
  apply hAbsorb m hml hmn |p.1| (E₁+I damping) E₂ hp0 (hpU.trans (min_le_left _ _))
  · have t₀ := mul_le_mul_of_nonneg_right b₀
        (Real.rpow_nonneg (abs_nonneg p.1) (2+(4*m-1)/(4*m^2)))
    have t₁ := hterm hC r₁ b₁
    have t₂ := hterm hC r₂ b₁
    have t₃ := mul_le_mul_of_nonneg_right b₀
        (Real.rpow_nonneg (abs_nonneg p.1) (d₁/2+1+(4*m-1)/(8*m^2)))
    have t₄ := mul_le_mul_of_nonneg_left r₄ hC
    have t₅ := hterm (sq_nonneg C) r₅ b₂
    have t₆ := hterm hC r₆ b₃
    have t₇ := hterm (sq_nonneg C) r₇ b₄
    change I P₃ ≤ _ at hF₁
    change _ ≤ H*(|p.1|^(2+(4*m-1)/(4*m^2)) +
      |p.1|^((d₁+d₂+a+5-α)/2) + |p.1|^((d₁+d₂+a+1+α)/2) +
      |p.1|^(d₁/2+1+(4*m-1)/(8*m^2)) + |p.1|^(d₁+a+1) +
      |p.1|^((d₁+3*a+α+1)/2) + |p.1|^((d₁+d₂+a+5-α)/2) +
      |p.1|^((d₁+4+2*a-α)/2))
    simp only [mul_add]
    linarith only [hE₁',hbound₁,hL₁,hF₁,t₀,t₁,t₂,t₃,t₄,t₅,t₆,t₇,
      mul_le_mul_of_nonneg_right b₀ (Real.rpow_nonneg (abs_nonneg p.1) (d₁+a+1))]
  · have t₀ := mul_le_mul_of_nonneg_right b₀
        (Real.rpow_nonneg (abs_nonneg p.1) ((5*m-1)/(2*m^2)))
    have t₁ := s₁.trans (mul_le_mul_of_nonneg_right b₅ (by positivity))
    have t₂ := mul_le_mul_of_nonneg_right b₀
        (Real.rpow_nonneg (abs_nonneg p.1) (d₂/2+a+2-α))
    have t₃ := hterm (sq_nonneg C) s₃ b₂
    have t₄ := hterm hC s₄ b₁
    have t₅ := hterm hC s₅ b₃
    have t₆ := hterm (sq_nonneg C) s₆ b₆
    change I Q₂ ≤ _ at hF₂
    change _ ≤ H*(|p.1|^((5*m-1)/(2*m^2)) + |p.1|^((d₁+d₂+a+1-α)/2) +
      |p.1|^(d₂/2+a+2-α) + |p.1|^(d₂/2+2*a+1) +
      |p.1|^((d₁+d₂+3*a+3-α)/2) + |p.1|^(d₂+a+3-α) +
      |p.1|^((d₂+3*a+5-2*α)/2))
    simp only [mul_add]
    linarith only [hE₂,hbound₂,hL₂,hF₂,t₀,t₁,t₂,t₃,t₄,t₅,t₆]

end CriticalCollapse.EpsChainB
