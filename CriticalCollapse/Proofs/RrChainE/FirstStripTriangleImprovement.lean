module

public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangleForcing
public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyAbsorption

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

private theorem matchingEnergyRoot {U M N eps d e : ℝ}
    (hU : 0 < U) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    Real.sqrt (M*eps^2*U^d)*Real.sqrt (N*eps^2*U^e) =
      Real.sqrt (M*N)*eps^2*U^((d+e)/2) := by
  rw [← Real.sqrt_mul (show 0 ≤ M*eps^2*U^d by positivity)]
  rw [show M*eps^2*U^d*(N*eps^2*U^e) = (M*N)*(eps^2)^2*(U^d*U^e) by ring,
    Real.sqrt_mul (show 0 ≤ M*N*(eps^2)^2 by positivity),
    Real.sqrt_mul (mul_nonneg hM hN), Real.sqrt_sq (sq_nonneg eps),
    ← Real.rpow_add hU, Real.sqrt_eq_rpow (U^(d+e)), ← Real.rpow_mul hU.le]
  congr 2
  ring

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.6–2.9).
The two flux bounds and six bulk estimates simultaneously improve the
matching-triangle energies. The flux constants fix the bootstrap
coefficients before the incoming threshold is chosen. This analytic
step takes the coefficient bounds and energy identities on the same
triangle. -/
theorem rr64c1_triangleImprovement {n : ℕ} (hn : 4 ≤ n)
    {eta K k B₁ B₂ L : ℝ}
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) (hK : 0 < K) (hk : 0 < k)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hL : 0 ≤ L) :
    let a : ℝ := 1-1/(2*(n : ℝ))
    let theta := eta/(40*(n : ℝ))
    let beta := (a+2)*(1-a)
    let d₁ := a^2+2*a-1-4*theta
    let d₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*theta
    let M₁ := 8*B₁
    let M₂ := 4*B₂
    ∃ U₀ ∈ Ioc (0 : ℝ) 1, ∀ {u b A B eps : ℝ}
      {s t : ℝ → ℝ} {P Q drift v G H F₂ F₃ : ℝ × ℝ → ℝ},
      u ≤ b → b < 0 → A ≤ B → B < 0 → |u| ≤ U₀ →
      |A| ≤ K*|u|^beta → ContinuousOn s (Icc A B) → Continuous t →
      (∀ y ∈ Icc A B, s y ∈ Icc u b ∧ k*|y|^(1/beta) ≤ |s y|) →
      (∀ x ∈ Icc u b, t x ∈ Icc A B) →
      (∀ x ∈ Icc u b, ∀ y ∈ Icc A B, t x ≤ y ↔ x ≤ s y) →
      let T := (Icc u b ×ˢ Icc A B) ∩ {q | t q.1 ≤ q.2}
      let E₁ := (∫ y in A..B, (P (u,y))^2)+(∫ q in T, (P q)^2/|q.1|)
      let E₂ := ∫ x in u..b, |x|^a*(Q (x,B))^2
      let C₁ := ∫ y in A..B, (P (s y,y))^2
      let C₂ := ∫ x in u..b, |x|^a*(Q (x,t x))^2
      ContinuousOn P T → ContinuousOn Q T → ContinuousOn drift T → ContinuousOn v T →
      ContinuousOn G T → ContinuousOn H T → ContinuousOn F₂ T → ContinuousOn F₃ T →
      (∀ q ∈ T,
        |drift q| ≤ L*|q.1|^(a-theta) ∧
        |v q| ≤ L*(|q.2|^(2*(n : ℝ)-1)+|q.1|^(a+2))/|q.1| ∧
        |H q| ≤ L*|q.1|^(-1 : ℝ)*|P q|+|F₂ q|+|F₃ q|) →
      (∀ q ∈ T,
        |G q| ≤ L*|eps| *(|q.1|^(a-theta)*
          (|q.2|^((n : ℝ)-1)*|q.1|^(-1/2 : ℝ)+|q.1|^(a+1))+
          |q.1|^(-2-theta)*(|q.2|^(2*(n : ℝ)-1)+|q.1|^(a+2))) ∧
        |F₂ q| ≤ L*|eps| *|q.2|^(-2*(n : ℝ)*theta)*
          (|q.2|^(2*(n : ℝ)-1)*|q.1|^(-2-theta)+|q.1|^(a-theta)) ∧
        |F₃ q| ≤ L*|eps| *|q.2|^(-2*(n : ℝ)*theta)*
          (|q.2|^((n : ℝ)-1)*|q.1|^(-3/2-theta)+|q.1|^(a-theta))) →
      C₁ ≤ B₁*eps^2*|u|^d₁ → C₂ ≤ B₂*eps^2*|u|^d₂ →
      (∫ q in T, (P q)^2/|q.1|) ≤ M₁*eps^2*|u|^d₁ →
      (∀ y ∈ Icc A B, (∫ x in u..s y, |x|^a*(Q (x,y))^2) ≤ M₂*eps^2*|u|^d₂) →
      E₁ ≤ C₁+(∫ q in T, |drift q| *(P q)^2+|v q| *|P q| *|Q q|+|G q| *|P q|) →
      E₂ ≤ C₂+(∫ q in T, |q.1|^a*|Q q| *|H q|) →
      E₁ ≤ (M₁/2)*eps^2*|u|^d₁ ∧ E₂ ≤ (M₂/2)*eps^2*|u|^d₂ := by
  intro a theta beta d₁ d₂ M₁ M₂
  obtain ⟨Cm,hCm,hm⟩ := rr64c1_triangleMixedBulk hn (a := a) rfl hK hk
  obtain ⟨Cb,hCb,Cq,hCq,hf⟩ := rr64c1_triangleForcingBulk hn (a := a) rfl hEta hEta1 hK hk
  have hM₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hM₂ : 0 ≤ M₂ := by dsimp [M₂]; positivity
  let Kb₁ := L*M₁
  let Kb₂ := Real.sqrt (M₁*(2*Cm*L^2*M₂))
  let Kb₃ := Real.sqrt (M₁*Cb*L^2)
  let Kq₁ := L*Real.sqrt (M₁*(Cm*M₂))
  let Kq₂ := Real.sqrt M₂*Cq*L
  obtain ⟨U₀,hU₀,close⟩ := rr64c1_closeEnergyInequalities hn hEta hEta1 hB₁ hB₂
    Kb₁ Kb₂ Kb₃ Kq₁ Kq₂ Kq₂ (by dsimp [Kb₁]; positivity) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (by dsimp [Kq₁]; positivity)
    (by dsimp [Kq₂]; positivity) (by dsimp [Kq₂]; positivity)
  refine ⟨U₀,hU₀,?_⟩
  intro u b A B eps s t P Q drift v G H F₂ F₃ hu hb hV hB hU hWidth hsc htc hs ht hInv
    T E₁ E₂ C₁ C₂ hP hQ hDrift hVC hG hH hF₂ hF₃ hCoefs hEnvelopes hC₁ hC₂
    hDiss hQEnergy hE₁ hE₂
  have hUpos := abs_pos.mpr (hu.trans_lt hb).ne
  have hT : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (htc.comp continuous_fst) continuous_snd)
  have hNeg (q : ℝ × ℝ) (hq : q ∈ T) : q.1 < 0 := hq.1.1.2.trans_lt hb
  have hPow (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^e) T :=
    continuous_fst.abs.continuousOn.rpow_const (fun q hq => Or.inl (abs_pos.mpr (hNeg q hq).ne).ne')
  have hexp : 0 ≤ a+1-theta := le_trans (by norm_num)
    (rr64c1_bulkMargins hn hEta hEta1).1
  have hDriftBulk := rr64c1_driftBulk (U := |u|) hT hP hDrift hL hexp
    (fun q hq => ⟨abs_pos.mpr (hNeg q hq).ne,
      by rw [abs_of_neg (hNeg q hq),abs_of_neg (hu.trans_lt hb)]; exact neg_le_neg hq.1.1.1⟩)
    (fun q hq => (hCoefs q hq).1)
  have hB1 : (∫ q in T, |drift q| *(P q)^2) ≤ Kb₁*eps^2*|u|^(d₁+a+1-theta) := by
    refine hDriftBulk.trans ((mul_le_mul_of_nonneg_left hDiss (by positivity)).trans_eq ?_)
    rw [show d₁+a+1-theta = (a+1-theta)+d₁ by ring, Real.rpow_add hUpos]
    dsimp [Kb₁]
    ring
  obtain ⟨hbPair,hqPair⟩ := hm hu hb hV hB (hU.trans hU₀.2)
    (show 0 ≤ M₂*eps^2*|u|^d₂ by positivity) hL hWidth hsc htc hs ht hInv
    hP hQ hVC (fun q hq => (hCoefs q hq).2.1) hDiss hQEnergy
  have hB2 : (∫ q in T, |v q| *|P q| *|Q q|) ≤
      Kb₂*eps^2*|u|^((d₁+d₂+(a+1)^2)/2) := by
    refine hbPair.trans_eq ?_
    rw [show 2*Cm*L^2*(M₂*eps^2*|u|^d₂)*|u|^((a+1)^2) =
      (2*Cm*L^2*M₂)*eps^2*|u|^(d₂+(a+1)^2) by rw [Real.rpow_add hUpos]; ring,
      matchingEnergyRoot hUpos hM₁ (by positivity)]
    rw [show d₁+(d₂+(a+1)^2) = d₁+d₂+(a+1)^2 by ring]
  have hQ1 : L*(∫ q in T, |q.1|^(a-1)*|P q| *|Q q|) ≤
      Kq₁*eps^2*|u|^((d₁+d₂+1-a^2)/2) := by
    refine (mul_le_mul_of_nonneg_left hqPair hL).trans_eq ?_
    rw [show Cm*(M₂*eps^2*|u|^d₂)*|u|^(1-a^2) =
      Cm*M₂*eps^2*|u|^(d₂+(1-a^2)) by rw [Real.rpow_add hUpos]; ring,
      matchingEnergyRoot hUpos hM₁ (by positivity),
      show d₁+(d₂+(1-a^2)) = d₁+d₂+1-a^2 by ring]
    dsimp [Kq₁]
    ring
  obtain ⟨hB3,hQ2,hQ3⟩ := hf hu hb hV hB (hU.trans hU₀.2) hM₁ hM₂ hL
    hWidth hsc htc hs ht hInv hP hQ hG hF₂ hF₃ hEnvelopes hDiss hQEnergy
  have hIDensity : IntegrableOn (fun q => |drift q| *(P q)^2) T :=
    (hDrift.abs.mul (hP.pow 2)).integrableOn_compact hT
  have hIBPair : IntegrableOn (fun q => |v q| *|P q| *|Q q|) T :=
    ((hVC.abs.mul hP.abs).mul hQ.abs).integrableOn_compact hT
  have hIG : IntegrableOn (fun q => |G q| *|P q|) T :=
    (hG.abs.mul hP.abs).integrableOn_compact hT
  have hSumB := integral_add (hIDensity.add hIBPair) hIG
  have hSumB' := integral_add hIDensity hIBPair
  simp only [Pi.add_apply] at hSumB hSumB'
  rw [hSumB,hSumB'] at hE₁
  let J₁ := fun q : ℝ × ℝ => |q.1|^(a-1)*|P q| *|Q q|
  let J₂ := fun q : ℝ × ℝ => |q.1|^a*|Q q| *|F₂ q|
  let J₃ := fun q : ℝ × ℝ => |q.1|^a*|Q q| *|F₃ q|
  have hJ₁ : IntegrableOn (fun q => L*J₁ q) T :=
    ((((hPow (a-1)).mul hP.abs).mul hQ.abs).const_mul L).integrableOn_compact hT
  have hJ₂ : IntegrableOn J₂ T := (((hPow a).mul hQ.abs).mul hF₂.abs).integrableOn_compact hT
  have hJ₃ : IntegrableOn J₃ T := (((hPow a).mul hQ.abs).mul hF₃.abs).integrableOn_compact hT
  have hHBound : (∫ q in T, |q.1|^a*|Q q| *|H q|) ≤
      ∫ q in T, L*J₁ q+J₂ q+J₃ q := by
    apply setIntegral_mono_on (((hPow a).mul hQ.abs).mul hH.abs |>.integrableOn_compact hT)
      ((hJ₁.add hJ₂).add hJ₃) hT.measurableSet
    intro q hq
    change |q.1|^a*|Q q| *|H q| ≤ L*J₁ q+J₂ q+J₃ q
    refine (mul_le_mul_of_nonneg_left (hCoefs q hq).2.2 (by positivity)).trans_eq ?_
    have hWeight : |q.1|^a*|q.1|^(-1 : ℝ) = |q.1|^(a-1) :=
      (Real.rpow_add (abs_pos.mpr (hNeg q hq).ne) a (-1)).symm
    dsimp only [J₁,J₂,J₃]
    rw [← hWeight]
    ring
  have hSumQ := integral_add (hJ₁.add hJ₂) hJ₃
  have hSumQ' := integral_add hJ₁ hJ₂
  simp only [Pi.add_apply] at hSumQ hSumQ'
  rw [hSumQ,hSumQ',integral_const_mul] at hHBound
  apply close (show |u| ∈ Ioc 0 U₀ from ⟨hUpos,hU⟩)
  · exact hE₁.trans (by linarith only [hC₁,hB1,hB2,hB3])
  · exact hE₂.trans (by linarith only [hC₂,hHBound,hQ1,hQ2,hQ3])

end CriticalCollapse.RrChainE
