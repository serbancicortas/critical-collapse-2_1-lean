module

public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangleBulk
public import CriticalCollapse.Proofs.RrChainE.FirstStripSignedIncomingForcing
public import CriticalCollapse.Proofs.RrChainE.FirstStripIncomingCauchy

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8, (b3), (q2), (q3)).
The three forcing contributions on a matching triangle follow from the
pointwise envelopes and the two scalar bootstrap bounds. The comparison
coefficients are uniform across all triangle endpoints. -/
theorem rr64c1_triangleForcingBulk {n : ℕ} (hn : 4 ≤ n)
    {a eta K k : ℝ} (ha : a = 1-1/(2*(n : ℝ)))
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) (hK : 0 < K) (hk : 0 < k) :
    let theta := eta/(40*(n : ℝ))
    let beta := (a+2)*(1-a)
    let d₁ := a^2+2*a-1-4*theta
    let d₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*theta
    ∃ Cb > 0, ∃ Cq > 0, ∀ {u b A B eps M₁ M₂ L : ℝ}
      {s t : ℝ → ℝ} {P Q G F₂ F₃ : ℝ × ℝ → ℝ},
      u ≤ b → b < 0 → A ≤ B → B < 0 → |u| ≤ 1 → 0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ L →
      |A| ≤ K*|u|^beta →
      ContinuousOn s (Icc A B) → Continuous t →
      (∀ y ∈ Icc A B, s y ∈ Icc u b ∧ k*|y|^(1/beta) ≤ |s y|) →
      (∀ x ∈ Icc u b, t x ∈ Icc A B) →
      (∀ x ∈ Icc u b, ∀ y ∈ Icc A B, t x ≤ y ↔ x ≤ s y) →
      let T := (Icc u b ×ˢ Icc A B) ∩ {q | t q.1 ≤ q.2}
      ContinuousOn P T → ContinuousOn Q T → ContinuousOn G T →
      ContinuousOn F₂ T → ContinuousOn F₃ T →
      (∀ q ∈ T,
        |G q| ≤ L*|eps| *(|q.1|^(a-theta)*
          (|q.2|^((n : ℝ)-1)*|q.1|^(-1/2 : ℝ)+|q.1|^(a+1))+
          |q.1|^(-2-theta)*(|q.2|^(2*(n : ℝ)-1)+|q.1|^(a+2))) ∧
        |F₂ q| ≤ L*|eps| *|q.2|^(-2*(n : ℝ)*theta)*
          (|q.2|^(2*(n : ℝ)-1)*|q.1|^(-2-theta)+|q.1|^(a-theta)) ∧
        |F₃ q| ≤ L*|eps| *|q.2|^(-2*(n : ℝ)*theta)*
          (|q.2|^((n : ℝ)-1)*|q.1|^(-3/2-theta)+|q.1|^(a-theta))) →
      (∫ q in T, (P q)^2/|q.1|) ≤ M₁*eps^2*|u|^d₁ →
      (∀ y ∈ Icc A B, (∫ x in u..s y, |x|^a*(Q (x,y))^2) ≤ M₂*eps^2*|u|^d₂) →
      (∫ q in T, |G q| * |P q|) ≤
        Real.sqrt (M₁*Cb*L^2)*eps^2*|u|^(d₁+1/2) ∧
      (∫ q in T, |q.1|^a*|Q q| *|F₂ q|) ≤
        Real.sqrt M₂*Cq*L*eps^2*|u|^(d₂/2+(3*a+1)/2-(a+3)*theta) ∧
      (∫ q in T, |q.1|^a*|Q q| *|F₃ q|) ≤
        Real.sqrt M₂*Cq*L*eps^2*|u|^(d₂/2+a-(a+3)*theta) := by
  intro theta beta d₁ d₂
  obtain ⟨Cb,hCb,Hb⟩ := rr64c1_signedOutgoingForcingIntegral hn ha hEta hEta1 hK hk
  obtain ⟨Cq,hCq,Hq⟩ := rr64c1_signedIncomingForcingIntegrals hn ha hEta hEta1 hK hk
  refine ⟨Cb,hCb,Cq,hCq,?_⟩
  intro u b A B eps M₁ M₂ L s t P Q G F₂ F₃ hu hb hV hB hU hM₁ hM₂ hL hWidth hsc htc
    hs ht hInv T hP hQ hG hF₂ hF₃ hEnvelope hDiss hEnergy
  have huNeg := hu.trans_lt hb
  have hu₀ := abs_pos.mpr huNeg.ne
  have hU' : -u ∈ Ioc (0 : ℝ) 1 := abs_of_neg huNeg ▸ ⟨hu₀,hU⟩
  have hT : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (htc.comp continuous_fst) continuous_snd)
  have hNeg (q : ℝ × ℝ) (hq : q ∈ T) : q.1 < 0 := hq.1.1.2.trans_lt hb
  have hPow (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^e) T :=
    continuous_fst.abs.continuousOn.rpow_const (fun q hq => Or.inl (abs_pos.mpr (hNeg q hq).ne).ne')
  have hFubini {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f T) :=
    (rr64c1_matchingTriangleMeasure hu hV (fun y hy => (hs y hy).1) ht hInv htc hf).2
  have hInt {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f T) :=
    rr64c1_triangleIncomingIntegrable hV htc (fun y hy => (hs y hy).1) hInv hf
  have hSlice (y : ℝ) (hy : y ∈ Icc A B) :
      MapsTo (fun x => (x,y)) (Icc u (s y)) T := by
    intro x hx
    have hx' : x ∈ Icc u b := ⟨hx.1,hx.2.trans (hs y hy).1.2⟩
    exact ⟨⟨hx',hy⟩,(hInv x hx' y hy).2 hx.2⟩
  have hLower (y : ℝ) (hy : y ∈ Icc A B) :
      u ≤ s y ∧ k*|y|^(1/beta) ≤ -s y := by
    obtain ⟨hmem,hbound⟩ := hs y hy
    exact ⟨hmem.1, (abs_of_neg (hmem.2.trans_lt hb)) ▸ hbound⟩
  have hLine {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f T) (y : ℝ) (hy : y ∈ Icc A B) :
      ContinuousOn (fun x => f (x,y)) (Icc u (s y)) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (hSlice y hy)
  have hSquare (p : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f T) :
      ContinuousOn (fun q => |q.1|^p*(f q)^2) T := (hPow p).mul (hf.pow 2)
  have hGs : ContinuousOn (fun q : ℝ × ℝ => |q.1| *(G q)^2) T :=
    continuous_fst.abs.continuousOn.mul (hG.pow 2)
  have hGbulk := Hb hU' hV hB hWidth hsc hLower (hLine hG)
    (fun y hy x hx => (hEnvelope (x,y) (hSlice y hy hx)).1) (hInt hGs).1
  rw [← hFubini hGs] at hGbulk
  have hGbulk' : (∫ q in T, |q.1| *(G q)^2) ≤ (Cb*L^2)*eps^2*|u|^(d₁+1) :=
    hGbulk.trans_eq (by rw [mul_pow,sq_abs]; ring)
  obtain ⟨hNorm₂,hNorm₃⟩ := Hq hU' hV hB hWidth (show 0 ≤ L*|eps| by positivity)
    hsc hLower (fun y hy => ⟨hLine hF₂ y hy,hLine hF₃ y hy⟩)
    (fun y hy x hx => (hEnvelope (x,y) (hSlice y hy hx)).2)
    (hInt (hSquare a hF₂)).2 (hInt (hSquare a hF₃)).2
  have hForce {F : ℝ × ℝ → ℝ} {e : ℝ} (hF : ContinuousOn F T)
      (hNorm : (∫ y in A..B, Real.sqrt (∫ x in u..s y, |x|^a*(F (x,y))^2)) ≤
        Cq*(L*|eps|)*|u|^e) :
      (∫ q in T, |q.1|^a*|Q q| *|F q|) ≤ Real.sqrt M₂*Cq*L*eps^2*|u|^(d₂/2+e) := by
    have hDensity : ContinuousOn (fun q => |q.1|^a*|Q q| *|F q|) T :=
      ((hPow a).mul hQ.abs).mul hF.abs
    rw [hFubini hDensity]
    refine (rr64c1_incomingForcingBulk hV hu₀ hM₂
      (fun y hy => ⟨(hs y hy).1.1,(hs y hy).1.2.trans_lt hb⟩)
      (hLine hQ) (hLine hF) hEnergy (hInt hDensity).1 (hInt (hSquare a hF)).2).trans ?_
    calc
      _ ≤ Real.sqrt M₂*|eps| *|u|^(d₂/2)*(Cq*(L*|eps|)*|u|^e) :=
        mul_le_mul_of_nonneg_left hNorm (by positivity)
      _ = _ := by
        rw [Real.rpow_add hu₀, ← sq_abs eps]
        ring
  have hOut := rr64c1_bulkFromSquaredBounds hT hNeg hP hG hu₀ hM₁
    (show 0 ≤ Cb*L^2 by positivity) hDiss hGbulk'
  refine ⟨?_, ?_, ?_⟩
  · have hExp : (d₁+(d₁+1))/2 = d₁+1/2 := by ring
    simpa only [hExp,mul_assoc,mul_comm,mul_left_comm] using hOut
  · simpa only [show d₂/2+((3*a+1)/2-(a+3)*theta) =
      d₂/2+(3*a+1)/2-(a+3)*theta by ring] using hForce (e := (3*a+1)/2-(a+3)*theta) hF₂ hNorm₂
  · simpa only [show d₂/2+(a-(a+3)*theta) = d₂/2+a-(a+3)*theta by ring] using hForce (e := a-(a+3)*theta) hF₃ hNorm₃

end CriticalCollapse.RrChainE
