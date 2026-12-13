module

public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyDomain
public import CriticalCollapse.Proofs.RrChainE.FirstStripPrescribedEnergy

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set RiiEps MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4).
Both integrated energy inequalities hold at every evaluation point of
the literal first strip for its frozen solutions in the common chart.
The matching triangle and chart-factor sign are derived on this domain. -/
theorem rr64c1_firstStripEnergy {n : ℕ} (hn : 4 ≤ n) {Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (he₁ : eps < 1) (hIn : uIn < sourceConeCutoff eps)
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} :
    let c := Elem.b0c n
    let D := firstStripSourceDomain n Λ uIn eps
    IsDoubleNullSolution 3 Λ D O r phi →
    IsDoubleNullSolution 3 Λ D OE rE phiE →
    (∀ p ∈ D, 0 < r p ∧ 0 < rE p ∧ 0 ≤ partialV D rE p) →
    ∀ p ∈ D,
      let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
      let b := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
      let s := Function.invFunOn t (Icc p.1 b)
      let T := (Icc p.1 b ×ˢ Icc (t p.1) p.2) ∩ {q | t q.1 ≤ q.2}
      let a := c^2
      let ae := (NCData.cEps c eps)^2
      let mu := fun W : ℝ => ((1-a)/(1-ae))*|W|^(2*(n : ℝ)*(ae-a))
      let P := fun q => mu q.2*partialV D phiE q-(1-eps)*partialV D phi q
      let Q := fun q => partialU D phiE q-(1-eps)*partialU D phi q
      let au := fun q => partialU D rE q/rE q
      let bv := fun q => mu q.2*(partialV D rE q/rE q)
      let bu := fun q => partialV D rE q/rE q
      let G := fun q => -(1-eps)*
        ((au q-partialU D r q/r q)*partialV D phi q+(bv q-partialV D r q/r q)*partialU D phi q)
      let H := fun q => -au q*(mu q.2)⁻¹*P q-(1-eps)*
        ((au q*(mu q.2)⁻¹-partialU D r q/r q)*partialV D phi q+
          (bu q-partialV D r q/r q)*partialU D phi q)
      (∫ y in t p.1..p.2, (P (p.1,y))^2)+(∫ q in T, (P q)^2/|q.1|) ≤
        (∫ y in t p.1..p.2, (P (s y,y))^2)+(∫ q in T,
          |-au q-1/(|q.1|)| *(P q)^2+|bv q| *|P q| *|Q q|+|G q| *|P q|) ∧
      (∫ x in p.1..b, |x|^a*(Q (x,p.2))^2) ≤
        (∫ x in p.1..b, |x|^a*(Q (x,t x))^2)+(∫ q in T, |q.1|^a*|Q q| *|H q|) := by
  intro c D hSol hSolE hR p hp t b s T a ae mu P Q au bv bu G H
  have hn₀ : 0 < n := by omega
  have hc := (Elem.b0Par_c_pos n hn).ne'
  have hce : NCData.cEps c eps ≠ 0 := mul_ne_zero (sub_pos.mpr he₁).ne' hc
  have hc₁ : c^2 < 1 := (Elem.b0Par_c_sq_mem n hn).1.2
  have hce₁ : (NCData.cEps c eps)^2 < 1 := by
    rw [NCData.cEps,mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg c)
      (pow_le_one₀ (sub_nonneg.mpr he₁.le) (sub_le_self 1 he.le))).trans_lt hc₁
  obtain ⟨hbLo,hbHi,hAt,hSub,hCl,_⟩ := rr64c1_energyDomain hn hΛ he he₁ hIn p hp
  have hb : b < 0 := hbHi.trans_lt (Elem.uEps_neg he)
  have hEnergy := rr64c1_prescribedSourceEnergy hΛ hce hn₀ hbLo hb hc₁ hce₁ hSol hSolE
    hSub hCl (fun q hq => hR q (hSub hq))
  have hAt' : t b = p.2 := hAt
  dsimp only [T]
  rw [← hAt']
  exact hEnergy

end CriticalCollapse.RrChainE
