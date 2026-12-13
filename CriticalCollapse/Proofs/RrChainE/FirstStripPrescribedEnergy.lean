module

public import CriticalCollapse.Proofs.RrChainE.FirstStripMatchingGeometry
public import CriticalCollapse.Proofs.RrChainE.FirstStripSourceEnergy
public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangleEnergy

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set DoubleNull MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.2).
The outgoing derivative factor is positive and differentiable on the
negative background chart. Evaluating it at V(v) recovers the formula
in the original outgoing coordinate. -/
theorem rr64c1_chartFactorInV {n : ℕ} {c eps : ℝ} (hn : 0 < n)
    (hc : c^2 < 1) (hce : (NCData.cEps c eps)^2 < 1) :
    let a := c^2
    let ae := (NCData.cEps c eps)^2
    let mu := fun W : ℝ => ((1-a)/(1-ae))*|W|^(2*(n : ℝ)*(ae-a))
    (∀ W < 0, 0 < mu W ∧ DifferentiableAt ℝ mu W) ∧
    (∀ v, mu (coordV n v) = ((1-a)/(1-ae))*|v|^(ae-a)) := by
  intro a ae mu
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hPos : 0 < (1-a)/(1-ae) := div_pos (sub_pos.mpr hc) (sub_pos.mpr hce)
  constructor
  · intro W hW
    have hAbs := abs_pos.mpr hW.ne
    exact ⟨mul_pos hPos (Real.rpow_pos_of_pos hAbs _),
      ((differentiableAt_abs hW.ne).rpow_const (Or.inl hAbs.ne')).const_mul _⟩
  · intro v
    have hExp : 1/(2*(n : ℝ))*(2*(n : ℝ)*(ae-a)) = ae-a := by
      field_simp
    dsimp only [mu,coordV]
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _),
      ← Real.rpow_mul (abs_nonneg v),hExp]

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4, E1 and E2).
The frozen solutions in the common chart satisfy the integrated
difference-energy inequalities on the prescribed matching triangle.
The only curve traces are those on the matching curve. -/
theorem rr64c1_prescribedSourceEnergy {n : ℕ} {c Λ eps u b : ℝ}
    (hΛ : Λ < 0) (hc : NCData.cEps c eps ≠ 0) (hn : 0 < n)
    (hu : u ≤ b) (hb : b < 0)
    (hc₁ : c^2 < 1) (hce₁ : (NCData.cEps c eps)^2 < 1)
    {D : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D O r phi)
    (hsolE : IsDoubleNullSolution 3 Λ D OE rE phiE) :
    let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
    let s := Function.invFunOn t (Icc u b)
    let T := (Icc u b ×ˢ Icc (t u) (t b)) ∩ {p | t p.1 ≤ p.2}
    let a := c^2
    let ae := (NCData.cEps c eps)^2
    let mu := fun W : ℝ => ((1-a)/(1-ae))*|W|^(2*(n : ℝ)*(ae-a))
    let P := fun p => mu p.2*partialV D phiE p-(1-eps)*partialV D phi p
    let Q := fun p => partialU D phiE p-(1-eps)*partialU D phi p
    let au := fun p => partialU D rE p/rE p
    let bv := fun p => mu p.2*(partialV D rE p/rE p)
    let bu := fun p => partialV D rE p/rE p
    let G := fun p => -(1-eps)*
      ((au p-partialU D r p/r p)*partialV D phi p+(bv p-partialV D r p/r p)*partialU D phi p)
    let H := fun p => -au p*(mu p.2)⁻¹*P p-(1-eps)*
      ((au p*(mu p.2)⁻¹-partialU D r p/r p)*partialV D phi p+
        (bu p-partialV D r p/r p)*partialU D phi p)
    T ⊆ D → T ⊆ closure (interior D) →
    (∀ p ∈ T, 0 < r p ∧ 0 < rE p ∧ 0 ≤ partialV D rE p) →
    (∫ y in t u..t b, (P (u,y))^2)+(∫ p in T, (P p)^2/|p.1|) ≤
      (∫ y in t u..t b, (P (s y,y))^2)+(∫ p in T,
        |-au p-1/(|p.1|)| *(P p)^2+|bv p| *|P p| *|Q p|+|G p| *|P p|) ∧
    (∫ x in u..b, |x|^(c^2)*(Q (x,t b))^2) ≤
      (∫ x in u..b, |x|^(c^2)*(Q (x,t x))^2)+(∫ p in T, |p.1|^(c^2)*|Q p| *|H p|) := by
  intro t s T a ae mu P Q au bv bu G H hTD hInt hRows
  obtain ⟨htc,hsc,hV,hs,ht,hJ,hInv,_⟩ := rr64c1_matchingGeometry hΛ hc hn hu hb
  change Continuous t at htc
  change ContinuousOn s (Icc (t u) (t b)) at hsc
  change t u ≤ t b at hV
  change MapsTo s (Icc (t u) (t b)) (Icc u b) at hs
  change MapsTo t (Icc u b) (Icc (t u) (t b)) at ht
  change ∀ x ∈ Icc u b, ∀ y ∈ Icc (t u) (t b), t x ≤ y ↔ x ≤ s y at hInv
  have hJneg (p : ℝ × ℝ) (hp : p ∈ T) : p.2 < 0 := hJ hp.1.2
  have hFactor : ∀ W < 0, 0 < mu W ∧ DifferentiableAt ℝ mu W :=
    (rr64c1_chartFactorInV (eps := eps) hn hc₁ hce₁).1
  obtain ⟨hP,hQ,hau,hbv,hbu,hG,hH,hTP,hTQ⟩ :=
    rr64c1_sourceEnergySlices (eps := eps) hsol hsolE hTD hInt
      (fun p hp => (hRows p hp).1.ne') (fun p hp => (hRows p hp).2.1.ne')
      (fun p hp => (hFactor p.2 (hJneg p hp)).1.ne')
      (fun p hp => (hFactor p.2 (hJneg p hp)).2.differentiableWithinAt)
  apply rr64c1_triangleEnergy (a := c^2) (P₁ := partialU D P) (Q₁ := partialV D Q)
    hu hb hV (fun _ hy => hs hy) (fun _ hx => ht hx) hInv hsc htc hP hQ hau hbv hbu hG hH
  · intro y hy x hx
    have hLine : MapsTo (fun z => (z,y)) (Icc u (s y)) T := by
      intro z hz
      have hzb : z ∈ Icc u b := ⟨hz.1,hz.2.trans (hs hy).2⟩
      exact ⟨⟨hzb,hy⟩,(hInv z hzb y hy).2 hz.2⟩
    exact hTP hLine hx
  · intro x hx y hy
    have hLine : MapsTo (fun z => (x,z)) (Icc (t x) (t b)) T :=
      fun _ hz => ⟨⟨hx,⟨(ht hx).1.trans hz.1,hz.2⟩⟩,hz.1⟩
    exact ⟨(hTQ hLine hy).1,(hTQ hLine hy).2,
      div_nonneg (hRows _ (hLine hy)).2.2 (hRows _ (hLine hy)).2.1.le⟩

end CriticalCollapse.RrChainE
