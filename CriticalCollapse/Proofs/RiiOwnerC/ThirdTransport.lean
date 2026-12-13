module

public import CriticalCollapse.Proofs.RiiOwnerB.SourceTransport
public import CriticalCollapse.Proofs.RiiOwnerC.ProductJets

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory DoubleNull

/-- Auxiliary transport calculus for arXiv v1 L.1840--1783 and L.1793--1794:
two V differentiations commute with the horizontal transport derivative,
including one-sided domain edges, and give the literal integral identity. -/
theorem twiceDifferentiatedTransport_integral {u a V : ℝ} {D : Set (ℝ × ℝ)}
    {F g : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) (hF : ContDiffOn ℝ 3 F D)
    (htransport : EqOn (partialU D F) g D)
    (hua : u ≤ a) (hseg : ∀ t ∈ Icc u a, (t,V) ∈ D) :
    partialV D (partialV D F) (u,V) = partialV D (partialV D F) (a,V) +
      ∫ t in a..u, partialV D (partialV D g) (t,V) := by
  have hFV : ContDiffOn ℝ 1 (partialV D (partialV D F)) D :=
    contDiffOn_partialV (contDiffOn_partialV hF hD) hD
  rw [RiiOwnerB.partialU_integral hD hFV hua hseg]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_ge hua] at ht
  have hcomm := Calc.iterate_partialV_partialU_comm hD hcl 2 hF (hseg t ht)
  have he := Calc.iterate_partialV_congr 2 htransport (hseg t ht)
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq] at hcomm he
  exact hcomm.symm.trans he

/-- Auxiliary identity for #dV3-phi (arXiv v1 L.1840--1783): the exact
twice differentiated scalar transport formula, proved from the frozen field
equation. Radius positivity is explicit only in this analytic helper. -/
theorem scalarThird_integral {Λ u a V : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 4 Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) (hr : ∀ p ∈ D, 0 < r p)
    (hua : u ≤ a) (hseg : ∀ t ∈ Icc u a, (t,V) ∈ D) :
    partialV D (partialV D (fun q => Real.sqrt (r q) * partialV D φ q)) (u,V) =
      partialV D (partialV D (fun q => Real.sqrt (r q) * partialV D φ q)) (a,V) -
        ∫ t in a..u, partialV D (partialV D
          (fun q => (1/(2*Real.sqrt (r q))) * partialV D r q * partialU D φ q)) (t,V) := by
  have hr3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hsqrt : ContDiffOn ℝ 3 (fun p => Real.sqrt (r p)) D :=
    hr3.sqrt (fun p hp => (hr p hp).ne')
  have hφv : ContDiffOn ℝ 3 (partialV D φ) D := contDiffOn_partialV hsol.2.2.2.2.1 hsol.2.1
  have hφu : ContDiffOn ℝ 3 (partialU D φ) D := contDiffOn_partialU hsol.2.2.2.2.1 hsol.2.1
  have hrv : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr3 hsol.2.1
  have hquot : ContDiffOn ℝ 2 (fun p => 1/(2*Real.sqrt (r p))) D :=
    contDiffOn_const.div (contDiffOn_const.mul (hsqrt.of_le (by norm_num)))
      (fun p hp => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hr p hp)).ne')
  let g := fun q => (1/(2*Real.sqrt (r q))) * partialV D r q * partialU D φ q
  have hg : ContDiffOn ℝ 2 g D := (hquot.mul hrv).mul (hφu.of_le (by norm_num))
  have hsol2 : IsDoubleNullSolution 2 Λ D Ω2 r φ :=
    ⟨by norm_num, hsol.2.1, hsol.2.2.1.of_le (by norm_num),
      hsol.2.2.2.1.of_le (by norm_num), hsol.2.2.2.2.1.of_le (by norm_num), hsol.2.2.2.2.2⟩
  have htransport : EqOn (partialU D (fun q => Real.sqrt (r q) * partialV D φ q))
      (fun q => 0 - g q) D := by
    intro p hp
    rw [RiiOwnerB.weightedWave_partialU hsol2 hp (hr p hp)]
    dsimp [g]
    ring
  have hz : partialV D (fun _ => (0:ℝ)) = (fun _ => (0:ℝ)) := by
    funext p; simp [partialV]
  have hneg : ∀ p ∈ D, partialV D (partialV D (fun q => 0-g q)) p =
      -partialV D (partialV D g) p := by
    intro p hp
    simpa only [hz, zero_sub] using partialV2_sub hsol.2.1 (contDiffOn_const (c := (0:ℝ))) hg hp
  rw [twiceDifferentiatedTransport_integral hsol.2.1 hcl (hsqrt.mul hφv) htransport hua hseg]
  have hi : (∫ t in a..u, partialV D (partialV D (fun q => 0-g q)) (t,V)) =
      ∫ t in a..u, -partialV D (partialV D g) (t,V) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_ge hua] at ht
    exact hneg _ (hseg t ht)
  rw [hi, intervalIntegral.integral_neg]
  rfl

/-- Source-domain adapter for #dV3-phi (arXiv v1 L.1840--1783): the literal
twice differentiated scalar formula on frozen Region II. Horizontal segment
containment and commutation at both source edges are proved internally. -/
theorem regionII_scalarThird_integral {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 4 Λ (regionIIV n c Λ uIn) Ω2 r φ)
    (hr : ∀ p ∈ regionIIV n c Λ uIn, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ regionIIV n c Λ uIn) :
    let R := regionIIV n c Λ uIn
    let a := uCurve c Λ (-|p.2|^(2*n))
    partialV R (partialV R (fun q => Real.sqrt (r q) * partialV R φ q)) p =
      partialV R (partialV R (fun q => Real.sqrt (r q) * partialV R φ q)) (a,p.2) -
        ∫ t in a..p.1, partialV R (partialV R
          (fun q => (1/(2*Real.sqrt (r q))) * partialV R r q * partialU R φ q)) (t,p.2) := by
  intro R a
  have hhor := RiiOwnerB.regionIIV_horizontal hn hc hΛ hp
  exact scalarThird_integral hsol (RiiOwnerB.regionIIV_calculus hn hc hΛ).2 hr hhor.1 hhor.2

/-- Exact third-lapse transport identity for #dV3-lapse-cancellation
(arXiv v1 L.1852--1794), before splitting the differentiated source into its
four Leibniz terms. It follows from the actual wave equation and C4 regularity. -/
theorem lapseThird_integral {Λ u a V : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 4 Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) (hua : u ≤ a)
    (hseg : ∀ t ∈ Icc u a, (t,V) ∈ D) :
    let l := fun p => Real.log (Ω2 p)
    partialV D (partialV D (partialV D l)) (u,V) =
      partialV D (partialV D (partialV D l)) (a,V) +
        ∫ t in a..u, partialV D (partialV D (fun q =>
          (Λ/2)*Ω2 q - partialU D φ q * partialV D φ q)) (t,V) := by
  intro l
  have hl : ContDiffOn ℝ 4 l D := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  apply twiceDifferentiatedTransport_integral hsol.2.1 hcl (contDiffOn_partialV hl hsol.2.1) _ hua hseg
  intro p hp
  have hw := (hsol.2.2.2.2.2.2 p hp).2.2.1
  dsimp only
  linarith only [hw]

end CriticalCollapse.RiiOwnerC
