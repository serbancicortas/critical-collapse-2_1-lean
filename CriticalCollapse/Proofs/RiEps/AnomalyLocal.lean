module

public import CriticalCollapse.Proofs.RiEps.AnomalyBounds

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter Topology DoubleNull

/-- RIEPS-CLOSE §3.3: outgoing within-domain derivatives preserve equality
on a relative neighbourhood, including at a boundary point. -/
theorem partialV_eventuallyEq {D : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    {f g : ℝ × ℝ → ℝ} (h : f =ᶠ[𝓝[D] q] g) :
    partialV D f =ᶠ[𝓝[D] q] partialV D g := by
  have hh := h.fderivWithin (𝕜 := ℝ)
  exact hh.mono fun x hx => congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) hx

/-- Graph node RIE-A3 (RIEPS-CLOSE L108–117, A3.1): the exact logarithmic
third derivative requires nonvanishing only at the evaluation point.
All three derivatives use the frozen within-domain convention. -/
theorem partialV_log_third_local {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {p : ℝ × ℝ → ℝ} (hp : ContDiffOn ℝ 3 p D)
    {q : ℝ × ℝ} (hq : q ∈ D) (hpne : p q ≠ 0) :
    partialV D (partialV D (partialV D (fun x => Real.log (p x)))) q =
      partialV D (partialV D (partialV D p)) q * (p q)⁻¹ -
      3 * partialV D p q * partialV D (partialV D p) q * (p q)⁻¹^2 +
      2 * (partialV D p q)^3 * (p q)⁻¹^3 := by
  let p1 := partialV D p
  let p2 := partialV D p1
  let A := fun x => (p x)⁻¹
  have hp1 : ContDiffOn ℝ 2 p1 D := contDiffOn_partialV (n := 2) hp hD
  have hp2 : ContDiffOn ℝ 1 p2 D := contDiffOn_partialV (n := 1) hp1 hD
  have dp (x : ℝ × ℝ) (hx : x ∈ D) : DifferentiableWithinAt ℝ p D x :=
    hp.differentiableOn (by norm_num) x hx
  have dp1 (x : ℝ × ℝ) (hx : x ∈ D) : DifferentiableWithinAt ℝ p1 D x :=
    hp1.differentiableOn (by norm_num) x hx
  have hne : ∀ᶠ x in 𝓝[D] q, p x ≠ 0 :=
    (hp.continuousOn q hq).eventually (eventually_ne_nhds hpne)
  have hL : partialV D (fun x => Real.log (p x)) =ᶠ[𝓝[D] q]
      (fun x => p1 x*A x) := by
    filter_upwards [hne, self_mem_nhdsWithin] with x hn hx
    rw [GT03.partialV_log (hD x hx) (dp x hx) hn]
    dsimp [A,p1]
    ring
  have hL2 : partialV D (partialV D (fun x => Real.log (p x))) =ᶠ[𝓝[D] q]
      (fun x => p2 x*A x-(p1 x)^2*(A x)^2) := by
    filter_upwards [partialV_eventuallyEq hL, hne, self_mem_nhdsWithin] with x he hn hx
    rw [he, partialV_mul (f := p1) (g := A) (hD x hx) (dp1 x hx) ((dp x hx).inv hn),
      Cont180.partialV_inv' (hD x hx) hn (dp x hx)]
    dsimp [A,p1,p2]
    rw [inv_pow]
    ring
  have hL3 := (partialV_eventuallyEq hL2).self_of_nhdsWithin hq
  have dA : DifferentiableWithinAt ℝ A D q := (dp q hq).inv hpne
  have d2 : DifferentiableWithinAt ℝ p2 D q := hp2.differentiableOn (by norm_num) q hq
  rw [hL3,
    partialV_sub (f := fun x => p2 x*A x) (g := fun x => (p1 x)^2*(A x)^2) (hD q hq) (d2.mul dA) (((dp1 q hq).pow 2).mul (dA.pow 2)),
    partialV_mul (f := p2) (g := A) (hD q hq) d2 dA,
    partialV_mul (f := fun x => (p1 x)^2) (g := fun x => (A x)^2) (hD q hq) ((dp1 q hq).pow 2) (dA.pow 2),
    partialV_sq (hD q hq) (dp1 q hq), partialV_sq (hD q hq) dA,
    Cont180.partialV_inv' (hD q hq) hpne (dp q hq)]
  dsimp [A,p1,p2]
  rw [inv_pow]
  ring

/-- Graph node RIE-A3 (RIEPS-CLOSE L106–117): the source radius jet
bounds imply the sharp and crude anomaly estimates without any field
equations, centre data, or global nonvanishing premise. -/
theorem rieA3_local_radiusBounds {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D →
    ∀ r : ℝ × ℝ → ℝ, ContDiffOn ℝ 4 r D →
    ∀ q ∈ D, ∀ A V eps : ℝ, 0 ≤ A → A ≤ M → 0 < V →
    eps ∈ Icc (0 : ℝ) 1 → 1/4 ≤ partialV D r q →
    |partialV D (partialV D r) q| ≤ B*A/V →
    |partialV D (partialV D (partialV D r)) q| ≤ B*A/V^2 →
    |partialV D (partialV D (partialV D (partialV D r))) q| ≤ B*A/V^3 →
    eps*(2-eps)*|partialV D (partialV D (partialV D (fun x => Real.log (partialV D r x)))) q| ≤
      C*eps*A/V^3 ∧
    eps*(2-eps)*|partialV D (partialV D (partialV D (fun x => Real.log (partialV D r x)))) q| ≤
      C*eps/V^3 := by
  let L := 4*B+48*B^2*M+128*B^3*M^2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let C := 1+2*L*(1+M)
  have hC : 0 < C := by dsimp [C]; positivity
  have hLC : 2*L ≤ C := by dsimp [C]; nlinarith only [hL,hM,mul_nonneg hL hM]
  have hLMC : 2*L*M ≤ C := by dsimp [C]; nlinarith only [hL]
  refine ⟨C,hC,?_⟩
  intro D hD r hr q hq A V eps hA hAM hV he hp h2 h3 h4
  have hb := logRadiusThird_bound hp hA hAM hV hB h2 h3 h4
  have hid := partialV_log_third_local hD (contDiffOn_partialV (n := 3) hr hD) hq
    (ne_of_gt (by linarith only [hp]))
  rw [← hid] at hb
  have he0 : 0 ≤ eps := he.1
  have he1 : eps ≤ 1 := he.2
  have hec : 0 ≤ eps*(2-eps) := mul_nonneg he.1 (by linarith only [he.2])
  have hec2 : eps*(2-eps) ≤ 2*eps := by nlinarith only [sq_nonneg eps]
  have hs : eps*(2-eps)*|partialV D (partialV D (partialV D (fun x => Real.log (partialV D r x)))) q| ≤
      2*L*eps*A/V^3 := by
    calc
      _ ≤ (2*eps)*(L*A/V^3) := mul_le_mul hec2 hb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  constructor
  · exact hs.trans (by gcongr)
  · calc
      _ ≤ 2*L*eps*A/V^3 := hs
      _ ≤ 2*L*eps*M/V^3 := by gcongr
      _ = 2*L*M*eps/V^3 := by ring
      _ ≤ C*eps/V^3 := by gcongr

end CriticalCollapse.RiEps
