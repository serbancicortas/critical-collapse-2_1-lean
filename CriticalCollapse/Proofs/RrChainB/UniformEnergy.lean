module

public import CriticalCollapse.Proofs.RrChainB.SupremumClosure

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §2.4): both truncated fluxes
are nonnegative, including at the outgoing edge and the centre. -/
theorem rr63Dc2I2_energyNonneg {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {uE : ℝ} {p : ℝ × ℝ} (huv : p.1 ≤ p.2) (huE : p.1 ≤ uE) :
    0 ≤ deltaEnergy D f uE p := by
  exact add_nonneg
    (intervalIntegral.integral_nonneg huv (fun _ _ => sq_nonneg _))
    (intervalIntegral.integral_nonneg (le_min huv huE) (fun _ _ => sq_nonneg _))

/-- Graph node RR-63-DC2-I2, F-term (RR-63D-C2 §2.4): the linear
forcing estimate and r_epsilon >= r/3 give the square-over-radius bound,
with the exact coefficient three, before integrating over the triangle. -/
theorem rr63Dc2I2_forcingSquare {F r rE Z CF eps theta : ℝ}
    (hr : 0 < r) (hcomp : r/3 ≤ rE)
    (hF : |F| ≤ CF*eps*theta⁻¹*r^2*Z) :
    F^2/rE ≤ 3*CF^2*eps^2*theta⁻¹^2*r^3*Z^2 := by
  have hrE : 0 < rE := lt_of_lt_of_le (by positivity) hcomp
  have hright : 0 ≤ CF*eps*theta⁻¹*r^2*Z := (abs_nonneg F).trans hF
  have hsq := (sq_le_sq₀ (abs_nonneg F) hright).2 hF
  rw [sq_abs] at hsq
  apply (div_le_iff₀ hrE).2
  have hm := mul_le_mul_of_nonneg_left hcomp
    (show 0 ≤ 3*CF^2*eps^2*theta⁻¹^2*r^3*Z^2 by positivity)
  nlinarith only [hsq,hm]

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §2.4, F-term and Cubic
term): the actual PDE energy inequality and slicing yield the normalized
supremum step. The inputs are analytic coefficient, forcing and weight
majorants, rather than an assumed energy inequality. The qualitative
finite supremum is used only to make taking its supremum legitimate. -/
theorem rr63Dc2I2_pdeSupremumStep
    {D : Set (ℝ × ℝ)} {f rE r Z X F : ℝ × ℝ → ℝ}
    {uE eps theta CB CF CS T a : ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (he : 0 < eps) (hCB : 0 ≤ CB)
    (hsub : deltaTriangle uE p ⊆ D)
    (hc : ∀ s, (s,s) ∈ deltaTriangle uE p →
      partialU D f (s,s) = 0 ∧ partialV D f (s,s) = 0)
    (hcone : ∀ t, (uE,t) ∈ deltaTriangle uE p → partialV D f (uE,t) = 0)
    (hw : ∀ z ∈ deltaTriangle uE p,
      2*rE z*partialU D (partialV D f) z+
        partialU D rE z*partialV D f z+partialV D rE z*partialU D f z = F z)
    (hr : ∀ z ∈ deltaTriangle uE p, 0 ≤ r z)
    (hrpos : ∀ z ∈ deltaTriangle uE p, z.1 < z.2 → 0 < r z)
    (hZ : ∀ z ∈ deltaTriangle uE p, 0 < Z z)
    (hcomp : ∀ z ∈ deltaTriangle uE p, r z/3 ≤ rE z)
    (hmono : ∀ q ∈ deltaTriangle uE p, ∀ z ∈ deltaTriangle uE q,
      r z ≤ r q ∧ Z z ≤ Z q)
    (hgap : ∀ q ∈ deltaTriangle uE p, q.2-q.1 ≤ 4*r q)
    (hcoef : ∀ q ∈ deltaTriangle uE p, ∀ z ∈ deltaTriangle uE q, z.1 < z.2 →
      2*(|partialV D rE z-1/2|+|partialU D rE z+1/2|)/rE z ≤
        2*CB*r q*(X q)^a)
    (hF : ∀ z ∈ deltaTriangle uE p,
      |F z| ≤ CF*eps*theta⁻¹*(r z)^2*Z z)
    (hS : ∀ q ∈ deltaTriangle uE p, (r q)^2*(X q)^a ≤ CS*T)
    (hX : ∀ q ∈ deltaTriangle uE p, 0 ≤ X q)
    (hbounded : BddAbove ((fun q => deltaEnergy D f uE q /
      (eps^2*(r q)^5*(Z q)^2)) '' {q ∈ deltaTriangle uE p | q.1 < q.2})) :
    ∀ q ∈ deltaTriangle uE p, q.1 < q.2 →
      deltaEnergy D f uE q ≤
        (24*CF^2*theta⁻¹^2+16*CB*CS*T*
          sSup ((fun z => deltaEnergy D f uE z/(eps^2*(r z)^5*(Z z)^2)) ''
            {z ∈ deltaTriangle uE p | z.1 < z.2}))*eps^2*(r q)^5*(Z q)^2 := by
  let A := (fun z => deltaEnergy D f uE z/(eps^2*(r z)^5*(Z z)^2)) ''
    {z ∈ deltaTriangle uE p | z.1 < z.2}
  let M := sSup A
  intro q hq hlt
  have hrq := hr q hq
  have hZq := (hZ q hq).le
  have hXq := hX q hq
  have hM : 0 ≤ M := by
    apply le_trans (b := deltaEnergy D f uE q/(eps^2*(r q)^5*(Z q)^2))
    · exact div_nonneg (rr63Dc2I2_energyNonneg hq.2.2.1 hq.2.1) (by positivity)
    · exact le_csSup hbounded (mem_image_of_mem _ ⟨hq,hlt⟩)
  have hW : ∀ z ∈ deltaTriangle uE q,
      deltaEnergy D f uE z ≤ M*eps^2*(r q)^5*(Z q)^2 := by
    intro z hz
    have hzp := rr63Dc2I2_triangleNested hq hz
    by_cases hzlt : z.1 < z.2
    · have hden : 0 < eps^2*(r z)^5*(Z z)^2 := by
        exact mul_pos (mul_pos (sq_pos_of_pos he) (pow_pos (hrpos z hzp hzlt) _))
          (sq_pos_of_pos (hZ z hzp))
      have H := (div_le_iff₀ hden).mp
        (le_csSup hbounded (mem_image_of_mem _ ⟨hzp,hzlt⟩))
      have hpow := mul_le_mul
        (pow_le_pow_left₀ (hr z hzp) (hmono q hq z hz).1 5)
        (pow_le_pow_left₀ (hZ z hzp).le (hmono q hq z hz).2 2)
        (by positivity) (by positivity : 0 ≤ (r q)^5)
      have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg hM (sq_nonneg eps))
      dsimp only [A,M] at H hm ⊢
      nlinarith only [H,hm]
    · have heq : z.2 = z.1 := le_antisymm (not_lt.mp hzlt) hz.2.2.1
      have hzE := hz.2.1
      simp only [deltaEnergy,heq,min_eq_left hzE,intervalIntegral.integral_same,
        zero_add]
      positivity
  let L := 2*CB*r q*(X q)^a
  let G := 3*CF^2*eps^2*theta⁻¹^2*(r q)^3*(Z q)^2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hsubq := (rr63Dc2I2_triangleNested hq).trans hsub
  have HI := rr63C_truncatedEnergyInequality hD hf hq.2.2.1 hq.2.1 hsubq
    (fun s hs => hc s (rr63Dc2I2_triangleNested hq
      ⟨hs.1,hs.2.trans (min_le_right _ _),le_rfl,hs.2.trans (min_le_left _ _)⟩))
    (fun t ht => hcone t (rr63Dc2I2_triangleNested hq
      ⟨hq.2.1,le_rfl,ht.1,ht.2⟩))
    (fun z hz => hw z (rr63Dc2I2_triangleNested hq hz))
    (fun z hz hzlt => (div_pos
      (hrpos z (rr63Dc2I2_triangleNested hq hz) hzlt) (by norm_num : (0 : ℝ) < 3)).trans_le
        (hcomp z (rr63Dc2I2_triangleNested hq hz)))
    (hcoef q hq) (G := fun _ => G) continuousOn_const (fun _ _ => hG) (by
      intro z hz hzlt
      have hzp := rr63Dc2I2_triangleNested hq hz
      have H := rr63Dc2I2_forcingSquare (hrpos z hzp hzlt) (hcomp z hzp) (hF z hzp)
      have hpow := mul_le_mul
        (pow_le_pow_left₀ (hr z hzp) (hmono q hq z hz).1 3)
        (pow_le_pow_left₀ (hZ z hzp).le (hmono q hq z hz).2 2)
        (by positivity) (by positivity : 0 ≤ (r q)^3)
      exact H.trans (by
        dsimp only [G]
        nlinarith only [mul_le_mul_of_nonneg_left hpow
          (show 0 ≤ 3*CF^2*eps^2*theta⁻¹^2 by positivity)]))
  have HM := rr63Dc2I2_majorantIntegral hD hf hq.2.2.1 hq.2.1 hsubq hW hL hG
  have H := HI.trans HM
  have hwidth := mul_le_mul_of_nonneg_left (hgap q hq)
    (mul_nonneg (mul_nonneg (show 0 ≤ 2*L by positivity) hM)
      (show 0 ≤ eps^2*(r q)^5*(Z q)^2 by positivity))
  have harea := pow_le_pow_left₀ (sub_nonneg.mpr hq.2.2.1) (hgap q hq) 2
  have hforcing := mul_le_mul_of_nonneg_left harea (show 0 ≤ G/2 by positivity)
  have hcubic := mul_le_mul_of_nonneg_left (hS q hq)
    (show 0 ≤ 16*CB*M*eps^2*(r q)^5*(Z q)^2 by positivity)
  dsimp only [L,G] at H hwidth hforcing
  change deltaEnergy D f uE q ≤
    (24*CF^2*theta⁻¹^2+16*CB*CS*T*M)*eps^2*(r q)^5*(Z q)^2
  nlinarith only [H,hwidth,hforcing,hcubic]

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §2.4): combining the PDE
identity, slicing, finite normalized supremum and the half-size threshold
gives the improved weighted energy with explicit coefficient 48 CF squared.
No quantitative bound on the Taylor majorant enters this implication.
The coefficient/forcing majorants still need their source instantiation. -/
theorem rr63Dc2I2_uniformEnergy
    {D : Set (ℝ × ℝ)} {f rE r Z X F : ℝ × ℝ → ℝ}
    {uE eps theta CB CF CS T a : ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (he : 0 < eps) (hCB : 0 ≤ CB)
    (hsub : deltaTriangle uE p ⊆ D)
    (hc : ∀ s, (s,s) ∈ deltaTriangle uE p →
      partialU D f (s,s) = 0 ∧ partialV D f (s,s) = 0)
    (hcone : ∀ t, (uE,t) ∈ deltaTriangle uE p → partialV D f (uE,t) = 0)
    (hw : ∀ z ∈ deltaTriangle uE p,
      2*rE z*partialU D (partialV D f) z+
        partialU D rE z*partialV D f z+partialV D rE z*partialU D f z = F z)
    (hr : ∀ z ∈ deltaTriangle uE p, 0 ≤ r z)
    (hrpos : ∀ z ∈ deltaTriangle uE p, z.1 < z.2 → 0 < r z)
    (hZ : ∀ z ∈ deltaTriangle uE p, 0 < Z z)
    (hcomp : ∀ z ∈ deltaTriangle uE p, r z/3 ≤ rE z)
    (hmono : ∀ q ∈ deltaTriangle uE p, ∀ z ∈ deltaTriangle uE q,
      r z ≤ r q ∧ Z z ≤ Z q)
    (hgap : ∀ q ∈ deltaTriangle uE p, q.2-q.1 ≤ 4*r q)
    (hcoef : ∀ q ∈ deltaTriangle uE p, ∀ z ∈ deltaTriangle uE q, z.1 < z.2 →
      2*(|partialV D rE z-1/2|+|partialU D rE z+1/2|)/rE z ≤
        2*CB*r q*(X q)^a)
    (hF : ∀ z ∈ deltaTriangle uE p,
      |F z| ≤ CF*eps*theta⁻¹*(r z)^2*Z z)
    (hS : ∀ q ∈ deltaTriangle uE p, (r q)^2*(X q)^a ≤ CS*T)
    (hX : ∀ q ∈ deltaTriangle uE p, 0 ≤ X q)
    (hbounded : BddAbove ((fun q => deltaEnergy D f uE q /
      (eps^2*(r q)^5*(Z q)^2)) '' {q ∈ deltaTriangle uE p | q.1 < q.2}))
    (hsmall : 16*CB*CS*T ≤ 1/2) :
    ∀ q ∈ deltaTriangle uE p,
      deltaEnergy D f uE q ≤ 48*CF^2*theta⁻¹^2*eps^2*(r q)^5*(Z q)^2 := by
  let S := {q ∈ deltaTriangle uE p | q.1 < q.2}
  have HB : BddAbove ((fun q => deltaEnergy D f uE q /
      (eps^2*((r q)^5*(Z q)^2))) '' S) := by
    simpa only [mul_assoc] using hbounded
  have Hstep := rr63Dc2I2_pdeSupremumStep hD hf he hCB hsub hc hcone hw hr hrpos hZ
    hcomp hmono hgap hcoef hF hS hX hbounded
  have H := rr63Dc2I2_supremumClosure (S := S) (E := deltaEnergy D f uE)
    (W := fun q => (r q)^5*(Z q)^2) (C := 24*CF^2*theta⁻¹^2)
    (k := 16*CB*CS*T) he
    (fun q hq => mul_pos (pow_pos (hrpos q hq.1 hq.2) _) (sq_pos_of_pos (hZ q hq.1)))
    (fun q hq => rr63Dc2I2_energyNonneg hq.1.2.2.1 hq.1.2.1) HB hsmall
    (fun q hq => by simpa only [mul_assoc] using Hstep q hq.1 hq.2)
  intro q hq
  by_cases hlt : q.1 < q.2
  · have HH := H q ⟨hq,hlt⟩
    nlinarith only [HH]
  · have heq : q.2 = q.1 := le_antisymm (not_lt.mp hlt) hq.2.2.1
    have hqE := hq.2.1
    simp only [deltaEnergy,heq,min_eq_left hqE,intervalIntegral.integral_same,zero_add]
    have hrq := hr q hq
    positivity

end CriticalCollapse.RrChainB
