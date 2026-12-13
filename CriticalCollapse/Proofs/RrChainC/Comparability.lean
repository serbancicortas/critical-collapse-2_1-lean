module

public import CriticalCollapse.Proofs.RrChainC.Coordinate
public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.ConeC0Minus

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe Rrx294 Elem

/-- Source C0 estimates II (L.1685-L.1686): reciprocal comparison of
the literal gamma weight is equivalent to the normalized inverse-gamma
comparison used by the outgoing-coordinate integrand. -/
theorem gammaComparison_normalized {A U W a m G : ℝ}
    (hA : 0 < A) (hU : 0 < U) (hW : 0 ≤ W) (hG : 0 < G)
    (hlo : A⁻¹*(U^2+W^m*U^(-a))⁻¹ ≤ G)
    (hhi : G ≤ A*(U^2+W^m*U^(-a))⁻¹) :
    A⁻¹*(U^(a+2)+W^m) ≤ U^a/G ∧ U^a/G ≤ A*(U^(a+2)+W^m) := by
  have hB : 0 < U^2+W^m*U^(-a) := by positivity
  have hnorm : U^a*(U^2+W^m*U^(-a)) = U^(a+2)+W^m := by
    have h1 : U^a*U^2 = U^(a+2) := by rw [← Real.rpow_two,← Real.rpow_add hU]
    have h2 : U^a*(W^m*U^(-a)) = W^m := by
      rw [mul_left_comm,← Real.rpow_add hU]
      simp
    rw [mul_add,h1,h2]
  have hi1 := inv_anti₀ hG hhi
  have hi2 := inv_anti₀ (mul_pos (inv_pos.mpr hA) (inv_pos.mpr hB)) hlo
  simp only [mul_inv_rev,inv_inv] at hi1 hi2
  constructor
  · have h := mul_le_mul_of_nonneg_left hi1 (Real.rpow_nonneg hU.le a)
    rw [div_eq_mul_inv,← hnorm]
    nlinarith only [h]
  · have h := mul_le_mul_of_nonneg_left hi2 (Real.rpow_nonneg hU.le a)
    rw [div_eq_mul_inv,← hnorm]
    nlinarith only [h]

/-- Graph node P:region-ii-epsilon-part-2-proposition#tilde-v-comparability
(BNASM-CLOSE L.57-L.59): the explicit first-Jacobian and coordinate bounds,
from the full background C0 conclusion, including all four comparisons and
all six continuous extensions. The gamma premise uses its literal inverse
weight; its normalized form is derived in the proof.
The constant A is the fixed background constant, before epsilon is selected. -/
theorem tildeVComparability_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn A : ℝ} (hA : 1 ≤ A)
    {eps vC VC : ℝ} (heps : 0 < eps) (heps1 : eps < 1) (hVC1 : |VC| ≤ 1)
    (D : NonCollapsingInteriorData (uEps eps) eps Λ)
    (E : NonCollapsingExteriorData D vC VC 0)
    (hdomain : E.domain = regionIIV n c Λ uIn ∪ coneC0Minus uIn)
    (hRiiC0 :
      (∀ p ∈ regionIIV n c Λ uIn,
        A⁻¹*|p.1| ≤ E.radius p ∧ E.radius p ≤ A*|p.1| ∧
        A⁻¹*(|p.1|^2+|p.2|^(2*(n : ℝ)-1)*|p.1|^(-(c^2)))⁻¹ ≤
          E.OmegaSq p/partialV E.domain E.radius p ∧
        E.OmegaSq p/partialV E.domain E.radius p ≤
          A*(|p.1|^2+|p.2|^(2*(n : ℝ)-1)*|p.1|^(-(c^2)))⁻¹ ∧
        A⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) ≤ partialV E.domain E.radius p ∧
        partialV E.domain E.radius p ≤ A*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) ∧
        A⁻¹*|p.1|^(c^2) ≤ E.OmegaSq p ∧ E.OmegaSq p ≤ A*|p.1|^(c^2)) ∧
      ContinuousOn E.radius E.domain ∧
      ContinuousOn (partialU E.domain E.radius) E.domain ∧
      ContinuousOn (fun p => E.OmegaSq p/partialV E.domain E.radius p) E.domain ∧
      ContinuousOn (partialV E.domain E.radius) E.domain ∧
      ContinuousOn (fun p => Real.sqrt (E.OmegaSq p)) E.domain ∧
      ContinuousOn (partialU E.domain (partialV E.domain E.radius)) E.domain) :
    ∀ V ∈ Icc VC 0,
      A⁻¹*(4 : ℝ)^(-(c^2+2)) ≤ derivWithin
        (tildeV eps (c^2) |uEps eps|
          (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)))
        (Icc VC 0) V ∧
      derivWithin
        (tildeV eps (c^2) |uEps eps|
          (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)))
        (Icc VC 0) V ≤ 4*A ∧
      A⁻¹*(4 : ℝ)^(-(c^2+2))*|V| ≤
        |tildeV eps (c^2) |uEps eps|
          (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)) V| ∧
      |tildeV eps (c^2) |uEps eps|
          (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)) V| ≤
        4*A*|V| := by
  have hVC : VC < 0 := E.hVCV0
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg heps).ne
  have hT1 : |uEps eps| ≤ 1 := by
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_pos.mpr heps).le)
  have hm : 0 ≤ 2*(n : ℝ)-1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let g : ℝ → ℝ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
  have hgc : ContinuousOn g (Icc VC 0) := by
    have hp : ContinuousOn (fun x : ℝ => (uEps eps,x)) (Icc VC 0) := by fun_prop
    exact hRiiC0.2.2.2.1.comp hp (fun x hx => E.cone x hx)
  have hgp : ∀ x ∈ Icc VC 0, 0 < g x := by
    intro x hx
    exact div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x hx)) (E.dRadius_pos x hx)
  have hweight : ContinuousOn (fun x : ℝ => |uEps eps|^(c^2+2)+|x|^(2*(n : ℝ)-1))
      (Icc VC 0) := continuousOn_const.add
    (continuous_abs.continuousOn.rpow_const (fun _ _ => Or.inr hm))
  have hnorm : ContinuousOn (fun x => |uEps eps|^(c^2)/g x) (Icc VC 0) :=
    continuousOn_const.div hgc (fun x hx => (hgp x hx).ne')
  have hb : ∀ x ∈ Ico VC 0,
      A⁻¹*(|uEps eps|^(c^2+2)+|x|^(2*(n : ℝ)-1)) ≤ |uEps eps|^(c^2)/g x ∧
      |uEps eps|^(c^2)/g x ≤ A*(|uEps eps|^(c^2+2)+|x|^(2*(n : ℝ)-1)) := by
    intro x hx
    have hp := E.cone x (Ico_subset_Icc_self hx)
    rw [hdomain] at hp
    have hpr : (uEps eps,x) ∈ regionIIV n c Λ uIn := by
      rcases hp with hp | hp
      · exact hp
      · exact False.elim (hx.2.ne (hp.2.2))
    exact gammaComparison_normalized (by linarith) hT (abs_nonneg x)
      (hgp x (Ico_subset_Icc_self hx))
      (hRiiC0.1 _ hpr).2.2.1 (hRiiC0.1 _ hpr).2.2.2.1
  have hclosure : closure (Ico VC 0) = Icc VC 0 := closure_Ico hVC.ne
  have hlo : ∀ x ∈ Icc VC 0,
      A⁻¹*(|uEps eps|^(c^2+2)+|x|^(2*(n : ℝ)-1)) ≤ |uEps eps|^(c^2)/g x := by
    intro x hx
    exact le_on_closure (fun x hx => (hb x hx).1)
      (hclosure.symm ▸ hweight.const_mul A⁻¹) (hclosure.symm ▸ hnorm) (hclosure.symm ▸ hx)
  have hhi : ∀ x ∈ Icc VC 0,
      |uEps eps|^(c^2)/g x ≤ A*(|uEps eps|^(c^2+2)+|x|^(2*(n : ℝ)-1)) := by
    intro x hx
    exact le_on_closure (fun x hx => (hb x hx).2)
      (hclosure.symm ▸ hnorm) (hclosure.symm ▸ hweight.const_mul A) (hclosure.symm ▸ hx)
  have hC0 : ∀ x ∈ Icc VC 0,
      A⁻¹*(|uEps eps|^(c^2+2)+|x|^(2*(n : ℝ)-1)) ≤ 2*|uEps eps|^(c^2)/g x ∧
      2*|uEps eps|^(c^2)/g x ≤ 2*A*(|uEps eps|^(c^2+2)+|x|^(2*(n : ℝ)-1)) := by
    intro x hx
    have hpos : 0 < |uEps eps|^(c^2)/g x := div_pos (Real.rpow_pos_of_pos hT _) (hgp x hx)
    rw [mul_div_assoc]
    constructor <;> nlinarith [hlo x hx,hhi x hx]
  exact rrP_negativeCoordinateComparison hA hT hT1 (by positivity) hm heps heps1
    (NCAsym.uEpsChoice eps heps).2 hVC hVC1
    (renormalizedCoordinate_jacobianContinuous (a := c^2) E) hC0

end CriticalCollapse.RrChainC
