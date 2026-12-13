module

public import CriticalCollapse.Proofs.Cm232.Polynomial
public import CriticalCollapse.Proofs.Cm232.ScalarDomain
public import CriticalCollapse.Proofs.Cm232.Difference

@[expose] public section
namespace CriticalCollapse.Cm232.ScalarOnly
open Set

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2024): the background commuted equation at V=0, including all binomial
terms, with its highest mixed jet supplied by the source PDE. The point
may be any point of the background rectangle, including its boundary. -/
theorem background_coefficient_equations {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) {k n : ℕ} (hk : 2 ≤ k)
    {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (I ×ˢ J))
    (hR : ContDiffOn ℝ (k+1 : ℕ) r (I ×ˢ J))
    (hPhi : ContDiffOn ℝ k φ (I ×ˢ J))
    (hWave : ∀ p ∈ I ×ˢ J, 2*r p*partialU (I ×ˢ J) (partialV (I ×ˢ J) φ) p =
      -(partialU (I ×ˢ J) r p*partialV (I ×ˢ J) φ p) -
        partialV (I ×ˢ J) r p*partialU (I ×ˢ J) φ p)
    (hr : ∀ p ∈ I ×ˢ J, 0 < r p) (hn : n < k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    2 * mixedV I (I ×ˢ J) (n+1) φ p +
      ∑ l ∈ Finset.range (n+1), (n.choose l : ℝ) *
        (mixedV I (I ×ˢ J) (n-l) φ p *
            ((partialV (I ×ˢ J))^[l+1] (fun q => Real.log (r q))) p +
          ((partialV (I ×ˢ J))^[n+1-l] φ) p *
            partialU (I ×ˢ J) ((partialV (I ×ˢ J))^[l] (fun q => Real.log (r q))) p) = 0 := by
  have hw := scalar_commuted hI hJ hIn hJn hk hD hR hPhi hWave hr (by omega : n+1 ≤ k) hp
  obtain ⟨hU,hV⟩ := log_coefficients hD
    (hR.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hr hp
  have ht : (∑ l ∈ Finset.range n, (n.choose (l+1) : ℝ) *
      (mixedV I (I ×ˢ J) (n-(l+1)) φ p *
          ((partialV (I ×ˢ J))^[l+2] (fun q => Real.log (r q))) p +
        ((partialV (I ×ˢ J))^[n+1-(l+1)] φ) p *
          partialU (I ×ˢ J) ((partialV (I ×ˢ J))^[l+1] (fun q => Real.log (r q))) p)) =
      waveCommutator I (I ×ˢ J) r φ n p := by
    unfold waveCommutator
    apply Finset.sum_congr rfl
    intro l hl
    have hln := Finset.mem_range.mp hl
    rw [show n+1-(l+1) = n-(l+1)+1 by omega]
    ring
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero,
    id_eq, Nat.sub_zero, Nat.zero_add, Function.iterate_one]
  rw [hU,hV,ht]
  linear_combination hw

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2008–2012, L2019–2024): the source residual is placed on the right
of the commuted wave equation. Its explicit value under the source
hypotheses is proved by the on-domain theorem below. -/
theorem renormalizedPhiLemma_commutedEquation (I : Set ℝ) (D : Set (ℝ × ℝ))
    (r ψ : ℝ × ℝ → ℝ) (i : ℕ) (p : ℝ × ℝ) :
    2 * mixedV I D (i+1) ψ p + partialU D r p / r p * ((partialV D)^[i+1] ψ) p +
      partialV D r p / r p * mixedV I D i ψ p =
      -waveCommutator I D r ψ i p + renormalizedForcing I D r ψ i p := by
  unfold renormalizedForcing
  ring

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(main-2026-12-04.tex L2019–2032), on the actual D51 auxiliary domain:
the source residual is exactly the seven contributions in the six printed
lines, in their original order and with their original index ranges.
The domain may be any relatively open auxiliary domain inside the exterior
rectangle. In the application to D51, relative openness is m.relativeOpen;
no existence on the entire exterior rectangle is assumed. Background
and auxiliary normal jets are frozen within their respective domains;
R-MIX uses the derivative within the actual auxiliary u slice.
This scalar-only replacement implements 's exact fix; k ≥ 2
is the standing exterior-section order assumption (L1831, L1837).
Both domain uniqueness properties are derived from the nondegenerate
rectangles and relative openness, as required by. -/
theorem renormalizedPhiLemma_commutedEquationIdentity_onDomain
    {a b T S : ℝ} {k i : ℕ} (hk : 2 ≤ k) (hab : a < b) (hT : 0 < T) (hS : 0 < S)
    {r φ ra φa : ℝ × ℝ → ℝ}
    (hbgR : ContDiffOn ℝ (k+1 : ℕ) r (Icc a b ×ˢ Icc (-S) 0))
    (hbgPhi : ContDiffOn ℝ k φ (Icc a b ×ˢ Icc (-S) 0))
    (hbgWave : ∀ p ∈ Icc a b ×ˢ Icc (-S) 0,
      2*r p*partialU (Icc a b ×ˢ Icc (-S) 0)
        (partialV (Icc a b ×ˢ Icc (-S) 0) φ) p =
      -(partialU (Icc a b ×ˢ Icc (-S) 0) r p*partialV (Icc a b ×ˢ Icc (-S) 0) φ p) -
        partialV (Icc a b ×ˢ Icc (-S) 0) r p*partialU (Icc a b ×ˢ Icc (-S) 0) φ p)
    (hrbg : ∀ p ∈ Icc a b ×ˢ Icc (-S) 0, 0 < r p)
    {D : Set (ℝ × ℝ)} (hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 T))
    (haR : ContDiffOn ℝ (k+1 : ℕ) ra D) (haPhi : ContDiffOn ℝ k φa D)
    (haWave : ∀ p ∈ D, 2*ra p*partialU D (partialV D φa) p =
      -(partialU D ra p*partialV D φa p) - partialV D ra p*partialU D φa p)
    (hra : ∀ p ∈ D, 0 < ra p) (hi : i+1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ D) :
    let I := Icc a b
    let E := I ×ˢ Icc (-S) 0
    let F := {u : ℝ | (u,p.2) ∈ D}
    let P := fun n => ((partialV E)^[n] φ) (p.1,0)
    let Q := fun n => mixedV I E n φ (p.1,0)
    let U := fun n => partialU E ((partialV E)^[n] (fun q => Real.log (r q))) (p.1,0)
    let V := fun n => ((partialV E)^[n] (fun q => Real.log (r q))) (p.1,0)
    let UA := fun n => partialU D ((partialV D)^[n] (fun q => Real.log (ra q))) p
    let VA := fun n => ((partialV D)^[n] (fun q => Real.log (ra q))) p
    let W := fun j => p.2^j / (j.factorial : ℝ)
    renormalizedForcing F D ra (Ren227.renormalizedScalarField k E φ φa) i p =
      (∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
        ((i+j).choose l : ℝ) * W j * Q (i+j-l) * (V (l+1)-VA (l+1))) +
      (∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
        ((i+j).choose l : ℝ) * W j * P (i+j+1-l) * (U l-UA l)) +
      (∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc (i+1) (i+j),
        ((i+j).choose l : ℝ) * W j * (Q (i+j-l) * V (l+1) + P (i+j+1-l) * U l)) -
      W (k-i) * Q k * VA 1 -
      (∑ j ∈ Finset.Icc (k-i) k, ∑ l ∈ Finset.Icc (max 1 (i+j-k)) i,
        (i.choose l : ℝ) * W j * Q (i+j-l) * VA (l+1)) -
      (∑ j ∈ Finset.Icc (k-i) (k-1), ∑ l ∈ Finset.Icc (i+j+1-k) i,
        (i.choose l : ℝ) * W j * P (i+j+1-l) * UA l) +
      ∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc 1 i,
        W j * (((i+j).choose l : ℝ)-(i.choose l : ℝ)) *
          (Q (i+j-l) * VA (l+1) + P (i+j+1-l) * UA l) := by
  have hbgUnique : UniqueDiffOn ℝ (Icc a b ×ˢ Icc (-S) 0) :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by linarith))
  have haUnique : UniqueDiffOn ℝ D := by
    obtain ⟨O, hO, hDO⟩ := hrel
    rw [hDO, inter_comm]
    exact ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)).inter hO
  let I := Icc a b
  let E := I ×ˢ Icc (-S) 0
  let F := {u : ℝ | (u,p.2) ∈ D}
  let P := fun n => ((partialV E)^[n] φ) (p.1,0)
  let Q := fun n => mixedV I E n φ (p.1,0)
  let U := fun n => partialU E ((partialV E)^[n] (fun q => Real.log (r q))) (p.1,0)
  let V := fun n => ((partialV E)^[n] (fun q => Real.log (r q))) (p.1,0)
  let UA := fun n => partialU D ((partialV D)^[n] (fun q => Real.log (ra q))) p
  let VA := fun n => ((partialV D)^[n] (fun q => Real.log (ra q))) p
  let W := fun j => p.2^j / (j.factorial : ℝ)
  let c := fun n u => ((partialV E)^[n] φ) (u,0)
  have hpR : p ∈ Icc a b ×ˢ Icc 0 T := by
    obtain ⟨O,_,hDO⟩ := hrel
    rw [hDO] at hp
    exact hp.2
  have h0 : (0 : ℝ) ∈ Icc (-S) 0 := ⟨by linarith,le_rfl⟩
  have hIn : I.Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hKn : (Icc (-S) (0 : ℝ)).Nontrivial :=
    ⟨-S,⟨le_rfl,by linarith⟩,0,h0,by linarith⟩
  have hc : ∀ n ≤ k, DifferentiableOn ℝ (c n) I :=
    fun n hn u hu => scalar_jet_differentiable_u ordConnected_Icc ordConnected_Icc
      hIn hKn hk hbgUnique hbgR hbgPhi hbgWave hrbg hn (p := (u,0)) ⟨hu,h0⟩
  have hrep : Ren227.renormalizedScalarField k E φ φa =
      fun q => φa q - Ren227.taylorVPart k c 0 q := by
    funext q
    rw [Ren227.taylorVPart_eq]
    rfl
  have hcoeff : ∀ n < k, 2 * Q (n+1) +
      ∑ l ∈ Finset.range (n+1), (n.choose l : ℝ) *
        (Q (n-l) * V (l+1) + P (n+1-l) * U l) = 0 := by
    intro n hn
    exact background_coefficient_equations ordConnected_Icc ordConnected_Icc hIn hKn
      hk hbgUnique hbgR hbgPhi hbgWave hrbg hn (p := (p.1,0)) ⟨hpR.1,h0⟩
  have hcompact : renormalizedForcing F D ra (Ren227.renormalizedScalarField k E φ φa) i p =
      -2 * (∑ j ∈ Finset.range (k-i), Q (i+1+j) * W j) -
      (∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
        (UA l * (∑ j ∈ Finset.range (k-(i-l+1)+1), P (i-l+1+j) * W j) +
          VA (l+1) * (∑ j ∈ Finset.range (k-(i-l)+1), Q (i-l+j) * W j))) := by
    rw [hrep, renormalized_residual_domain_taylor hk hab hT hrel haUnique haR haPhi haWave hra c hc hi hp,
      taylorVPart_shifted k _ hi p, show k-(i+1)+1 = k-i by omega]
    simp only [P,Q,UA,VA,W,c,mixedV,I,E,div_eq_mul_inv,mul_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [taylorVPart_shifted k c (show i-l+1 ≤ k by omega) p,
      taylorVPart_shifted k _ (show i-l ≤ k by omega) p]
    simp only [c,I,E,div_eq_mul_inv,mul_assoc]
  exact hcompact.trans (residual_sum_expansion hi P Q U V UA VA W hcoeff)

end CriticalCollapse.Cm232.ScalarOnly
