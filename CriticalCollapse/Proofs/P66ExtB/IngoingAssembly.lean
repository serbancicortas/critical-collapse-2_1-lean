module

public import CriticalCollapse.Proofs.P66ExtB.StripEndpoint
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.DoubleNull.Calculus

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-APP (P66-BOOTSTRAP §1.3-1.4; P66-CLOSE §6.1):
assemble every ingoing row B1-B7 with one uniform CH=max(C_G,C_B,4),
retaining the full STRIP2-G and full B1/B3 conclusions. Derive qualitative
C3 scalar/log-lapse and C4 radius on the edge, and its constrained Ray-u
identity directly from the frozen solution. The corner theorem identifies
these from-below jets with those required by the exterior problem.
The parametric P52P/P52P-TOP existence application remains separate. -/
theorem p66App_ingoing_from_full_inputs {n : ℕ} (hn : 4 ≤ n)
    {q C CB : ℝ} (hq : q = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (hC : 1 ≤ C) {a b lo Λ : ℝ} (hab : a < b) (_hb : b < 0) (hlo : lo < 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hStrip2G :
      let D := Icc a b ×ˢ Icc lo 0
      IsDoubleNullSolution 3 Λ D Ω r φ ∧
      ∀ p ∈ D,
        let U := |p.1|
        let w := |p.2|
        let H := U^(q+2)+w^(2*(n : ℝ)-1)
        C⁻¹*H ≤ partialV D r p ∧ partialV D r p ≤ C*H ∧
        C⁻¹*(U^q/H) ≤ Gt36.bondiGamma D Ω r p ∧
        Gt36.bondiGamma D Ω r p ≤ C*(U^q/H) ∧
        C⁻¹*U^q ≤ Ω p ∧ Ω p ≤ C*U^q ∧
        |partialU D φ p| ≤ C*U^(-1 : ℝ) ∧
        |partialV D φ p| ≤ C*(U^(q+1)+w^((n : ℝ)-1)*U^(-1/2 : ℝ)) ∧
        |partialV D (fun p => Real.log (Ω p)) p| ≤
          C*(U^(q+1)+w^((n : ℝ)-1-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[2] r) p| ≤
          C*(U^(2*q+3)+U^(q+2)*w^((n : ℝ)-1-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-2)) ∧
        |((partialV D)^[2] φ) p| ≤ C*(U^(2*q+2)+w^((n : ℝ)-2)*U^(-1/2 : ℝ)) ∧
        |((partialV D)^[2] (fun p => Real.log (Ω p))) p| ≤
          C*(U^(2*q+2)+w^((n : ℝ)-2-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[3] r) p| ≤
          C*(U^(3*q+4)+U^(q+2)*w^((n : ℝ)-2-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-3)) ∧
        |((partialV D)^[3] φ) p| ≤
          C*(U^(3*q+3)+w^((n : ℝ)-3)*U^(-1/2 : ℝ)+
            w^((n : ℝ)-2-(n : ℝ)/(q+2))*U^(q+1)))
    (hP66B : ∀ u ∈ Icc a b,
      let D := Icc a b ×ˢ Icc lo 0
      |partialU D φ (u,0)| ≤ CB*|u|^(-1 : ℝ) ∧
      |r (u,0)+u/2| ≤ CB*|u|^(q+2) ∧
      |partialU D r (u,0)+1/2| ≤ CB*|u|^(q+1) ∧
      |u|/4 ≤ r (u,0) ∧ r (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ 3/4) :
    let D := Icc a b ×ˢ Icc lo 0
    let CH := max (max C CB) 4
    1 ≤ CH ∧
    ContDiffOn ℝ 3 (fun u => φ (u,0)) (Icc a b) ∧
    ContDiffOn ℝ 3 (fun u => Real.log (Ω (u,0))) (Icc a b) ∧
    ContDiffOn ℝ 4 (fun u => r (u,0)) (Icc a b) ∧
    ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun s => (Ω (s,0))⁻¹*partialU D r (s,0))
        (-(Ω (u,0))⁻¹*r (u,0)*(partialU D φ (u,0))^2) (Icc a b) u ∧
      |partialU D φ (u,0)| ≤ CH*|u|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |((partialV D)^[j] φ) (u,0)| ≤ CH*|u|^((j : ℝ)*(q+1))) ∧
      CH⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ CH*|u| ∧
      CH⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ CH ∧
      CH⁻¹*|u|^(q+2) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ CH*|u|^(q+2) ∧
      (∀ i ∈ Icc (2 : ℕ) 3,
        |((partialV D)^[i] r) (u,0)| ≤ CH*|u|^((i : ℝ)*(q+1)+1)) ∧
      CH⁻¹*|u|^q ≤ Ω (u,0) ∧ Ω (u,0) ≤ CH*|u|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ CH*|u|^((j : ℝ)*(q+1))) := by
  let D := Icc a b ×ˢ Icc lo (0 : ℝ)
  let CH := max (max C CB) 4
  have hCCH : C ≤ CH := (le_max_left _ _).trans (le_max_left _ _)
  have hBCH : CB ≤ CH := (le_max_right _ _).trans (le_max_left _ _)
  have h4CH : 4 ≤ CH := le_max_right _ _
  have hCHpos : 0 < CH := by linarith
  have hCpos : 0 < C := by linarith
  have hinvC : CH⁻¹ ≤ C⁻¹ := (inv_le_inv₀ hCHpos hCpos).mpr hCCH
  have hinv4 : CH⁻¹ ≤ (1/4 : ℝ) := by
    have ht := (inv_le_inv₀ hCHpos (show (0 : ℝ) < 4 by norm_num)).mpr h4CH
    norm_num at ht ⊢
    exact ht
  have hSol := hStrip2G.1
  have hEndpoint := p66App_stripEndpointRows hn hq hC hab _hb hlo hStrip2G
  have hFlux : ContDiffOn ℝ 1 (fun p => (Ω p)⁻¹*partialU D r p) D :=
    ((hSol.2.2.1.of_le (by norm_num)).inv
      (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')).mul
      (DoubleNull.contDiffOn_partialU (n := 1) (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1)
  refine ⟨by linarith,hEndpoint.1,hEndpoint.2.1,hEndpoint.2.2.1,?_⟩
  intro u hu
  have huD : (u,0) ∈ D := ⟨hu,hlo.le,le_rfl⟩
  obtain ⟨hφ,hRl,hRu,hr,hΩl,hΩu,hω,_⟩ := hEndpoint.2.2.2 u hu
  obtain ⟨hBφ,_,_,hBrL,hBrU,hBruL,hBruU⟩ := hP66B u hu
  have hRay := Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
    (show (0 : ℝ) ∈ Icc lo 0 from ⟨hlo.le,le_rfl⟩)
    (hFlux.differentiableOn (by norm_num) (u,0) huD)
  rw [(hSol.2.2.2.2.2.2 (u,0) huD).2.2.2.1] at hRay
  have hRay' : HasDerivWithinAt (fun s => (Ω (s,0))⁻¹*partialU D r (s,0))
      (-(Ω (u,0))⁻¹*r (u,0)*(partialU D φ (u,0))^2) (Icc a b) u := by
    convert hRay using 1
    ring
  refine ⟨hRay',hBφ.trans ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right hBCH (by positivity)
  · intro j hj
    exact (hφ j ⟨hj.1,hj.2.trans (by norm_num)⟩).trans (mul_le_mul_of_nonneg_right hCCH (by positivity))
  · exact (mul_le_mul_of_nonneg_right hinv4 (abs_nonneg u)).trans (by
      simpa only [div_eq_mul_inv,mul_comm,one_mul] using hBrL)
  · calc
      r (u,0) ≤ 3*|u|/4 := hBrU
      _ = (3/4 : ℝ)*|u| := by ring
      _ ≤ CH*|u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg u)
  · exact hinv4.trans hBruL
  · exact hBruU.trans (by linarith)
  · exact (mul_le_mul_of_nonneg_right hinvC (by positivity)).trans hRl
  · exact hRu.trans (mul_le_mul_of_nonneg_right hCCH (by positivity))
  · intro i hi
    exact (hr i hi).trans (mul_le_mul_of_nonneg_right hCCH (by positivity))
  · exact (mul_le_mul_of_nonneg_right hinvC (by positivity)).trans hΩl
  · exact hΩu.trans (mul_le_mul_of_nonneg_right hCCH (by positivity))
  · intro j hj
    exact (hω j hj).trans (mul_le_mul_of_nonneg_right hCCH (by positivity))

end CriticalCollapse.P66ExtB
