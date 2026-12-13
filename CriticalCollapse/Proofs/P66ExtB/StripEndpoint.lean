module

public import CriticalCollapse.Proofs.P66ExtB.EndpointExponent
public import CriticalCollapse.Proofs.P66ExtB.Coordinates
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-APP (P66-BOOTSTRAP §4; STRIP2-CLOSE §4 G0-G4/REG):
all epsilon-uniform endpoint B2/B4/B5/B6/B7 rows, retaining the full
STRIP2-G conclusion as the named premise. Every displayed scalar,
radius and lapse row is retained, as are both lapse comparisons and
classical closed-strip regularity. Positive powers vanish at zero;
no uniform bound on the fixed-epsilon qualitative norm is used.
The constant C is fixed before the cone, cutoff, fields and epsilon. -/
theorem p66App_stripEndpointRows {n : ℕ} (hn : 4 ≤ n)
    {q C : ℝ} (hq : q = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (_hC : 1 ≤ C) {a b lo Λ : ℝ} (_hab : a < b) (_hb : b < 0) (hlo : lo < 0)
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
            w^((n : ℝ)-2-(n : ℝ)/(q+2))*U^(q+1))) :
    let D := Icc a b ×ˢ Icc lo 0
    ContDiffOn ℝ 3 (fun u => φ (u,0)) (Icc a b) ∧
    ContDiffOn ℝ 3 (fun u => Real.log (Ω (u,0))) (Icc a b) ∧
    ContDiffOn ℝ 4 (fun u => r (u,0)) (Icc a b) ∧
    ∀ u ∈ Icc a b,
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV D)^[j] φ) (u,0)| ≤ C*|u|^((j : ℝ)*(q+1))) ∧
      C⁻¹*|u|^(q+2) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ C*|u|^(q+2) ∧
      (∀ i ∈ Icc (2 : ℕ) 3,
        |((partialV D)^[i] r) (u,0)| ≤ C*|u|^((i : ℝ)*(q+1)+1)) ∧
      C⁻¹*|u|^q ≤ Ω (u,0) ∧ Ω (u,0) ≤ C*|u|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ C*|u|^((j : ℝ)*(q+1))) ∧
      |partialU D φ (u,0)| ≤ C*|u|^(-1 : ℝ) := by
  let D := Icc a b ×ˢ Icc lo (0 : ℝ)
  obtain ⟨hSol,hRows⟩ := hStrip2G
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hExp : 0 < (n : ℝ)-2-(n : ℝ)/(q+2) := by
    have ht := p66App_endpointExponent n hn
    rw [← hq] at ht
    linarith
  have hz (s : ℝ) (hs : 0 < s) : (0 : ℝ)^s = 0 := Real.zero_rpow hs.ne'
  have hpowers :
      (0 : ℝ)^(2*(n : ℝ)-1) = 0 ∧
      (0 : ℝ)^((n : ℝ)-1) = 0 ∧
      (0 : ℝ)^((n : ℝ)-2) = 0 ∧
      (0 : ℝ)^((n : ℝ)-3) = 0 ∧
      (0 : ℝ)^((n : ℝ)-1-(n : ℝ)/(q+2)) = 0 ∧
      (0 : ℝ)^((n : ℝ)-2-(n : ℝ)/(q+2)) = 0 ∧
      (0 : ℝ)^(2*(n : ℝ)-2) = 0 ∧
      (0 : ℝ)^(2*(n : ℝ)-3) = 0 :=
    ⟨hz _ (by linarith),hz _ (by linarith),hz _ (by linarith),hz _ (by linarith),
      hz _ (by linarith),hz _ hExp,hz _ (by linarith),hz _ (by linarith)⟩
  have hω := hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have edge {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f D) :
      ContDiffOn ℝ k (fun u => f (u,0)) (Icc a b) :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun u hu => ⟨hu,hlo.le,le_rfl⟩)
  refine ⟨edge hSol.2.2.2.2.1,edge hω,edge hSol.2.2.2.1,?_⟩
  intro u hu
  have h := hRows (u,0) ⟨hu,hlo.le,le_rfl⟩
  dsimp only at h
  simp only [abs_zero,hpowers.1,hpowers.2.1,hpowers.2.2.1,hpowers.2.2.2.1,
    hpowers.2.2.2.2.1,hpowers.2.2.2.2.2.1,hpowers.2.2.2.2.2.2.1,hpowers.2.2.2.2.2.2.2,
    zero_mul,mul_zero,add_zero] at h
  obtain ⟨hrl,hru,_,_,hΩl,hΩu,hφu,hφ1,hω1,hr2,hφ2,hω2,hr3,hφ3⟩ := h
  refine ⟨?_,hrl,hru,?_,hΩl,hΩu,?_,hφu⟩
  · intro j hj
    rcases hj with ⟨hj1,hj2⟩
    interval_cases j
    · simpa only [Function.iterate_one,Nat.cast_one,one_mul] using hφ1
    · simpa only [Nat.cast_ofNat,show (2 : ℝ)*(q+1) = 2*q+2 by ring] using hφ2
    · simpa only [Nat.cast_ofNat,show (3 : ℝ)*(q+1) = 3*q+3 by ring] using hφ3
  · intro i hi
    rcases hi with ⟨hi1,hi2⟩
    interval_cases i
    · simpa only [Nat.cast_ofNat,show (2 : ℝ)*(q+1)+1 = 2*q+3 by ring] using hr2
    · simpa only [Nat.cast_ofNat,show (3 : ℝ)*(q+1)+1 = 3*q+4 by ring] using hr3
  · intro j hj
    rcases hj with ⟨hj1,hj2⟩
    interval_cases j
    · simpa only [Function.iterate_one,Nat.cast_one,one_mul] using hω1
    · simpa only [Nat.cast_ofNat,show (2 : ℝ)*(q+1) = 2*q+2 by ring] using hω2

end CriticalCollapse.P66ExtB
