module

public import CriticalCollapse.Proofs.P66ExtB.ApplicationLanded
public import CriticalCollapse.Proofs.P66ExtB.IngoingAssembly

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set Geom LocRi191 C3xCont212

private theorem stripEndpointRows {n : ℕ} (hn : 4 ≤ n)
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
        |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ C*|u|^((j : ℝ)*(q+1))) := by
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
  obtain ⟨hrl,hru,_,_,hΩl,hΩu,hφ1,hω1,hr2,hφ2,hω2,hr3,hφ3⟩ := h
  refine ⟨?_,hrl,hru,?_,hΩl,hΩu,?_⟩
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

private theorem ingoingRows {n : ℕ} (hn : 4 ≤ n)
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
  have hEndpoint := stripEndpointRows hn hq hC hab _hb hlo hStrip2G
  have hFlux : ContDiffOn ℝ 1 (fun p => (Ω p)⁻¹*partialU D r p) D :=
    ((hSol.2.2.1.of_le (by norm_num)).inv
      (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')).mul
      (DoubleNull.contDiffOn_partialU (n := 1) (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1)
  refine ⟨by linarith,hEndpoint.1,hEndpoint.2.1,hEndpoint.2.2.1,?_⟩
  intro u hu
  have huD : (u,0) ∈ D := ⟨hu,hlo.le,le_rfl⟩
  obtain ⟨hφ,hRl,hRu,hr,hΩl,hΩu,hω⟩ := hEndpoint.2.2.2 u hu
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

/-- The full P52P and P52P-TOP application on the attained negative
strip data (P66-BOOTSTRAP §§1.3–1.4). Retain the size estimates and the
bootstrap half bounds, past continuation bounds, normalization
continuity, remainder bounds and attained data on the same solution. -/
theorem p66App_complete_from_strip_data {n : ℕ} (hn : 4 ≤ n)
    {q C CB CE CL κ κJ Λ δ₁ δ₂ : ℝ}
    (hq : q = (2*(n : ℝ)-1)/(2*(n : ℝ))) (hC : 1 ≤ C) (hCL : 1 ≤ CL)
    (hκ : 0 < κ) (hκJ : 0 < κJ) (hΛ : Λ < 0)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < q+1) :
    ∃ U₀ ∈ Ioc (0 : ℝ) 1, ∃ CP₀ > 0, ∃ CT₀ > 0, ∃ C₀ > 0,
    ∀ a b lo W : ℝ, a < b → b < 0 → |a| ≤ U₀ → lo < 0 → 0 < W → W ≤ 1 →
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (dφ dω dr : ℝ → ℝ),
    (∀ p ∈ Icc a b ×ˢ Icc lo 0, 0 < r p) →
    ∀ (_hStrip2G :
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
            w^((n : ℝ)-2-(n : ℝ)/(q+2))*U^(q+1))),
    ∀ (_hP66B : ∀ u ∈ Icc a b,
      let D := Icc a b ×ˢ Icc lo 0
      |partialU D φ (u,0)| ≤ CB*|u|^(-1 : ℝ) ∧
      |r (u,0)+u/2| ≤ CB*|u|^(q+2) ∧
      |partialU D r (u,0)+1/2| ≤ CB*|u|^(q+1) ∧
      |u|/4 ≤ r (u,0) ∧ r (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ 3/4),
    ∀ (_hP66Trans :
    ContDiffOn ℝ 3 dφ (Icc 0 W) ∧ ContDiffOn ℝ 3 dω (Icc 0 W) ∧
    ContDiffOn ℝ 4 dr (Icc 0 W) ∧
    ∀ w ∈ Icc 0 W,
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j dφ (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j dω (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j dr (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*(q+1)+1)) ∧
      (κ/4)/κJ*|b|^((q+1)+1) ≤ derivWithin dr (Icc 0 W) w ∧
      derivWithin dr (Icc 0 W) w ≤ κJ*CE*|b|^((q+1)+1) ∧
      iteratedDerivWithin 2 dr (Icc 0 W) w =
        derivWithin dω (Icc 0 W) w*derivWithin dr (Icc 0 W) w-
          dr w*(derivWithin dφ (Icc 0 W) w)^2 ∧
      (|(exteriorPsi dφ (fun j => iteratedDerivWithin j dφ (Icc 0 W) 0)) w| ≤ CL*w^3*|b|^(3*(q+1)) ∧
        |derivWithin (exteriorPsi dφ (fun j => iteratedDerivWithin j dφ (Icc 0 W) 0)) (Icc 0 W) w| ≤ CL*w^2*|b|^(3*(q+1)) ∧
        |iteratedDerivWithin 2 (exteriorPsi dφ (fun j => iteratedDerivWithin j dφ (Icc 0 W) 0)) (Icc 0 W) w| ≤ CL*w*|b|^(3*(q+1))) ∧
      (∀ j ≤ 1,
        |iteratedDerivWithin j dω (Icc 0 W) w-iteratedDerivWithin j dω (Icc 0 W) 0| ≤
          CL*w*|b|^(((j : ℝ)+1)*(q+1))) ∧
      (∀ i ≤ 1,
        |iteratedDerivWithin (i+1) dr (Icc 0 W) w-iteratedDerivWithin (i+1) dr (Icc 0 W) 0| ≤
          CL*w*|b|^(((i : ℝ)+2)*(q+1)+1))),
    ∀ (_hP66Corner :
      let N := Icc a b ×ˢ Icc lo 0
      (∀ j ≤ 3, ((partialV N)^[j] φ) (b,0) = iteratedDerivWithin j dφ (Icc 0 W) 0) ∧
      (∀ j ≤ 3, ((partialV N)^[j] (fun p => Real.log (Ω p))) (b,0) =
        iteratedDerivWithin j dω (Icc 0 W) 0) ∧
      (∀ j ≤ 4, ((partialV N)^[j] r) (b,0) = iteratedDerivWithin j dr (Icc 0 W) 0) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ 3 → ∀ Ωpos rpos φpos : ℝ × ℝ → ℝ,
        let P := Icc a b ×ˢ Icc 0 W
        IsDoubleNullSolution k Λ P Ωpos rpos φpos →
        (∀ p ∈ P, 0 < rpos p) →
        (∀ w ∈ Icc 0 W, φpos (b,w) = dφ w ∧ Real.log (Ωpos (b,w)) = dω w ∧ rpos (b,w) = dr w) →
        (∀ u ∈ Icc a b, Ωpos (u,0) = Ω (u,0) ∧ rpos (u,0) = r (u,0) ∧ φpos (u,0) = φ (u,0)) →
        ∀ u ∈ Icc a b,
          (∀ j ≤ k, ((partialV P)^[j] φpos) (u,0) = ((partialV N)^[j] φ) (u,0)) ∧
          (∀ j ≤ k, ((partialV P)^[j] (fun p => Real.log (Ωpos p))) (u,0) =
            ((partialV N)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
          (∀ j ≤ k+1, ((partialV P)^[j] rpos) (u,0) = ((partialV N)^[j] r) (u,0))) ∧
      (let ψ := exteriorPsi dφ (fun j => ((partialV N)^[j] φ) (b,0))
        ∀ w ∈ Icc 0 W,
          |ψ w| ≤ CL*w^3*|b|^(3*(q+1)) ∧
          |derivWithin ψ (Icc 0 W) w| ≤ CL*w^2*|b|^(3*(q+1)) ∧
          |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ CL*w*|b|^(3*(q+1)))),
    let XB := fun u => (r (u,0),Real.log (Ω (u,0)),φ (u,0))
    let XL := fun w => (dr w,dω w,dφ w)
    ∃ m : BackwardDevelopment 2 Λ (kR a b 0 W) (dataR a b 0 W) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2),
    IsMaximalBackwardDevelopment m ∧
    let Dmax := m.domain
    let Ωout := m.lapse
    let rout := m.radius
    let φout := m.scalar
    let K := Icc a b ×ˢ Icc 0 W
    Dmax = K ∧ IsDoubleNullSolution 3 Λ K Ωout rout φout ∧
    (∀ p ∈ K,
      (2*(max (max C CB) 4))⁻¹*|p.1|^(q+2) ≤ partialV K rout p ∧
      partialV K rout p ≤ 2*(max (max C CB) 4)*|p.1|^(q+2) ∧
      (2*(max (max C CB) 4))⁻¹*|p.1| ≤ rout p ∧ rout p ≤ 2*(max (max C CB) 4)*|p.1| ∧
      (2*(max (max C CB) 4))⁻¹ ≤ -partialU K rout p ∧ -partialU K rout p ≤ 2*(max (max C CB) 4) ∧
      (∀ m ∈ Icc (1 : ℕ) 3, |((partialV K)^[m] rout) p| ≤ CP₀*|p.1|^((m : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 1, |((partialV K)^[i] rout) p-((partialV K)^[i] rout) (p.1,0)| ≤
        CP₀*p.2*|p.1|^(((i : ℝ)+1)*(q+1)+1)) ∧
      (2*(max (max C CB) 4))⁻¹*|p.1|^q ≤ Ωout p ∧ Ωout p ≤ 2*(max (max C CB) 4)*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] (fun p => Real.log (Ωout p))) p| ≤
        CP₀*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] φout) p| ≤ CP₀*|p.1|^((j : ℝ)*(q+1))) ∧
      |partialU K φout p| ≤ CP₀*|p.1|^(-1 : ℝ) ∧
      (∀ i ≤ 1,
        |partialU K ((partialV K)^[i] φout) p-partialU K ((partialV K)^[i] φout) (p.1,0)| ≤
          CP₀*p.2*|p.1|^(((i : ℝ)+1)*(q+1)-1)) ∧
      (∀ i ≤ 1,
        |partialU K ((partialV K)^[i] rout) p-partialU K ((partialV K)^[i] rout) (p.1,0)| ≤
          CP₀*p.2*|p.1|^(((i : ℝ)+1)*(q+1)))) ∧
    (∀ p ∈ K,
      |((partialV K)^[3] φout) p| ≤ CT₀*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[3] (fun p => Real.log (Ωout p))) p| ≤ CT₀*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[4] rout) p| ≤ CT₀*|p.1|^(4*(q+1)+1) ∧
      |partialU K ((partialV K)^[2] φout) p| ≤ CT₀*|p.1|^(2*(q+1)-1)) ∧
    (∀ p ∈ K,
      |rout p+p.1/2| ≤ (CB+CP₀)*|p.1|^(q+2) ∧
      |partialU K rout p+1/2| ≤ (CB+CP₀)*|p.1|^(q+1)) ∧
    (∀ p ∈ K,
      |rout p+p.1/2| ≤ C₀*|p.1|^(q+2) ∧
      |partialU K rout p+1/2| ≤ C₀*|p.1|^(q+1) ∧
      C₀⁻¹*|p.1|^(q+2) ≤ partialV K rout p ∧ partialV K rout p ≤ C₀*|p.1|^(q+2) ∧
      (∀ i ≤ 4, |((partialV K)^[i] rout) p| ≤ C₀*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      C₀⁻¹*|p.1|^q ≤ Ωout p ∧ Ωout p ≤ C₀*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV K)^[j] (fun p => Real.log (Ωout p))) p| ≤ C₀*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV K)^[j] φout) p| ≤ C₀*|p.1|^((j : ℝ)*(q+1))) ∧
      |partialU K φout p| ≤ C₀*|p.1|^(-1 : ℝ)) ∧
    let c := fun j u => ((partialV Dmax)^[j] φout) (u,0)
    let ψ := fun p => φout p-Ren227.taylorVPart 2 c 0 p
    IsDoubleNullSolution 2 Λ K Ωout rout φout ∧
    (∀ p ∈ K, 0 < Ωout p ∧ 0 < rout p) ∧
    (∀ p ∈ Dmax, ∀ i ≤ 2-1,
      |((partialV Dmax)^[i+1] rout) p-((partialV Dmax)^[i+1] rout) (p.1,0)| ≤
        (1/2)*p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1+δ₁) ∧
      |((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) p-
        ((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) (p.1,0)| ≤
        (1/2)*p.2*|p.1|^((i:ℝ)*(q+1)+δ₂) ∧
      P5a288.exteriorFluxU Dmax ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1)) ∧
      P5a288.exteriorEnergyV Dmax ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1))) ∧
    (∀ G : Set (ℝ × ℝ), IsBPast K G → G ⊆ Dmax →
      (∀ p ∈ G, ∀ i ≤ 2-1,
        |((partialV Dmax)^[i+1] rout) p-((partialV Dmax)^[i+1] rout) (p.1,0)| ≤
          p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1+δ₁) ∧
        |((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) p-
          ((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) (p.1,0)| ≤
          p.2*|p.1|^((i:ℝ)*(q+1)+δ₂) ∧
        P5a288.exteriorFluxU Dmax ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1)) ∧
        P5a288.exteriorEnergyV Dmax ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1))) →
      ∀ p ∈ G, (2*(max (max C CB) 4))⁻¹*|b| ≤ rout p ∧
        (2*(max (max C CB) 4))⁻¹*|b|^((q+1)+1) ≤ partialV Dmax rout p ∧ Ωout p ≤ 2*(max (max C CB) 4)) ∧
    (∀ i ≤ 2-1,
      ContinuousOn (P5a288.exteriorQ1 Dmax Dmax rout rout (q+1) δ₁ i) Dmax ∧
      ContinuousOn (P5a288.exteriorQ2 Dmax Dmax Ωout Ωout (q+1) δ₂ i) Dmax ∧
      ContinuousOn (P5a288.exteriorQ3 Dmax ψ b (q+1) i) Dmax ∧
      ContinuousOn (P5a288.exteriorQ4 Dmax ψ b (q+1) i) Dmax) ∧
    (∀ p ∈ Dmax, ∃ M : ℝ, 0 < M ∧
      ∀ z ∈ Icc p.1 b ×ˢ Icc 0 p.2, |((partialV Dmax)^[2] ψ) z| ≤ M*z.2) ∧
    EqOn Ωout (fun p => Real.exp (rectangleDatum b XB XL p).2.1) (dataR a b 0 W) ∧
    EqOn rout (fun p => (rectangleDatum b XB XL p).1) (dataR a b 0 W) ∧
    EqOn φout (fun p => (rectangleDatum b XB XL p).2.2) (dataR a b 0 W) := by
  dsimp only
  let CH := max (max C CB) 4
  have hCH : 1 ≤ CH := le_trans (by norm_num) (le_max_right _ _)
  have hCHpos : 0 < CH := by linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by rw [hq]; apply div_nonneg <;> linarith
  have hβ : 1 ≤ q+1 := by linarith
  obtain ⟨CP,UP,hCP,hUP,hUP1,hP⟩ := ExtOwnerD.p52p 2 Λ (q+1) δ₁ δ₂ CH CL
    (by norm_num) hΛ hβ hδ₁ hδ₁₂ hδ₂ hCH hCL
  obtain ⟨CT,UT,hCT,hUT,hUT1,hT⟩ := ExtOwnerD.p52pTop Λ (q+1) δ₁ δ₂ CH CL
    hΛ hβ hδ₁ hδ₁₂ hδ₂ hCH hCL
  let CS := max (max (max (2*CH) CP) CT) (CB+CP)
  have h2CH : 0 < 2*CH := by positivity
  have hCPCS : CP ≤ CS := (le_max_right (2*CH) CP).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hCTCS : CT ≤ CS := (le_max_right _ _).trans (le_max_left _ _)
  have h2CHCS : 2*CH ≤ CS := (le_max_left (2*CH) CP).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hBCS : CB+CP ≤ CS := le_max_right _ _
  have hCS : 0 < CS := hCP.trans_le hCPCS
  have hInv : CS⁻¹ ≤ (2*CH)⁻¹ := (inv_le_inv₀ hCS h2CH).mpr h2CHCS
  refine ⟨min UP UT,⟨lt_min hUP hUT,(min_le_left _ _).trans hUP1⟩,
    CP,hCP,CT,hCT,CS,hCS,?_⟩
  intro a b lo W hab hb haU hlo hW hW1 Ω r φ dφ dω dr hRadius hStrip hB hTrans hCorner
  let N := Icc a b ×ˢ Icc lo (0 : ℝ)
  let K := Icc a b ×ˢ Icc (0 : ℝ) W
  let XB := fun u => (r (u,0),Real.log (Ω (u,0)),φ (u,0))
  let XL := fun w => (dr w,dω w,dφ w)
  have hCorner0 : φ (b,0) = dφ 0 ∧ Real.log (Ω (b,0)) = dω 0 ∧ r (b,0) = dr 0 := by
    simpa only [Function.iterate_zero,iteratedDerivWithin_zero,id_eq] using
      And.intro (hCorner.1 0 (by omega))
        (And.intro (hCorner.2.1 0 (by omega)) (hCorner.2.2.1 0 (by omega)))
  have hr0 : 0 < dr 0 := hCorner0.2.2 ▸ hRadius (b,0) ⟨right_mem_Icc.mpr hab.le,hlo.le,le_rfl⟩
  have hRpos : ∀ w ∈ Icc 0 W, 0 < dr w := by
    apply outgoingRadius_pos hW (hTrans.2.2.1.of_le (by norm_num)) hr0
    intro w hw
    exact (mul_nonneg (div_nonneg (by positivity) hκJ.le) (by positivity)).trans
      (hTrans.2.2.2 w hw).2.2.2.1
  have hDR3 : RectangleData 3 a b 0 W XB XL := rectangleData_of_source hab hlo hW hStrip.1
    (fun u hu => hRadius (u,0) ⟨hu,hlo.le,le_rfl⟩) hTrans.1 hTrans.2.1 hTrans.2.2.1
    (fun w hw => (hTrans.2.2.2 w hw).2.2.2.2.2.1) hRpos hCorner0
  have hDR2 : RectangleData 2 a b 0 W XB XL := {
    u_lt := hab, xi_lt := hW, order := by norm_num,
    bottom := hDR3.bottom.of_le (by norm_num), left := hDR3.left.of_le (by norm_num),
    radius_bottom := hDR3.radius_bottom.of_le (by norm_num),
    radius_left := hDR3.radius_left.of_le (by norm_num),
    ray_bottom := hDR3.ray_bottom, ray_left := hDR3.ray_left,
    corner := hDR3.corner, positive_bottom := hDR3.positive_bottom, positive_left := hDR3.positive_left }
  obtain ⟨_,_,_,_,d,_,⟨m,hmax,_,_⟩,_⟩ := gtContR0 (Λ := Λ) hDR2
  refine ⟨m,hmax,?_⟩
  let D := m.domain
  let Ωout := m.lapse
  let rout := m.radius
  let φout := m.scalar
  have hbottom : ∀ u ∈ Icc a b, (u,0) ∈ D := fun u hu => m.contains (Or.inr ⟨hu,rfl⟩)
  have hout : ∀ w ∈ Icc 0 W, (b,w) ∈ D := fun w hw => m.contains (Or.inl ⟨rfl,hw⟩)
  have hDatumB (u : ℝ) (hu : u ∈ Icc a b) : rectangleDatum b XB XL (u,0) = XB u := by
    dsimp [rectangleDatum]
    split_ifs with h
    · subst u
      exact hDR3.corner.symm
    · rfl
  have hBValues : ∀ u ∈ Icc a b,
      Ωout (u,0) = Ω (u,0) ∧ rout (u,0) = r (u,0) ∧ φout (u,0) = φ (u,0) := by
    intro u hu
    have hp : (u,0) ∈ dataR a b 0 W := Or.inr ⟨hu,rfl⟩
    refine ⟨?_,?_,?_⟩
    · change m.lapse (u,0) = Ω (u,0)
      rw [m.data.1 hp]
      dsimp only
      rw [hDatumB u hu]
      exact Real.exp_log (hStrip.1.2.2.2.2.2.1 (u,0) ⟨hu,hlo.le,le_rfl⟩)
    · change m.radius (u,0) = r (u,0)
      rw [m.data.2.1 hp]
      dsimp only
      rw [hDatumB u hu]
    · change m.scalar (u,0) = φ (u,0)
      rw [m.data.2.2 hp]
      dsimp only
      rw [hDatumB u hu]
  have hLValues : ∀ w ∈ Icc 0 W,
      φout (b,w) = dφ w ∧ Real.log (Ωout (b,w)) = dω w ∧ rout (b,w) = dr w := by
    intro w hw
    have hp : (b,w) ∈ dataR a b 0 W := Or.inl ⟨rfl,hw⟩
    refine ⟨?_,?_,?_⟩
    · simpa [rectangleDatum,XL] using m.data.2.2 hp
    · have hh := m.data.1 hp
      simp only [rectangleDatum,ite_true,XL] at hh
      change Real.log (m.lapse (b,w)) = dω w
      rw [hh,Real.log_exp]
    · simpa [rectangleDatum,XL] using m.data.2.1 hp
  have hBelow2 : IsDoubleNullSolution 2 Λ N Ω r φ := by
    exact ⟨by norm_num,hStrip.1.2.1,hStrip.1.2.2.1.of_le (by norm_num),
      hStrip.1.2.2.2.1.of_le (by norm_num),hStrip.1.2.2.2.2.1.of_le (by norm_num),hStrip.1.2.2.2.2.2⟩
  have hDpos : ∀ p ∈ D, 0 < rout p := fun p hp => m.positive p hp (by simp)
  have hJets := developmentCornerJets hab hlo hW m.relativeOpen hbottom hout m.solution hDpos
    hBelow2 hRadius
    ⟨fun j hj => hCorner.1 j (by omega),fun j hj => hCorner.2.1 j (by omega),
      fun j hj => hCorner.2.2.1 j (by omega)⟩ hLValues hBValues
  have hTangentialD {F G : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F D)
      (hG : ContDiffOn ℝ 1 G N)
      (he : ∀ u ∈ Icc a b, F (u,0) = G (u,0)) :
      ∀ u ∈ Icc a b, partialU D F (u,0) = partialU N G (u,0) := by
    intro u hu
    have ht : HasDerivWithinAt (fun t : ℝ => (t,(0 : ℝ))) (1,0) (Icc a b) u :=
      (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)
    have hFD := (hF.differentiableOn one_ne_zero _ (hbottom u hu)).hasFDerivWithinAt.comp_hasDerivWithinAt
      u ht hbottom
    have hGN := Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0 : ℝ) ∈ Icc lo 0 from ⟨hlo.le,le_rfl⟩)
      (hG.differentiableOn one_ne_zero _ ⟨hu,hlo.le,le_rfl⟩)
    have hFD' := hFD.congr_of_mem (fun t ht => (he t ht).symm) hu
    exact (hFD'.derivWithin (uniqueDiffOn_Icc hab u hu)).symm.trans
      (hGN.derivWithin (uniqueDiffOn_Icc hab u hu))
  have hφU := hTangentialD (m.solution.2.2.2.2.1.of_le (by norm_num))
    (hStrip.1.2.2.2.2.1.of_le (by norm_num)) (fun u hu => (hBValues u hu).2.2)
  have hrU := hTangentialD (m.solution.2.2.2.1.of_le (by norm_num))
    (hStrip.1.2.2.2.1.of_le (by norm_num)) (fun u hu => (hBValues u hu).2.1)
  change ∀ u ∈ Icc a b, partialU D φout (u,0) = partialU N φ (u,0) at hφU
  change ∀ u ∈ Icc a b, partialU D rout (u,0) = partialU N r (u,0) at hrU
  have hIn := ingoingRows hn hq hC hab hb hlo hStrip hB
  have hBRows : ∀ u ∈ Icc a b,
      |partialU D φout (u,0)| ≤ CH*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] φout) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1))) ∧
      (CH⁻¹*|u| ≤ rout (u,0) ∧ rout (u,0) ≤ CH*|u|) ∧
      (CH⁻¹ ≤ -partialU D rout (u,0) ∧ -partialU D rout (u,0) ≤ CH) ∧
      (CH⁻¹*|u|^((q+1)+1) ≤ partialV D rout (u,0) ∧ partialV D rout (u,0) ≤ CH*|u|^((q+1)+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ 3 → |((partialV D)^[i] rout) (u,0)| ≤ CH*|u|^((i:ℝ)*(q+1)+1)) ∧
      (CH⁻¹*|u|^((q+1)-1) ≤ Ωout (u,0) ∧ Ωout (u,0) ≤ CH*|u|^((q+1)-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] (fun p => Real.log (Ωout p))) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1))) := by
    intro u hu
    obtain ⟨_,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hIn.2.2.2.2 u hu
    have hJ := hJets u hu
    simp only [hφU u hu,hrU u hu,(hBValues u hu).1,(hBValues u hu).2.1]
    refine ⟨by simpa only [Real.rpow_neg_one] using h1,?_,⟨h3,h4⟩,⟨h5,h6⟩,?_,?_,?_,?_⟩
    · intro j hj hj2
      rw [hJ.1 j hj2]
      exact h2 j ⟨hj,hj2⟩
    · have hjr : partialV D rout (u,0) = partialV N r (u,0) := by
        simpa only [Function.iterate_one] using hJ.2.2 1 (by omega)
      rw [hjr]
      simpa only [show (q+1)+1=q+2 by ring] using And.intro h7 h8
    · intro i hi hi3
      rw [hJ.2.2 i hi3]
      exact h9 i ⟨hi,hi3⟩
    · simpa only [show (q+1)-1=q by ring] using And.intro h10 h11
    · intro j hj hj2
      rw [hJ.2.1 j hj2]
      exact h12 j ⟨hj,hj2⟩
  let c := fun j u => ((partialV D)^[j] φout) (u,0)
  let ψ := fun p => φout p-Ren227.taylorVPart 2 c 0 p
  have hRem := outgoingRemainderJets hab hW m.relativeOpen m.sub hbottom hout m.solution hDpos
    (hTrans.1.of_le (by norm_num)) (fun w hw => (hLValues w hw).1)
  have edgeJets {j m₀ : ℕ} {F : ℝ × ℝ → ℝ} {d₀ : ℝ → ℝ}
      (hF : ContDiffOn ℝ m₀ F D) (hj : j ≤ m₀)
      (he : ∀ w ∈ Icc 0 W, F (b,w) = d₀ w) (w : ℝ) (hw : w ∈ Icc 0 W) :
      ((partialV D)^[j] F) (b,w) = iteratedDerivWithin j d₀ (Icc 0 W) w := by
    rw [Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hW) m.solution.2.1 hout j
      (hF.of_le (by exact_mod_cast hj)) w hw,iteratedDerivWithin_congr he hw]
  have hωD := m.solution.2.2.1.log (fun p hp => (m.solution.2.2.2.2.2.1 p hp).ne')
  have hL1 : ∀ w ∈ Icc 0 W, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |((partialV D)^[j] ψ) (b,w)| ≤ CL*w^(2+1-j)*|b|^(((2:ℝ)+1)*(q+1)) := by
    intro w hw j hj hj2
    rw [hRem j hj2 w hw]
    obtain ⟨_,_,_,_,_,_,hψ,_,_⟩ := hTrans.2.2.2 w hw
    have hjcases : j=1 ∨ j=2 := by omega
    rcases hjcases with rfl | rfl
    · convert hψ.2.1 using 1 <;> norm_num [iteratedDerivWithin_one]
    · convert hψ.2.2 using 1
      norm_num
  have hL2 : ∀ w ∈ Icc 0 W, ∀ i ≤ 2-1,
      |((partialV D)^[i] (fun p => Real.log (Ωout p))) (b,w)-
        ((partialV D)^[i] (fun p => Real.log (Ωout p))) (b,0)| ≤ CL*w*|b|^(((i:ℝ)+1)*(q+1)) := by
    intro w hw i hi
    rw [edgeJets hωD (by omega) (fun w hw => (hLValues w hw).2.1) w hw,
      edgeJets hωD (by omega) (fun w hw => (hLValues w hw).2.1) 0 ⟨le_rfl,hW.le⟩]
    exact (hTrans.2.2.2 w hw).2.2.2.2.2.2.2.1 i hi
  have hL3 : ∀ w ∈ Icc 0 W, ∀ i ≤ 2-1,
      |((partialV D)^[i+1] rout) (b,w)-((partialV D)^[i+1] rout) (b,0)| ≤
        CL*w*|b|^(((i:ℝ)+2)*(q+1)+1) := by
    intro w hw i hi
    rw [edgeJets m.solution.2.2.2.1 (by omega) (fun w hw => (hLValues w hw).2.2) w hw,
      edgeJets m.solution.2.2.2.1 (by omega) (fun w hw => (hLValues w hw).2.2) 0 ⟨le_rfl,hW.le⟩]
    exact (hTrans.2.2.2 w hw).2.2.2.2.2.2.2.2 i hi
  have hL5 : ∀ w ∈ Icc 0 W,
      |((partialV D)^[2] (fun p => Real.log (Ωout p))) (b,w)| ≤ CL*|b|^((2:ℝ)*(q+1)) := by
    intro w hw
    rw [edgeJets hωD (by omega) (fun w hw => (hLValues w hw).2.1) w hw]
    exact (hTrans.2.2.2 w hw).2.1 2 (by norm_num)
  have hPactual := hP a b W _ _ _ hab hb (haU.trans (min_le_left _ _)) hW hW1 m hmax
    hBRows hL1 hL2 hL3 hL5
  have hTopActual := hT a b W XB XL hb hDR3 m hmax (haU.trans (min_le_right _ _)) hW1
    hBRows hL1 hL2 hL3 hL5 (fun w hw =>
      ⟨(hTrans.2.2.2 w hw).1 3 (by norm_num),(hTrans.2.2.2 w hw).2.1 3 (by norm_num)⟩)
  have hDomain : m.domain = K := hPactual.1.2.1
  have hTop : IsDoubleNullSolution 3 Λ K Ωout rout φout ∧ ∀ p ∈ K,
      |((partialV K)^[3] φout) p| ≤ CT*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[3] (fun p => Real.log (Ωout p))) p| ≤ CT*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[4] rout) p| ≤ CT*|p.1|^(4*(q+1)+1) ∧
      |partialU K ((partialV K)^[2] φout) p| ≤ CT*|p.1|^(2*(q+1)-1) := by
    refine ⟨hTopActual.1,?_⟩
    intro p hp
    have ht := hTopActual.2 p hp
    exact ⟨ht.1,ht.2.1,ht.2.2.1,partialU_bound_of_slice (uniqueDiffOn_Icc hab) hp ht.2.2.2⟩
  have hPoint := fun p hp => hPactual.2.2.1 p (hDomain.symm ▸ hp)
  simp only [hDomain] at hPoint
  have hPointFlat : ∀ p ∈ K,
      (2*CH)⁻¹*|p.1|^(q+2) ≤ partialV K rout p ∧
      partialV K rout p ≤ 2*CH*|p.1|^(q+2) ∧
      (2*CH)⁻¹*|p.1| ≤ rout p ∧ rout p ≤ 2*CH*|p.1| ∧
      (2*CH)⁻¹ ≤ -partialU K rout p ∧ -partialU K rout p ≤ 2*CH ∧
      (∀ m ∈ Icc (1 : ℕ) 3, |((partialV K)^[m] rout) p| ≤ CP*|p.1|^((m:ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 1, |((partialV K)^[i] rout) p-((partialV K)^[i] rout) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1)) ∧
      (2*CH)⁻¹*|p.1|^q ≤ Ωout p ∧ Ωout p ≤ 2*CH*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] (fun p => Real.log (Ωout p))) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] φout) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
      |partialU K φout p| ≤ CP*|p.1|^(-1 : ℝ) ∧
      (∀ i ≤ 1, |partialU K ((partialV K)^[i] φout) p-partialU K ((partialV K)^[i] φout) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)-1)) ∧
      (∀ i ≤ 1, |partialU K ((partialV K)^[i] rout) p-partialU K ((partialV K)^[i] rout) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1))) := by
    intro p hp
    obtain ⟨hV,hR,hU,hRj,hRi,hO,hOj,hFj,hFU,hMi,hMr⟩ := hPoint p hp
    refine ⟨?_,?_,hR.1,hR.2,hU.1,hU.2,?_,hRi,?_,?_,?_,?_,by simpa only [Real.rpow_neg_one] using hFU,hMi,hMr⟩
    · simpa only [show (q+1)+1=q+2 by ring] using hV.1
    · simpa only [show (q+1)+1=q+2 by ring] using hV.2
    · intro j hj; exact hRj j hj.1 hj.2
    · simpa only [show (q+1)-1=q by ring] using hO.1
    · simpa only [show (q+1)-1=q by ring] using hO.2
    · intro j hj; exact hOj j hj.1 hj.2
    · intro j hj; exact hFj j hj.1 hj.2
  obtain ⟨hSol,hSize,hThird,hSeam,hSizeUniform⟩ :=
    applicationSize_from_rows hab hlo hW hW1 hCP
      hStrip.1 hB hBValues hPointFlat hTop
  refine ⟨hDomain,hSol,hSize,hThird,hSeam,hSizeUniform,hPactual.1.2.2.1,?_,
    hPactual.2.1,hPactual.2.2.2.1,hPactual.2.2.2.2.1,hPactual.2.2.2.2.2,
    m.data.1,m.data.2.1,m.data.2.2⟩
  intro p hp
  exact ⟨hPactual.1.2.2.2 p hp,hDpos p (by simpa only [D,hDomain] using hp)⟩

end CriticalCollapse.P66ExtB
