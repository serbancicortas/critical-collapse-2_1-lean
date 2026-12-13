module

public import CriticalCollapse.Proofs.P66ExtB.IngoingAssembly
public import CriticalCollapse.Proofs.P66ExtB.Corner
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.DoubleNull.Calculus

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-APP (P66-BOOTSTRAP §1.3-1.4; P66-CLOSE §6):
construct the actual compatible B/L data before the parametric exterior
existence application. Keep full STRIP2-G, B1/B3, TRANS and CORNER
premises. Derive every ingoing bound for the transport-determined jets,
all corner initializations, qualitative C3/C3/C4 edge data and both Ray
constraints. Uniform CH is fixed before the actual cone/epsilon fields.
This is the data-instance assembly; P52P/P52P-TOP remain separate. -/
theorem p66App_data_of_full_inputs {n : ℕ} (hn : 4 ≤ n)
    {q C CB CE CL κ κJ : ℝ} (hq : q = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (hC : 1 ≤ C) {a b lo W Λ : ℝ} (hab : a < b) (_hb : b < 0) (hlo : lo < 0) (_hW : 0 < W)
    {Ω r φ : ℝ × ℝ → ℝ}
    (dφ dω dr : ℝ → ℝ) (Jφ Jω Jr : ℕ → ℕ → ℝ → ℝ)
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
      1/4 ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ 3/4)
    (hP66Trans :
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
          CL*w*|b|^(((i : ℝ)+2)*(q+1)+1)))
    (hP66Corner :
      let D := Icc a b ×ˢ Icc lo 0
      (∀ j ≤ 3, ((partialV D)^[j] φ) (b,0) = iteratedDerivWithin j dφ (Icc 0 W) 0) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (b,0) =
        iteratedDerivWithin j dω (Icc 0 W) 0) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (b,0) = iteratedDerivWithin j dr (Icc 0 W) 0) ∧
      (∀ k ∈ Icc (2 : ℕ) 3, ∀ u ∈ Icc a b,
        (∀ j ≤ k, Jφ k j u = ((partialV D)^[j] φ) (u,0)) ∧
        (∀ j ≤ k, Jω k j u = ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
        (∀ j ≤ k+1, Jr k j u = ((partialV D)^[j] r) (u,0))) ∧
      (let ψ := exteriorPsi dφ (fun j => ((partialV D)^[j] φ) (b,0))
        ∀ w ∈ Icc 0 W,
          |ψ w| ≤ CL*w^3*|b|^(3*(q+1)) ∧
          |derivWithin ψ (Icc 0 W) w| ≤ CL*w^2*|b|^(3*(q+1)) ∧
          |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ CL*w*|b|^(3*(q+1)))) :
    let D := Icc a b ×ˢ Icc lo 0
    let CH := max (max C CB) 4
    1 ≤ CH ∧
    ContDiffOn ℝ 3 (fun u => φ (u,0)) (Icc a b) ∧
    ContDiffOn ℝ 3 (fun u => Real.log (Ω (u,0))) (Icc a b) ∧
    ContDiffOn ℝ 4 (fun u => r (u,0)) (Icc a b) ∧
    (ContDiffOn ℝ 3 dφ (Icc 0 W) ∧ ContDiffOn ℝ 3 dω (Icc 0 W) ∧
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
          CL*w*|b|^(((i : ℝ)+2)*(q+1)+1))) ∧
    (∀ k ∈ Icc (2 : ℕ) 3,
      (∀ j ≤ k, Jφ k j b = iteratedDerivWithin j dφ (Icc 0 W) 0) ∧
      (∀ j ≤ k, Jω k j b = iteratedDerivWithin j dω (Icc 0 W) 0) ∧
      (∀ j ≤ k+1, Jr k j b = iteratedDerivWithin j dr (Icc 0 W) 0)) ∧
    (∀ u ∈ Icc a b,
      HasDerivWithinAt (fun s => (Ω (s,0))⁻¹*partialU D r (s,0))
        (-(Ω (u,0))⁻¹*r (u,0)*(partialU D φ (u,0))^2) (Icc a b) u ∧
      |partialU D φ (u,0)| ≤ CH*|u|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |Jφ 2 j u| ≤ CH*|u|^((j : ℝ)*(q+1))) ∧
      CH⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ CH*|u| ∧
      CH⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ CH ∧
      CH⁻¹*|u|^(q+2) ≤ Jr 2 1 u ∧ Jr 2 1 u ≤ CH*|u|^(q+2) ∧
      (∀ i ∈ Icc (2 : ℕ) 3, |Jr 2 i u| ≤ CH*|u|^((i : ℝ)*(q+1)+1)) ∧
      CH⁻¹*|u|^q ≤ Ω (u,0) ∧ Ω (u,0) ≤ CH*|u|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |Jω 2 j u| ≤ CH*|u|^((j : ℝ)*(q+1)))) ∧
    (∀ k ∈ Icc (2 : ℕ) 3, ∀ u ∈ Icc a b,
      Jφ k 0 u = φ (u,0) ∧ Jω k 0 u = Real.log (Ω (u,0)) ∧ Jr k 0 u = r (u,0))
 := by
  dsimp only
  have hIng := p66App_ingoing_from_full_inputs hn hq hC hab _hb hlo hStrip2G hP66B
  refine ⟨hIng.1,hIng.2.1,hIng.2.2.1,hIng.2.2.2.1,hP66Trans,?_,?_,?_⟩
  · intro k hk
    have hCorner := hP66Corner.2.2.2.1 k hk b (right_mem_Icc.mpr hab.le)
    refine ⟨?_,?_,?_⟩
    · intro j hj
      exact (hCorner.1 j hj).trans (hP66Corner.1 j (hj.trans hk.2))
    · intro j hj
      exact (hCorner.2.1 j hj).trans (hP66Corner.2.1 j (hj.trans hk.2))
    · intro j hj
      have hk3 : k ≤ 3 := hk.2
      exact (hCorner.2.2 j hj).trans (hP66Corner.2.2.1 j (by omega))
  · intro u hu
    have hJ := hP66Corner.2.2.2.1 2 (by norm_num) u hu
    obtain ⟨hRay,hφ,hφj,hrl,hru,hrul,hruu,hrvl,hrvu,hrj,hΩl,hΩu,hωj⟩ := hIng.2.2.2.2 u hu
    refine ⟨hRay,hφ,?_,hrl,hru,hrul,hruu,?_,?_,?_,hΩl,hΩu,?_⟩
    · intro j hj
      rw [hJ.1 j hj.2]
      exact hφj j hj
    · simpa only [hJ.2.2 1 (by omega),Function.iterate_one] using hrvl
    · simpa only [hJ.2.2 1 (by omega),Function.iterate_one] using hrvu
    · intro i hi
      rw [hJ.2.2 i hi.2]
      exact hrj i hi
    · intro j hj
      rw [hJ.2.1 j hj.2]
      exact hωj j hj
  · intro k hk u hu
    have hJ := hP66Corner.2.2.2.1 k hk u hu
    simpa only [Function.iterate_zero,id_eq] using
      And.intro (hJ.1 0 (by omega)) (And.intro (hJ.2.1 0 (by omega)) (hJ.2.2 0 (by omega)))

end CriticalCollapse.P66ExtB
