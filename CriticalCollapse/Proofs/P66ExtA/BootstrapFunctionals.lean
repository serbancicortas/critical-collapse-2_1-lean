module

public import CriticalCollapse.Proofs.P66ExtA.Size
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Source TeX L.2796, P66-BOOTSTRAP §1.3: the renormalized scalar
on the full development, using its ingoing within-domain V-jets. -/
noncomputable def exteriorRenormalized (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  φ p - ∑ j ∈ Finset.range 3, p.2^j/(j.factorial : ℝ)*((partialV D)^[j] φ) (p.1,0)

/-- Source GT-CONT §2.10 Q1 and P66-BOOTSTRAP §2.10: the normalized
radius increment, with its continuous endpoint value at V=0. -/
noncomputable def exteriorQ1 (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ)
    (β δ₁ : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then |((partialV D)^[i+2] r) p|/|p.1|^(((i : ℝ)+1)*β+1+δ₁)
  else |((partialV D)^[i+1] r) p-((partialV D)^[i+1] r) (p.1,0)|/
    (p.2*|p.1|^(((i : ℝ)+1)*β+1+δ₁))

/-- Source GT-CONT §2.10 Q2 and P66-BOOTSTRAP §2.10: the normalized
log-lapse increment, with its continuous endpoint value at V=0. -/
noncomputable def exteriorQ2 (D : Set (ℝ × ℝ)) (Ω : ℝ × ℝ → ℝ)
    (β δ₂ : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then |((partialV D)^[i+1] (fun p => Real.log (Ω p))) p|/
    |p.1|^((i : ℝ)*β+δ₂)
  else |((partialV D)^[i] (fun p => Real.log (Ω p))) p-
    ((partialV D)^[i] (fun p => Real.log (Ω p))) (p.1,0)|/
      (p.2*|p.1|^((i : ℝ)*β+δ₂))

/-- Source GT-CONT §2.10 Q3 and P66-BOOTSTRAP A3: the normalized
incoming energy of the renormalized scalar, with value zero at V=0. -/
noncomputable def exteriorQ3 (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (β b : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then 0 else
    (∫ u in p.1..b, |u| *(partialU D ((partialV D)^[i] (exteriorRenormalized D φ)) (u,p.2))^2)/
      (p.2^2*|p.1|^(2*((i : ℝ)+1)*β))

/-- Source GT-CONT §2.10 Q4 and P66-BOOTSTRAP A4: the normalized
outgoing plus bulk energy, with value zero at V=0. -/
noncomputable def exteriorQ4 (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (β b : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then 0 else
    ((∫ v in (0 : ℝ)..p.2, (((partialV D)^[i+1] (exteriorRenormalized D φ)) (p.1,v))^2)+
      ∫ u in p.1..b, ∫ v in (0 : ℝ)..p.2,
        |u|⁻¹*((partialV D)^[i+1] (exteriorRenormalized D φ) (u,v))^2)/
      (p.2^2*|p.1|^(2*((i : ℝ)+1)*β))

/-- Source P66-BOOTSTRAP §2.10: the eight k=2 normalized bootstrap
functionals, ordered Q1_0,Q1_1,Q2_0,Q2_1,Q3_0,Q3_1,Q4_0,Q4_1. -/
noncomputable def exteriorBootstrapQ (D : Set (ℝ × ℝ))
    (Ω r φ : ℝ × ℝ → ℝ) (β δ₁ δ₂ b : ℝ) : Fin 8 → (ℝ × ℝ) → ℝ :=
  ![exteriorQ1 D r β δ₁ 0, exteriorQ1 D r β δ₁ 1,
    exteriorQ2 D Ω β δ₂ 0, exteriorQ2 D Ω β δ₂ 1,
    exteriorQ3 D φ β b 0, exteriorQ3 D φ β b 1,
    exteriorQ4 D φ β b 0, exteriorQ4 D φ β b 1]

/-- Graph node P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-BOOTSTRAP §2.10, BS1): endpoint source bounds imply the initial
bootstrap bounds for the actual eight normalized functionals. -/
theorem exteriorBootstrap_corner {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {β δ₁ δ₂ b : ℝ} (hb : b < 0)
    (hr : ∀ i ≤ 1, |((partialV D)^[i+2] r) (b,0)| ≤
      |b|^(((i : ℝ)+1)*β+1+δ₁)/2)
    (hω : ∀ i ≤ 1, |((partialV D)^[i+1] (fun p => Real.log (Ω p))) (b,0)| ≤
      |b|^((i : ℝ)*β+δ₂)/2) :
    ∀ j, exteriorBootstrapQ D Ω r φ β δ₁ δ₂ b j (b,0) ≤ 1/2 := by
  have hx : 0 < |b| := abs_pos.mpr hb.ne
  have h1 (i : ℕ) (hi : i ≤ 1) : exteriorQ1 D r β δ₁ i (b,0) ≤ 1/2 := by
    simp only [exteriorQ1]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).2 (by linarith [hr i hi])
  have h2 (i : ℕ) (hi : i ≤ 1) : exteriorQ2 D Ω β δ₂ i (b,0) ≤ 1/2 := by
    simp only [exteriorQ2]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).2 (by linarith [hω i hi])
  intro j
  fin_cases j
  · simpa [exteriorBootstrapQ] using h1 0 (by omega)
  · simpa [exteriorBootstrapQ] using h1 1 (by omega)
  · simpa [exteriorBootstrapQ] using h2 0 (by omega)
  · simpa [exteriorBootstrapQ] using h2 1 (by omega)
  · norm_num [exteriorBootstrapQ, exteriorQ3]
  · norm_num [exteriorBootstrapQ, exteriorQ3]
  · norm_num [exteriorBootstrapQ, exteriorQ4]
  · norm_num [exteriorBootstrapQ, exteriorQ4]

end CriticalCollapse.P66ExtA
