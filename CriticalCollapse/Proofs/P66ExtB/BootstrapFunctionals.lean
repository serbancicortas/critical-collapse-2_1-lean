module

public import CriticalCollapse.Proofs.P66ExtB.Corner

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Source TeX L.2796 and P66-BOOTSTRAP §1.3, k=2: subtract the
quadratic polynomial in the ingoing scalar jets on every u slice. -/
noncomputable def characteristicRemainder (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  exteriorPsi (fun w => φ (p.1,w)) (fun j => ((partialV D)^[j] φ) (p.1,0)) p.2

/-- Source GT-CONT §2.10 Q1_i (L.647) and P66-BOOTSTRAP §2.10: normalized
radius increment, continuously extended to the one-sided V=0 derivative. -/
noncomputable def exteriorBootstrapQ1 (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ)
    (i : ℕ) (β δ₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then |((partialV D)^[i+2] r) (p.1,0)|/|p.1|^(((i : ℝ)+1)*β+1+δ₁)
  else |((partialV D)^[i+1] r) p-((partialV D)^[i+1] r) (p.1,0)|/
    (p.2*|p.1|^(((i : ℝ)+1)*β+1+δ₁))

/-- Source GT-CONT §2.10 Q2_i (L.649): normalized log-lapse increment with
its derivative value at V=0. The lapse argument is the squared lapse. -/
noncomputable def exteriorBootstrapQ2 (D : Set (ℝ × ℝ)) (Ω : ℝ × ℝ → ℝ)
    (i : ℕ) (β δ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let ω := fun p => Real.log (Ω p)
  if p.2 = 0 then |((partialV D)^[i+1] ω) (p.1,0)|/|p.1|^((i : ℝ)*β+δ₂)
  else |((partialV D)^[i] ω) p-((partialV D)^[i] ω) (p.1,0)|/
    (p.2*|p.1|^((i : ℝ)*β+δ₂))

/-- Source GT-CONT §2.10 Q3_i (L.651-655) and P66-BOOTSTRAP (A3): normalized
incoming scalar energy. At V=0 the denominator convention gives zero,
the source continuous extension. -/
noncomputable def exteriorBootstrapQ3 (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (i : ℕ) (β b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ s in p.1..b, |s| *(partialU D ((partialV D)^[i] (characteristicRemainder D φ)) (s,p.2))^2)/
    (p.2^2*|p.1|^(2*((i : ℝ)+1)*β))

/-- Source GT-CONT §2.10 Q4_i (L.657-675) and P66-BOOTSTRAP (A4): normalized
outgoing plus spacetime energy, with zero continuous extension on V=0. -/
noncomputable def exteriorBootstrapQ4 (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (i : ℕ) (β b : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((∫ t in (0 : ℝ)..p.2, (((partialV D)^[i+1] (characteristicRemainder D φ)) (p.1,t))^2)+
    ∫ s in p.1..b, ∫ t in (0 : ℝ)..p.2,
      |s|⁻¹*(((partialV D)^[i+1] (characteristicRemainder D φ)) (s,t))^2)/
    (p.2^2*|p.1|^(2*((i : ℝ)+1)*β))

end CriticalCollapse.P66ExtB
