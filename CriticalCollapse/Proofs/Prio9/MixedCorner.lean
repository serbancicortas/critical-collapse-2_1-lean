module

public import CriticalCollapse.Proofs.Prio9.MixedCornerUniform

@[expose] public section
namespace CriticalCollapse.Prio9
open Set CentreExt Bnc181 YClass
open scoped ContDiff

/-- Graph node BN-07: original
one-sided smooth centre data and compatible C3/C4 cone data give a
classical mixed solution with all normalized centre clauses, prescribed
cone data, and uniqueness among C2 solutions with those SAME data.
Derivatives at both endpoints are taken within the source interval.
The companion bn07_mixedCorner_uniform proves the required dependence
of a COMMON width on ONLY the original data norms and Lambda. -/
theorem bn07_mixedCorner {Λ c L : ℝ} (hΛ : Λ < 0) (hL : 0 < L)
    {a rC wC φC : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Icc (c-L) c))
    (cr : ContDiffOn ℝ 4 rC (Icc 0 L)) (cw : ContDiffOn ℝ 3 wC (Icc 0 L))
    (cp : ContDiffOn ℝ 3 φC (Icc 0 L))
    (hw0 : wC 0=0) (hr0 : rC 0=0) (hr1 : derivWithin rC (Icc 0 L) 0=1/2)
    (hr2 : iteratedDerivWithin 2 rC (Icc 0 L) 0=0)
    (hr3 : iteratedDerivWithin 3 rC (Icc 0 L) 0=|Λ|/4)
    (hr4 : iteratedDerivWithin 4 rC (Icc 0 L) 0=0)
    (hp0 : φC 0=a c)
    (hp1 : derivWithin φC (Icc 0 L) 0=derivWithin a (Icc (c-L) c) c/2)
    (hp2 : iteratedDerivWithin 2 φC (Icc 0 L) 0=
      (3/8:ℝ)*iteratedDerivWithin 2 a (Icc (c-L) c) c)
    (hp3 : iteratedDerivWithin 3 φC (Icc 0 L) 0=
      (5/16:ℝ)*iteratedDerivWithin 3 a (Icc (c-L) c) c)
    (ray : ∀ y ∈ Icc 0 L, derivWithin wC (Icc 0 L) y*derivWithin rC (Icc 0 L) y=
      derivWithin (derivWithin rC (Icc 0 L)) (Icc 0 L) y+
        rC y*(derivWithin φC (Icc 0 L) y*derivWithin φC (Icc 0 L) y)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ L ∧ ∃ W R F : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (bnc04Domain (c-δ) c (c+δ)) W R F ∧
      ((∀ p ∈ bnc04Domain (c-δ) c (c+δ), 0 ≤ R p ∧ (R p=0 ↔ p ∈ centerLine)) ∧
        ∀ p ∈ bnc04Domain (c-δ) c (c+δ), p.1=p.2 →
          partialV (bnc04Domain (c-δ) c (c+δ)) R p=1/2 ∧ F p=a p.1 ∧
          partialU (bnc04Domain (c-δ) c (c+δ)) F p=derivWithin a (Icc (c-L) c) p.1/2 ∧
          partialV (bnc04Domain (c-δ) c (c+δ)) F p=derivWithin a (Icc (c-L) c) p.1/2 ∧
          W p=1 ∧ partialU (bnc04Domain (c-δ) c (c+δ)) W p=0 ∧
          partialV (bnc04Domain (c-δ) c (c+δ)) W p=0) ∧
      (∀ y ∈ Icc 0 δ, W (c,c+y)=Real.exp (wC y) ∧ R (c,c+y)=rC y ∧ F (c,c+y)=φC y) ∧
      ∀ W' R' F' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (bnc04Domain (c-δ) c (c+δ)) W' R' F' →
        ((∀ p ∈ bnc04Domain (c-δ) c (c+δ), 0 ≤ R' p ∧ (R' p=0 ↔ p ∈ centerLine)) ∧
          ∀ p ∈ bnc04Domain (c-δ) c (c+δ), p.1=p.2 →
            partialV (bnc04Domain (c-δ) c (c+δ)) R' p=1/2 ∧ F' p=a p.1 ∧
            partialU (bnc04Domain (c-δ) c (c+δ)) F' p=derivWithin a (Icc (c-L) c) p.1/2 ∧
            partialV (bnc04Domain (c-δ) c (c+δ)) F' p=derivWithin a (Icc (c-L) c) p.1/2 ∧
            W' p=1 ∧ partialU (bnc04Domain (c-δ) c (c+δ)) W' p=0 ∧
            partialV (bnc04Domain (c-δ) c (c+δ)) W' p=0) →
        (∀ y ∈ Icc 0 δ, W' (c,c+y)=Real.exp (wC y) ∧ R' (c,c+y)=rC y ∧ F' (c,c+y)=φC y) →
        EqOn W' W (bnc04Domain (c-δ) c (c+δ)) ∧
        EqOn R' R (bnc04Domain (c-δ) c (c+δ)) ∧
        EqOn F' F (bnc04Domain (c-δ) c (c+δ)) := by
  let KA := Bnc238.fC3Norm (c-L) L a
  let KC := ckNorm 3 L φC+ckNorm 3 L wC+ckNorm 4 L rC
  have hKA : 0 ≤ KA := ENNReal.toReal_nonneg
  have hKC : 0 ≤ KC := add_nonneg (add_nonneg ckNorm_nonneg ckNorm_nonneg) ckNorm_nonneg
  obtain ⟨δ,hδ,hδL,make⟩ := bn07_mixedCorner_uniform hΛ hL hKA hKC
  exact ⟨δ,hδ,hδL,make c a rC wC φC ha cr cw cp hw0 hr0 hr1 hr2 hr3 hr4
    hp0 hp1 hp2 hp3 ray (le_refl KA) (le_refl KC)⟩

end CriticalCollapse.Prio9
