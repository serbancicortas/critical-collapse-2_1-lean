module

public import CriticalCollapse.Proofs.Prio9.MixedCorner

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set CentreExt Bnc181 YClass
open scoped ContDiff

/-- Graph node BN-07: the complete general
smooth-datum mixed-corner theorem, with the original within-interval centre
data, normalized centre, prescribed cone data and uniqueness in the C2 class.
Reuses the read-only general construction; no predecessor remains assumed. -/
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
  exact Prio9.bn07_mixedCorner hΛ hL ha cr cw cp hw0 hr0 hr1 hr2 hr3 hr4
    hp0 hp1 hp2 hp3 ray

/-- Graph node BN-07, constant scope:
the width precedes the centre location and every centre/cone datum, and
depends only on Lambda, the original interval cap and original data norms. -/
theorem bn07_mixedCorner_uniform {Λ L KA KC : ℝ}
    (hΛ : Λ < 0) (hL : 0 < L) (hKA : 0 ≤ KA) (hKC : 0 ≤ KC)
 :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ L ∧
    ∀ (c : ℝ) (a rC wC φC : ℝ → ℝ)
    (_ha : ContDiffOn ℝ ∞ a (Icc (c-L) c))
    (_cr : ContDiffOn ℝ 4 rC (Icc 0 L)) (_cw : ContDiffOn ℝ 3 wC (Icc 0 L))
    (_cp : ContDiffOn ℝ 3 φC (Icc 0 L))
    (_hw0 : wC 0=0) (_hr0 : rC 0=0) (_hr1 : derivWithin rC (Icc 0 L) 0=1/2)
    (_hr2 : iteratedDerivWithin 2 rC (Icc 0 L) 0=0)
    (_hr3 : iteratedDerivWithin 3 rC (Icc 0 L) 0=|Λ|/4)
    (_hr4 : iteratedDerivWithin 4 rC (Icc 0 L) 0=0)
    (_hp0 : φC 0=a c)
    (_hp1 : derivWithin φC (Icc 0 L) 0=derivWithin a (Icc (c-L) c) c/2)
    (_hp2 : iteratedDerivWithin 2 φC (Icc 0 L) 0=
      (3/8:ℝ)*iteratedDerivWithin 2 a (Icc (c-L) c) c)
    (_hp3 : iteratedDerivWithin 3 φC (Icc 0 L) 0=
      (5/16:ℝ)*iteratedDerivWithin 3 a (Icc (c-L) c) c)
    (_ray : ∀ y ∈ Icc 0 L, derivWithin wC (Icc 0 L) y*derivWithin rC (Icc 0 L) y=
      derivWithin (derivWithin rC (Icc 0 L)) (Icc 0 L) y+
        rC y*(derivWithin φC (Icc 0 L) y*derivWithin φC (Icc 0 L) y))
    (_hnA : Bnc238.fC3Norm (c-L) L a ≤ KA)
    (_hnC : ckNorm 3 L φC+ckNorm 3 L wC+ckNorm 4 L rC ≤ KC),
∃ W R F : ℝ × ℝ → ℝ,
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
  exact Prio9.bn07_mixedCorner_uniform hΛ hL hKA hKC

end CriticalCollapse.BnChainA
