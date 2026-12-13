module

public import CriticalCollapse.Proofs.Ctx202.GaugeCarriers

@[expose] public section

/-!
# Locality of the CTX-GC seminorm carriers

Every size that occurs in the statement of the CTX-GC root `Gc229.ctxGc_gaugeConversion`
is a supremum over points of a domain of within-domain derivatives. Such a size depends only on the values of the field on that domain. These congruence
lemmas are used in `Gcc248.ChoiceFree` to show that the inverse-gauge choice made by the
`CtxGs187.cnField` (`Function.invFunOn`) is invisible in every exported CTX-GC statement.
No definitions are introduced.
-/

namespace CriticalCollapse.Gcc248

open Set ZClass Loc4b CtxSmall Loc4Tame157 CentreExt Ctx202
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Locality: within-domain coordinate partials of fields that agree on `D` agree on `D`. -/
theorem pd_eqOn {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) (b : Bool) :
    EqOn (pd D b f) (pd D b g) D := by
  intro p hp
  cases b
  · simp only [pd, Bool.false_eq_true, ite_false, partialV, fderivWithin_congr' h hp]
  · simp only [pd, ite_true, partialU, fderivWithin_congr' h hp]

/-- Locality: words of within-domain partials of fields agreeing on `D` agree on `D`. -/
theorem foldr_pd_eqOn {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) (l : List Bool) :
    EqOn (l.foldr (fun b k => pd D b k) f) (l.foldr (fun b k => pd D b k) g) D := by
  induction l with
  | nil => simpa using h
  | cons b l ih => simpa [List.foldr] using pd_eqOn ih b

/-- Locality of the unweighted Hölder seminorm: only points of `Ω` enter. -/
theorem holderSemi_congr {β : ℝ} {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g Ω) :
    holderSemi β Ω f = holderSemi β Ω g := by
  unfold holderSemi
  refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => ?_
  rw [h hx, h hy]

/-- Locality of the weighted seminorm: only points of `Ω` enter. -/
theorem weightedSemi_congr {α : ℝ} {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g Ω) :
    weightedSemi α Ω f = weightedSemi α Ω g := by
  unfold weightedSemi
  refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => ?_
  rw [h hx, h hy]

/-- Locality of `⟨f⟩ = [f]_β + [f]_w`. -/
theorem zSemi_congr {α : ℝ} {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g Ω) :
    zSemi α Ω f = zSemi α Ω g := by
  unfold zSemi
  rw [holderSemi_congr h, weightedSemi_congr h]

/-- Locality of the weighted derivative size `⟨∂^j f⟩`. -/
theorem c3xWeightedDerivativeSize_congr {j : ℕ} {α : ℝ} {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g Ω) :
    c3xWeightedDerivativeSize j α Ω f = c3xWeightedDerivativeSize j α Ω g := by
  unfold c3xWeightedDerivativeSize
  exact iSup_congr fun d => zSemi_congr (foldr_pd_eqOn h _)

/-- Locality of `Z₁`. -/
theorem levelOneSize_congr {α : ℝ} {D : Set (ℝ × ℝ)}
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (h1 : EqOn X.1 Y.1 D) (h2 : EqOn X.2.1 Y.2.1 D) (h3 : EqOn X.2.2 Y.2.2 D) :
    levelOneSize α D X = levelOneSize α D Y := by
  unfold levelOneSize
  rw [c3xWeightedDerivativeSize_congr h1, c3xWeightedDerivativeSize_congr h2,
    c3xWeightedDerivativeSize_congr h3]

/-- Locality of `Z₂`. -/
theorem levelTwoSize_congr {α : ℝ} {D : Set (ℝ × ℝ)}
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (h1 : EqOn X.1 Y.1 D) (h2 : EqOn X.2.1 Y.2.1 D) (h3 : EqOn X.2.2 Y.2.2 D) :
    levelTwoSize α D X = levelTwoSize α D Y := by
  unfold levelTwoSize
  rw [c3xWeightedDerivativeSize_congr h1, c3xWeightedDerivativeSize_congr h2,
    c3xWeightedDerivativeSize_congr h3]

/-- Locality of the exact-order value sets. -/
theorem fieldOrderSet_congr {k : ℕ} {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
    fieldOrderSet k D f = fieldOrderSet k D g := by
  ext z
  constructor
  · rintro ⟨d, p, hp, rfl⟩
    exact ⟨d, p, hp, by simp only [fieldPartial, iteratedFDerivWithin_congr h hp]⟩
  · rintro ⟨d, p, hp, rfl⟩
    exact ⟨d, p, hp, by simp only [fieldPartial, iteratedFDerivWithin_congr h hp]⟩

/-- Locality of the top triple seminorm, hence of `T^cn`. -/
theorem topTripleNorm_congr {m : ℕ} {D : Set (ℝ × ℝ)}
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (h1 : EqOn X.1 Y.1 D) (h2 : EqOn X.2.1 Y.2.1 D) (h3 : EqOn X.2.2 Y.2.2 D) :
    topTripleNorm m D X = topTripleNorm m D Y := by
  unfold topTripleNorm fieldOrderNorm
  rw [fieldOrderSet_congr h1, fieldOrderSet_congr h2, fieldOrderSet_congr h3]

/-- Locality of the one-variable sup norm on `J`. -/
theorem supNorm1_congr {J : Set ℝ} {G H : ℝ → ℝ} (h : EqOn G H J) :
    supNorm1 J G = supNorm1 J H := by
  unfold supNorm1
  exact iSup_congr fun u => iSup_congr fun hu => by rw [h hu]

/-- Locality of the one-variable Hölder seminorm on `J`. -/
theorem holderSemi1_congr {β : ℝ} {J : Set ℝ} {G H : ℝ → ℝ} (h : EqOn G H J) :
    holderSemi1 β J G = holderSemi1 β J H := by
  unfold holderSemi1
  refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => ?_
  rw [h hx, h hy]

/-- Locality of within-interval derivatives: `supNorm1` and `holderSemi1` of the `n`-th
within-`J` derivative only see the values on `J`. -/
theorem iterated_sizes_congr {β : ℝ} {n : ℕ} {J : Set ℝ} {G H : ℝ → ℝ} (h : EqOn G H J) :
    supNorm1 J (iteratedDerivWithin n G J) = supNorm1 J (iteratedDerivWithin n H J) ∧
      holderSemi1 β J (iteratedDerivWithin n G J) = holderSemi1 β J (iteratedDerivWithin n H J) :=
  ⟨supNorm1_congr (iteratedDerivWithin_congr h), holderSemi1_congr (iteratedDerivWithin_congr h)⟩

/-- Locality of the weighted cone-datum quotient. -/
theorem coneWeightedSize_congr {n : ℕ} {α ℓ : ℝ} {d e : ℝ → ℝ} (h : EqOn d e (Icc 0 ℓ)) :
    coneWeightedSize n α ℓ d = coneWeightedSize n α ℓ e := by
  unfold coneWeightedSize
  refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => ?_
  rw [iteratedDerivWithin_congr h (Ioc_subset_Icc_self hx), iteratedDerivWithin_congr h hy]

/-- Locality of the cone `𝒴¹` size. -/
theorem coneYOneSize_congr {α ℓ : ℝ} {d e : ℝ → ℝ} (h : EqOn d e (Icc 0 ℓ)) :
    coneYOneSize α ℓ d = coneYOneSize α ℓ e := by
  unfold coneYOneSize
  rw [supNorm1_congr h, coneWeightedSize_congr h,
    supNorm1_congr (fun x hx => derivWithin_congr h (h hx))]

/-- Locality of the cone `𝒴` size. -/
theorem coneYSize_congr {α ℓ : ℝ} {d e : ℝ → ℝ} (h : EqOn d e (Icc 0 ℓ)) :
    coneYSize α ℓ d = coneYSize α ℓ e := by
  unfold coneYSize
  rw [coneWeightedSize_congr h]
  congr 1
  exact iSup_congr fun j => supNorm1_congr (iteratedDerivWithin_congr h)

end CriticalCollapse.Gcc248
