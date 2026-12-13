module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Proofs.DoubleNull.Diffeo

@[expose] public section

/-!
# Null reparametrisations of the double-null system (GT-32, transport lemmas)

The setting of graph node GT-32:
`f`, `g` increasing `C^m` diffeomorphisms of intervals `I → I'`, `J → J'`; the barred domain
`Db ⊆ I × J`; the unbarred domain `D = (f × g)(Db)`; the unbarred fields defined from the barred
ones by `r(f ū, g v̄) = r̄(ū, v̄)`, `φ(f ū, g v̄) = φ̄(ū, v̄)`,
`Ω²(f ū, g v̄) = Ω̄²(ū, v̄) / (f'(ū) g'(v̄))`.
-/

namespace CriticalCollapse
namespace DoubleNull

open Set

/-- The domain data of a null reparametrisation `(u, v) = (f ū, g v̄)` ( GT-32
setting, L.886): `f : I → I'`, `g : J → J'` increasing `C^m` diffeomorphisms of intervals with
inverses `fi`, `gi`, the barred domain `Db ⊆ I × J`, and `D = (f × g)(Db)`. -/
structure IsNullReparam (m : ℕ) (f fi g gi : ℝ → ℝ) (I I' J J' : Set ℝ)
    (Db D : Set (ℝ × ℝ)) : Prop where
  hf : IsIncrDiffeoOn m f fi I I'
  hg : IsIncrDiffeoOn m g gi J J'
  sub : Db ⊆ I ×ˢ J
  image : D = (fun q => (f q.1, g q.2)) '' Db

namespace IsNullReparam

variable {m : ℕ} {f fi g gi : ℝ → ℝ} {I I' J J' : Set ℝ} {Db D : Set (ℝ × ℝ)}

lemma mem (R : IsNullReparam m f fi g gi I I' J J' Db D) {p : ℝ × ℝ} (hp : p ∈ D) :
    (fi p.1, gi p.2) ∈ Db ∧ (f (fi p.1), g (gi p.2)) = p ∧ p.1 ∈ I' ∧ p.2 ∈ J' := by
  rw [R.image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have h1 := (R.sub hq).1
  have h2 := (R.sub hq).2
  refine ⟨?_, ?_, R.hf.mapsTo h1, R.hg.mapsTo h2⟩
  · simp only [R.hf.leftInvOn h1, R.hg.leftInvOn h2]; exact hq
  · simp only [R.hf.leftInvOn h1, R.hg.leftInvOn h2]

lemma mem_image (R : IsNullReparam m f fi g gi I I' J J' Db D) {q : ℝ × ℝ} (hq : q ∈ Db) :
    (f q.1, g q.2) ∈ D ∧ (fi (f q.1), gi (g q.2)) = q := by
  refine ⟨by rw [R.image]; exact ⟨q, hq, rfl⟩, ?_⟩
  simp only [R.hf.leftInvOn (R.sub hq).1, R.hg.leftInvOn (R.sub hq).2]

/-- The inverse reparametrisation. -/
lemma symm (R : IsNullReparam m f fi g gi I I' J J' Db D) :
    IsNullReparam m fi f gi g I' I J' J D Db where
  hf := R.hf.symm
  hg := R.hg.symm
  sub := fun p hp => ⟨(R.mem hp).2.2.1, (R.mem hp).2.2.2⟩
  image := by
    ext q
    constructor
    · intro hq
      exact ⟨(f q.1, g q.2), (R.mem_image hq).1, (R.mem_image hq).2⟩
    · rintro ⟨p, hp, rfl⟩
      exact (R.mem hp).1

/-- `(f × g)` is injective on `I × J`. -/
lemma injOn (R : IsNullReparam m f fi g gi I I' J J' Db D) :
    InjOn (fun q : ℝ × ℝ => (f q.1, g q.2)) (I ×ˢ J) := by
  intro x hx y hy hxy
  simp only [Prod.mk.injEq] at hxy
  have e1 : x.1 = y.1 := by rw [← R.hf.leftInvOn hx.1, ← R.hf.leftInvOn hy.1, hxy.1]
  have e2 : x.2 = y.2 := by rw [← R.hg.leftInvOn hx.2, ← R.hg.leftInvOn hy.2, hxy.2]
  exact Prod.ext e1 e2

/-- The unbarred domain has unique derivatives if the barred one does. -/
lemma uniqueDiffOn_image (R : IsNullReparam m f fi g gi I I' J J' Db D) (hm : 1 ≤ m)
    (hU : UniqueDiffOn ℝ Db) : UniqueDiffOn ℝ D := by
  rw [R.image]
  refine hU.image (f' := fun q => (derivWithin f I q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (derivWithin g J q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) ?_ ?_
  · intro q hq
    have h1 : HasFDerivWithinAt (fun x : ℝ × ℝ => f x.1)
        (derivWithin f I q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) Db q :=
      (R.hf.hasDerivWithinAt hm (R.sub hq).1).comp_hasFDerivWithinAt q
        hasFDerivWithinAt_fst (fun x hx => (R.sub hx).1)
    have h2 : HasFDerivWithinAt (fun x : ℝ × ℝ => g x.2)
        (derivWithin g J q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) Db q :=
      (R.hg.hasDerivWithinAt hm (R.sub hq).2).comp_hasFDerivWithinAt q
        hasFDerivWithinAt_snd (fun x hx => (R.sub hx).2)
    exact h1.prodMk h2
  · intro q hq
    have a0 := (R.hf.derivWithin_pos hm (R.sub hq).1).ne'
    have b0 := (R.hg.derivWithin_pos hm (R.sub hq).2).ne'
    apply Function.Surjective.denseRange
    intro y
    refine ⟨(y.1 / derivWithin f I q.1, y.2 / derivWithin g J q.2), ?_⟩
    ext <;> simp [a0, b0, mul_div_cancel₀]

end IsNullReparam

variable {m : ℕ} {f fi g gi : ℝ → ℝ} {I I' J J' : Set ℝ} {Db D : Set (ℝ × ℝ)}
  {Ω2b rb φb Ω2 r φ : ℝ × ℝ → ℝ}

/-- The unbarred fields in terms of the barred ones, read through the inverse map
`G = (f⁻¹, g⁻¹)`: `r = r̄ ∘ G`, `φ = φ̄ ∘ G`, `Ω² = (Ω̄² ∘ G) · (f⁻¹)' · (g⁻¹)'` on `D`. -/
lemma fields_eq_of_reparam (R : IsNullReparam m f fi g gi I I' J J' Db D) (hm : 1 ≤ m)
    (hr : ∀ q ∈ Db, r (f q.1, g q.2) = rb q) (hφ : ∀ q ∈ Db, φ (f q.1, g q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω2 (f q.1, g q.2) = Ω2b q / (derivWithin f I q.1 * derivWithin g J q.2))
    {p : ℝ × ℝ} (hp : p ∈ D) :
    r p = rb (fi p.1, gi p.2) ∧ φ p = φb (fi p.1, gi p.2) ∧
      Ω2 p = Ω2b (fi p.1, gi p.2) * (derivWithin fi I' p.1 * derivWithin gi J' p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := R.mem hp
  have er := hr _ h1
  have eφ := hφ _ h1
  have eΩ := hΩ _ h1
  dsimp only at er eφ eΩ
  rw [h2] at er eφ eΩ
  refine ⟨er, eφ, ?_⟩
  rw [eΩ, R.hf.derivWithin_inv_eq hm h3, R.hg.derivWithin_inv_eq hm h4, div_eq_mul_inv, mul_inv]

/-- The barred fields in terms of the unbarred ones (the inverse reparametrisation). -/
lemma fields_eq_of_reparam_symm (R : IsNullReparam m f fi g gi I I' J J' Db D) (hm : 1 ≤ m)
    (hr : ∀ q ∈ Db, r (f q.1, g q.2) = rb q) (hφ : ∀ q ∈ Db, φ (f q.1, g q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω2 (f q.1, g q.2) = Ω2b q / (derivWithin f I q.1 * derivWithin g J q.2)) :
    (∀ p ∈ D, rb (fi p.1, gi p.2) = r p) ∧ (∀ p ∈ D, φb (fi p.1, gi p.2) = φ p) ∧
      (∀ p ∈ D, Ω2b (fi p.1, gi p.2) =
        Ω2 p / (derivWithin fi I' p.1 * derivWithin gi J' p.2)) := by
  refine ⟨fun p hp => (fields_eq_of_reparam R hm hr hφ hΩ hp).1.symm,
    fun p hp => (fields_eq_of_reparam R hm hr hφ hΩ hp).2.1.symm, fun p hp => ?_⟩
  have a0 := (R.hf.symm.derivWithin_pos hm (R.mem hp).2.2.1).ne'
  have b0 := (R.hg.symm.derivWithin_pos hm (R.mem hp).2.2.2).ne'
  rw [(fields_eq_of_reparam R hm hr hφ hΩ hp).2.2]
  field_simp

/-- Regularity transport (one direction): if the barred fields are `C^k`, `C^{k+1}`, `C^k`, so are
the unbarred ones, for `C^{k+1}` gauge maps. -/
lemma contDiff_of_reparam {k : ℕ} (R : IsNullReparam (k + 1) f fi g gi I I' J J' Db D)
    (hr : ∀ q ∈ Db, r (f q.1, g q.2) = rb q) (hφ : ∀ q ∈ Db, φ (f q.1, g q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω2 (f q.1, g q.2) = Ω2b q / (derivWithin f I q.1 * derivWithin g J q.2))
    (hΩc : ContDiffOn ℝ k Ω2b Db) (hrc : ContDiffOn ℝ (k + 1 : ℕ) rb Db)
    (hφc : ContDiffOn ℝ k φb Db) :
    ContDiffOn ℝ k Ω2 D ∧ ContDiffOn ℝ (k + 1 : ℕ) r D ∧ ContDiffOn ℝ k φ D := by
  have hm : 1 ≤ k + 1 := by omega
  have hGc : ContDiffOn ℝ (k + 1 : ℕ) (fun x : ℝ × ℝ => (fi x.1, gi x.2)) D :=
    (R.hf.contDiffOn_inv.comp contDiffOn_fst (fun x hx => (R.mem hx).2.2.1)).prodMk
      (R.hg.contDiffOn_inv.comp contDiffOn_snd (fun x hx => (R.mem hx).2.2.2))
  have hGc' : ContDiffOn ℝ k (fun x : ℝ × ℝ => (fi x.1, gi x.2)) D :=
    hGc.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
  have hGm : MapsTo (fun x : ℝ × ℝ => (fi x.1, gi x.2)) D Db := fun x hx => (R.mem hx).1
  have hfid : ContDiffOn ℝ k (fun x : ℝ × ℝ => derivWithin fi I' x.1) D :=
    R.hf.symm.contDiffOn_derivWithin.comp contDiffOn_fst (fun x hx => (R.mem hx).2.2.1)
  have hgid : ContDiffOn ℝ k (fun x : ℝ × ℝ => derivWithin gi J' x.2) D :=
    R.hg.symm.contDiffOn_derivWithin.comp contDiffOn_snd (fun x hx => (R.mem hx).2.2.2)
  refine ⟨?_, ?_, ?_⟩
  · exact ((hΩc.comp hGc' hGm).mul (hfid.mul hgid)).congr
      (fun p hp => (fields_eq_of_reparam R hm hr hφ hΩ hp).2.2)
  · exact (hrc.comp hGc hGm).congr (fun p hp => (fields_eq_of_reparam R hm hr hφ hΩ hp).1)
  · exact (hφc.comp hGc' hGm).congr (fun p hp => (fields_eq_of_reparam R hm hr hφ hΩ hp).2.1)

/-- The partials of the unbarred fields in terms of the barred ones, at a point of `D`, for a
barred `C^2` solution: first partials of `r`, `φ`, and the chain/product rule for
`c(v) · h(G x)` and `c(u) · h(G x)` with `G = (f⁻¹, g⁻¹)`. -/
lemma partials_of_reparam {k : ℕ} (R : IsNullReparam (k + 1) f fi g gi I I' J J' Db D)
    (hk : 1 ≤ k) (hU : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D) :
    (∀ {h : ℝ × ℝ → ℝ}, DifferentiableWithinAt ℝ h Db (fi p.1, gi p.2) →
      DifferentiableWithinAt ℝ (fun x => h (fi x.1, gi x.2)) D p ∧
      partialU D (fun x => h (fi x.1, gi x.2)) p =
        derivWithin fi I' p.1 * partialU Db h (fi p.1, gi p.2) ∧
      partialV D (fun x => h (fi x.1, gi x.2)) p =
        derivWithin gi J' p.2 * partialV Db h (fi p.1, gi p.2)) ∧
    (∀ {c : ℝ → ℝ} {h : ℝ × ℝ → ℝ}, DifferentiableWithinAt ℝ c J' p.2 →
      DifferentiableWithinAt ℝ h Db (fi p.1, gi p.2) →
      partialU D (fun x => c x.2 * h (fi x.1, gi x.2)) p =
        c p.2 * (derivWithin fi I' p.1 * partialU Db h (fi p.1, gi p.2))) ∧
    (∀ {c : ℝ → ℝ} {h : ℝ × ℝ → ℝ}, DifferentiableWithinAt ℝ c I' p.1 →
      DifferentiableWithinAt ℝ h Db (fi p.1, gi p.2) →
      partialV D (fun x => c x.1 * h (fi x.1, gi x.2)) p =
        c p.1 * (derivWithin gi J' p.2 * partialV Db h (fi p.1, gi p.2))) := by
  have hm : 1 ≤ k + 1 := by omega
  obtain ⟨-, -, hp1, hp2⟩ := R.mem hp
  have hI : MapsTo Prod.fst D I' := fun x hx => (R.mem hx).2.2.1
  have hJ : MapsTo Prod.snd D J' := fun x hx => (R.mem hx).2.2.2
  have hGm : MapsTo (fun x : ℝ × ℝ => (fi x.1, gi x.2)) D Db := fun x hx => (R.mem hx).1
  have hfi := R.hf.symm.hasDerivWithinAt hm hp1
  have hgi := R.hg.symm.hasDerivWithinAt hm hp2
  have hGd : DifferentiableWithinAt ℝ (fun x : ℝ × ℝ => (fi x.1, gi x.2)) D p :=
    (hfi.differentiableWithinAt.comp p differentiableWithinAt_fst hI).prodMk
      (hgi.differentiableWithinAt.comp p differentiableWithinAt_snd hJ)
  have chain : ∀ {h : ℝ × ℝ → ℝ}, DifferentiableWithinAt ℝ h Db (fi p.1, gi p.2) →
      DifferentiableWithinAt ℝ (fun x => h (fi x.1, gi x.2)) D p ∧
      partialU D (fun x => h (fi x.1, gi x.2)) p =
        derivWithin fi I' p.1 * partialU Db h (fi p.1, gi p.2) ∧
      partialV D (fun x => h (fi x.1, gi x.2)) p =
        derivWithin gi J' p.2 * partialV Db h (fi p.1, gi p.2) := by
    intro h hh
    exact ⟨hh.comp p hGd hGm, partial_comp_reparam (hU p hp) hI hJ hGm hfi hgi hh⟩
  refine ⟨chain, ?_, ?_⟩
  · intro c h hc hh
    have hc2 : DifferentiableWithinAt ℝ (fun x : ℝ × ℝ => c x.2) D p :=
      hc.comp p differentiableWithinAt_snd hJ
    rw [partialU_mul (hU p hp) hc2 (chain hh).1, (chain hh).2.1,
      (partialV_comp_snd (hU p hp) hJ hc.hasDerivWithinAt).1]
    ring
  · intro c h hc hh
    have hc1 : DifferentiableWithinAt ℝ (fun x : ℝ × ℝ => c x.1) D p :=
      hc.comp p differentiableWithinAt_fst hI
    rw [partialV_mul (hU p hp) hc1 (chain hh).1, (chain hh).2.2,
      (partialU_comp_fst (hU p hp) hI hc.hasDerivWithinAt).2]
    ring

/-- Transport of a double-null solution (one direction): if the barred fields form a `C^k`
solution on `Db`, the unbarred fields form a `C^k` solution on `D`. -/
theorem isDoubleNullSolution_of_reparam {k : ℕ} {Λ : ℝ}
    (R : IsNullReparam (k + 1) f fi g gi I I' J J' Db D)
    (hr : ∀ q ∈ Db, r (f q.1, g q.2) = rb q) (hφ : ∀ q ∈ Db, φ (f q.1, g q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω2 (f q.1, g q.2) = Ω2b q / (derivWithin f I q.1 * derivWithin g J q.2))
    (hsol : IsDoubleNullSolution k Λ Db Ω2b rb φb) : IsDoubleNullSolution k Λ D Ω2 r φ := by
  obtain ⟨hk, hUb, hΩc, hrc, hφc, hΩpos, heq⟩ := hsol
  have hm : 1 ≤ k + 1 := by omega
  have hk1 : 1 ≤ k := by omega
  have hU : UniqueDiffOn ℝ D := R.uniqueDiffOn_image hm hUb
  have hF := fun {p} (hp : p ∈ D) => fields_eq_of_reparam R hm hr hφ hΩ hp
  have hreg := contDiff_of_reparam R hr hφ hΩ hΩc hrc hφc
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  -- barred regularity
  have hrc2 : ContDiffOn ℝ 2 rb Db := hrc.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1))
  have hφc2 : ContDiffOn ℝ 2 φb Db := hφc.of_le hk2
  have hΩc2 : ContDiffOn ℝ 2 Ω2b Db := hΩc.of_le hk2
  have hΩ0 : ∀ q ∈ Db, Ω2b q ≠ 0 := fun q hq => (hΩpos q hq).ne'
  have hLc : ContDiffOn ℝ 2 (fun q => Real.log (Ω2b q)) Db := hΩc2.log hΩ0
  have hIc : ContDiffOn ℝ 1 (fun q => (Ω2b q)⁻¹) Db :=
    (hΩc2.inv hΩ0).of_le (by norm_num)
  have hrU : ContDiffOn ℝ 1 (partialU Db rb) Db :=
    contDiffOn_partialU (n := 1) (hrc2.of_le (by norm_num)) hUb
  have hrV : ContDiffOn ℝ 1 (partialV Db rb) Db :=
    contDiffOn_partialV (n := 1) (hrc2.of_le (by norm_num)) hUb
  have dHu : ∀ q ∈ Db,
      DifferentiableWithinAt ℝ (fun q => (Ω2b q)⁻¹ * partialU Db rb q) Db q :=
    fun q hq => ((hIc.mul hrU).differentiableOn (by norm_num)) q hq
  have dHv : ∀ q ∈ Db,
      DifferentiableWithinAt ℝ (fun q => (Ω2b q)⁻¹ * partialV Db rb q) Db q :=
    fun q hq => ((hIc.mul hrV).differentiableOn (by norm_num)) q hq
  -- one-variable factors
  have hfid1 : ContDiffOn ℝ 1 (derivWithin fi I') I' :=
    R.hf.symm.contDiffOn_derivWithin.of_le (by exact_mod_cast hk1)
  have hgid1 : ContDiffOn ℝ 1 (derivWithin gi J') J' :=
    R.hg.symm.contDiffOn_derivWithin.of_le (by exact_mod_cast hk1)
  have hfpos : ∀ x ∈ I', 0 < derivWithin fi I' x := fun x hx => R.hf.symm.derivWithin_pos hm hx
  have hgpos : ∀ x ∈ J', 0 < derivWithin gi J' x := fun x hx => R.hg.symm.derivWithin_pos hm hx
  have hlogg : ContDiffOn ℝ 1 (derivWithin (fun y => Real.log (derivWithin gi J' y)) J') J' := by
    have h2 : ContDiffOn ℝ 2 (derivWithin gi J') J' :=
      R.hg.symm.contDiffOn_derivWithin.of_le hk2
    exact (h2.log (fun x hx => (hgpos x hx).ne')).derivWithin R.hg.symm.uniqueDiffOn
      (by norm_num)
  -- first partials of the unbarred fields, on all of `D`
  have ru : ∀ p ∈ D, partialU D r p =
      derivWithin fi I' p.1 * partialU Db rb (fi p.1, gi p.2) := by
    intro p hp
    have hPp := partials_of_reparam R hk1 hU hp
    rw [partialU_congr (fun x hx => (hF hx).1) hp]
    exact (hPp.1 (differentiableWithinAt_of_contDiffOn hrc2 (by norm_num) (R.mem hp).1)).2.1
  have rv : ∀ p ∈ D, partialV D r p =
      derivWithin gi J' p.2 * partialV Db rb (fi p.1, gi p.2) := by
    intro p hp
    have hPp := partials_of_reparam R hk1 hU hp
    rw [partialV_congr (fun x hx => (hF hx).1) hp]
    exact (hPp.1 (differentiableWithinAt_of_contDiffOn hrc2 (by norm_num) (R.mem hp).1)).2.2
  have φu : ∀ p ∈ D, partialU D φ p =
      derivWithin fi I' p.1 * partialU Db φb (fi p.1, gi p.2) := by
    intro p hp
    have hPp := partials_of_reparam R hk1 hU hp
    rw [partialU_congr (fun x hx => (hF hx).2.1) hp]
    exact (hPp.1 (differentiableWithinAt_of_contDiffOn hφc2 (by norm_num) (R.mem hp).1)).2.1
  have φv : ∀ p ∈ D, partialV D φ p =
      derivWithin gi J' p.2 * partialV Db φb (fi p.1, gi p.2) := by
    intro p hp
    have hPp := partials_of_reparam R hk1 hU hp
    rw [partialV_congr (fun x hx => (hF hx).2.1) hp]
    exact (hPp.1 (differentiableWithinAt_of_contDiffOn hφc2 (by norm_num) (R.mem hp).1)).2.2
  -- `∂_v log Ω²` on all of `D`
  have Lv : ∀ p ∈ D, partialV D (fun q => Real.log (Ω2 q)) p =
      derivWithin gi J' p.2 * partialV Db (fun q => Real.log (Ω2b q)) (fi p.1, gi p.2) +
        derivWithin (fun y => Real.log (derivWithin gi J' y)) J' p.2 := by
    intro p hp
    obtain ⟨hq, -, hp1, hp2⟩ := R.mem hp
    have hPp := partials_of_reparam R hk1 hU hp
    have hI : MapsTo Prod.fst D I' := fun x hx => (R.mem hx).2.2.1
    have hJ : MapsTo Prod.snd D J' := fun x hx => (R.mem hx).2.2.2
    have heqon : EqOn (fun q => Real.log (Ω2 q))
        (fun x => Real.log (Ω2b (fi x.1, gi x.2)) +
          (Real.log (derivWithin fi I' x.1) + Real.log (derivWithin gi J' x.2))) D := by
      intro x hx
      obtain ⟨hxq, -, hx1, hx2⟩ := R.mem hx
      simp only
      rw [(hF hx).2.2, Real.log_mul (hΩ0 _ hxq) (mul_pos (hfpos _ hx1) (hgpos _ hx2)).ne',
        Real.log_mul (hfpos _ hx1).ne' (hgpos _ hx2).ne']
    have dA : DifferentiableWithinAt ℝ (fun y => Real.log (derivWithin fi I' y)) I' p.1 :=
      ((hfid1.log (fun x hx => (hfpos x hx).ne')).differentiableOn (by norm_num)) _ hp1
    have dB : DifferentiableWithinAt ℝ (fun y => Real.log (derivWithin gi J' y)) J' p.2 :=
      ((hgid1.log (fun x hx => (hgpos x hx).ne')).differentiableOn (by norm_num)) _ hp2
    have dL := differentiableWithinAt_of_contDiffOn hLc (by norm_num) hq
    have hA := (partialU_comp_fst (hU p hp) hI dA.hasDerivWithinAt).2
    have hB := (partialV_comp_snd (hU p hp) hJ dB.hasDerivWithinAt).2
    try dsimp only at hA hB
    have dA1 : DifferentiableWithinAt ℝ (fun x : ℝ × ℝ => Real.log (derivWithin fi I' x.1)) D p :=
      dA.comp p differentiableWithinAt_fst hI
    have dB1 : DifferentiableWithinAt ℝ (fun x : ℝ × ℝ => Real.log (derivWithin gi J' x.2)) D p :=
      dB.comp p differentiableWithinAt_snd hJ
    have dAB : DifferentiableWithinAt ℝ (fun x : ℝ × ℝ => Real.log (derivWithin fi I' x.1) +
        Real.log (derivWithin gi J' x.2)) D p := dA1.add dB1
    rw [partialV_congr heqon hp, partialV_add (hU p hp) (hPp.1 dL).1 dAB,
      partialV_add (hU p hp) dA1 dB1, (hPp.1 dL).2.2, hA, hB, zero_add]
  refine ⟨hk, hU, hreg.1, hreg.2.1, hreg.2.2, ?_, ?_⟩
  · intro p hp
    obtain ⟨hq, -, hp1, hp2⟩ := R.mem hp
    rw [(hF hp).2.2]
    exact mul_pos (hΩpos _ hq) (mul_pos (hfpos _ hp1) (hgpos _ hp2))
  intro p hp
  obtain ⟨hq, -, hp1, hp2⟩ := R.mem hp
  have hPp := partials_of_reparam R hk1 hU hp
  obtain ⟨e1, e2, e3, e4, e5⟩ := heq _ hq
  have a0 := (hfpos _ hp1).ne'
  have b0 := (hgpos _ hp2).ne'
  have dg : DifferentiableWithinAt ℝ (derivWithin gi J') J' p.2 :=
    (hgid1.differentiableOn (by norm_num)) _ hp2
  have df : DifferentiableWithinAt ℝ (derivWithin fi I') I' p.1 :=
    (hfid1.differentiableOn (by norm_num)) _ hp1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (wave φ)
    have huv : partialU D (partialV D φ) p = derivWithin gi J' p.2 *
        (derivWithin fi I' p.1 * partialU Db (partialV Db φb) (fi p.1, gi p.2)) := by
      rw [partialU_congr (fun x hx => φv x hx) hp]
      exact hPp.2.1 dg (differentiableWithinAt_partialV hφc2 hUb hq)
    rw [huv, (hF hp).1, ru p hp, rv p hp, φu p hp, φv p hp]
    linear_combination (derivWithin fi I' p.1 * derivWithin gi J' p.2) * e1
  · -- (wave r)
    have huv : partialU D (partialV D r) p = derivWithin gi J' p.2 *
        (derivWithin fi I' p.1 * partialU Db (partialV Db rb) (fi p.1, gi p.2)) := by
      rw [partialU_congr (fun x hx => rv x hx) hp]
      exact hPp.2.1 dg (differentiableWithinAt_partialV hrc2 hUb hq)
    rw [huv, (hF hp).1, (hF hp).2.2]
    linear_combination (derivWithin fi I' p.1 * derivWithin gi J' p.2) * e2
  · -- (wave Ω)
    have dLv : DifferentiableWithinAt ℝ (partialV Db (fun q => Real.log (Ω2b q))) Db
        (fi p.1, gi p.2) := differentiableWithinAt_partialV hLc hUb hq
    have hJ : MapsTo Prod.snd D J' := fun x hx => (R.mem hx).2.2.2
    have dB' := (hlogg.differentiableOn (by norm_num)) _ hp2
    have hB := (partialV_comp_snd (hU p hp) hJ dB'.hasDerivWithinAt).1
    try dsimp only at hB
    have huv : partialU D (partialV D (fun q => Real.log (Ω2 q))) p = derivWithin gi J' p.2 *
        (derivWithin fi I' p.1 *
          partialU Db (partialV Db (fun q => Real.log (Ω2b q))) (fi p.1, gi p.2)) := by
      have dB2 : DifferentiableWithinAt ℝ (fun x : ℝ × ℝ =>
          derivWithin (fun y => Real.log (derivWithin gi J' y)) J' x.2) D p :=
        dB'.comp p differentiableWithinAt_snd hJ
      have dP : DifferentiableWithinAt ℝ (fun x : ℝ × ℝ => derivWithin gi J' x.2 *
          partialV Db (fun q => Real.log (Ω2b q)) (fi x.1, gi x.2)) D p :=
        (dg.comp p differentiableWithinAt_snd hJ).mul (hPp.1 dLv).1
      rw [partialU_congr (fun x hx => Lv x hx) hp, partialU_add (hU p hp) dP dB2,
        hPp.2.1 dg dLv, hB, add_zero]
    rw [huv, φu p hp, φv p hp, (hF hp).2.2]
    linear_combination (derivWithin fi I' p.1 * derivWithin gi J' p.2) * e3
  · -- (Ray u)
    have heqon : EqOn (fun q => (Ω2 q)⁻¹ * partialU D r q)
        (fun x => (fun y => (derivWithin gi J' y)⁻¹) x.2 *
          (fun q => (Ω2b q)⁻¹ * partialU Db rb q) (fi x.1, gi x.2)) D := by
      intro x hx
      obtain ⟨hxq, -, hx1, hx2⟩ := R.mem hx
      simp only
      rw [(hF hx).2.2, ru x hx]
      have := (hfpos _ hx1).ne'
      have := (hgpos _ hx2).ne'
      have := hΩ0 _ hxq
      field_simp
    have dgi : DifferentiableWithinAt ℝ (fun y => (derivWithin gi J' y)⁻¹) J' p.2 :=
      dg.inv b0
    rw [partialU_congr heqon hp, hPp.2.1 dgi (dHu _ hq), e4, (hF hp).2.2, (hF hp).1, φu p hp]
    field_simp
  · -- (Ray v)
    have heqon : EqOn (fun q => (Ω2 q)⁻¹ * partialV D r q)
        (fun x => (fun y => (derivWithin fi I' y)⁻¹) x.1 *
          (fun q => (Ω2b q)⁻¹ * partialV Db rb q) (fi x.1, gi x.2)) D := by
      intro x hx
      obtain ⟨hxq, -, hx1, hx2⟩ := R.mem hx
      simp only
      rw [(hF hx).2.2, rv x hx]
      have := (hfpos _ hx1).ne'
      have := (hgpos _ hx2).ne'
      have := hΩ0 _ hxq
      field_simp
    have dfi : DifferentiableWithinAt ℝ (fun y => (derivWithin fi I' y)⁻¹) I' p.1 :=
      df.inv a0
    rw [partialV_congr heqon hp, hPp.2.2 dfi (dHv _ hq), e5, (hF hp).2.2, (hF hp).1, φv p hp]
    field_simp

end DoubleNull
end CriticalCollapse
