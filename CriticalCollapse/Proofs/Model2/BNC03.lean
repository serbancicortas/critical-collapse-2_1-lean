module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

/-!
# Graph node BNC-03: class `K` lies in GT's `C²` class

 §2.3, BNC-03 (L.63-68): if `Ω², r, φ ∈ C²(K)` with `Ω² > 0`
satisfy (wave r), (Ray u), (Ray v) (arXiv v1 L.825, L.769, L.770), then `r ∈ C³(K)`.

Carrier of a region `K` (BN-17 regions are closed characteristic triangles/rectangles):
`UniqueDiffOn ℝ K` (within-domain derivatives are the classical one-sided ones) and
`K ⊆ closure (interior K)` (every point is a limit of interior points, as for any convex set with
nonempty interior); the latter is what makes `∂_u ∂_v = ∂_v ∂_u` on `K`.
-/

namespace CriticalCollapse
namespace Model2

open Set DoubleNull

variable {K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}

/-- The derivative of a first-derivative entry is the corresponding second-derivative entry. -/
lemma fderivWithin_entry (hf : ContDiffOn ℝ 2 f K) (hK : UniqueDiffOn ℝ K) {p : ℝ × ℝ}
    (hp : p ∈ K) (v w : ℝ × ℝ) :
    fderivWithin ℝ (fun y => fderivWithin ℝ f K y w) K p v =
      fderivWithin ℝ (fderivWithin ℝ f K) K p v w := by
  have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ f K) K := hf.fderivWithin hK (by norm_num)
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ f K) K p :=
    (h1.differentiableOn (by norm_num)) p hp
  have := fderivWithin_clm_apply (hK p hp) hd (differentiableWithinAt_const (c := w))
  rw [this]
  simp

/-- A `C²` function on a region whose second partials `∂_u²f`, `∂_u∂_v f`, `∂_v²f` are `C¹`
is `C³`. -/
theorem contDiffOn_three_of_second_partials (hf : ContDiffOn ℝ 2 f K) (hK : UniqueDiffOn ℝ K)
    (hint : K ⊆ closure (interior K))
    (huu : ContDiffOn ℝ 1 (partialU K (partialU K f)) K)
    (huv : ContDiffOn ℝ 1 (partialU K (partialV K f)) K)
    (hvv : ContDiffOn ℝ 1 (partialV K (partialV K f)) K) : ContDiffOn ℝ 3 f K := by
  set D2 := fderivWithin ℝ (fderivWithin ℝ f K) K with hD2
  have e11 : EqOn (partialU K (partialU K f)) (fun x => D2 x (1, 0) (1, 0)) K :=
    fun x hx => fderivWithin_entry hf hK hx (1, 0) (1, 0)
  have e12 : EqOn (partialU K (partialV K f)) (fun x => D2 x (1, 0) (0, 1)) K :=
    fun x hx => fderivWithin_entry hf hK hx (1, 0) (0, 1)
  have e22 : EqOn (partialV K (partialV K f)) (fun x => D2 x (0, 1) (0, 1)) K :=
    fun x hx => fderivWithin_entry hf hK hx (0, 1) (0, 1)
  have e21 : EqOn (partialU K (partialV K f)) (fun x => D2 x (0, 1) (1, 0)) K := by
    intro x hx
    rw [e12 hx]
    exact ((hf x hx).isSymmSndFDerivWithinAt (by simp) hK (hint hx) hx (1, 0) (0, 1))
  have c11 : ContDiffOn ℝ 1 (fun x => D2 x (1, 0) (1, 0)) K := huu.congr (fun x hx => (e11 hx).symm)
  have c12 : ContDiffOn ℝ 1 (fun x => D2 x (1, 0) (0, 1)) K := huv.congr (fun x hx => (e12 hx).symm)
  have c21 : ContDiffOn ℝ 1 (fun x => D2 x (0, 1) (1, 0)) K := huv.congr (fun x hx => (e21 hx).symm)
  have c22 : ContDiffOn ℝ 1 (fun x => D2 x (0, 1) (0, 1)) K := hvv.congr (fun x hx => (e22 hx).symm)
  have h3 : (3 : WithTop ℕ∞) = 2 + 1 := by norm_num
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [h3, contDiffOn_succ_iff_fderivWithin hK]
  refine ⟨hf.differentiableOn (by norm_num), by simp, ?_⟩
  rw [h2, contDiffOn_succ_iff_fderivWithin hK]
  have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ f K) K := hf.fderivWithin hK (by norm_num)
  refine ⟨h1.differentiableOn (by norm_num), by simp, ?_⟩
  rw [contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_clm_apply]
  intro w
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hexp : (fun x => D2 x v w) = fun x =>
      v.1 * w.1 * D2 x (1, 0) (1, 0) + v.1 * w.2 * D2 x (1, 0) (0, 1) +
        (v.2 * w.1 * D2 x (0, 1) (1, 0) + v.2 * w.2 * D2 x (0, 1) (0, 1)) := by
    funext x
    conv_lhs => rw [hv, hw]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    ring
  rw [hexp]
  exact ((contDiffOn_const.mul c11).add (contDiffOn_const.mul c12)).add
    ((contDiffOn_const.mul c21).add (contDiffOn_const.mul c22))

/-- **Graph node BNC-03**: on a region `K`,
if `Ω², r, φ ∈ C²(K)` with `Ω² > 0` satisfy (wave r) `2 ∂_u∂_v r = Λ Ω² r`, (Ray u)
`∂_u(Ω⁻² ∂_u r) = -Ω⁻² r (∂_u φ)²` and (Ray v) `∂_v(Ω⁻² ∂_v r) = -Ω⁻² r (∂_v φ)²`, then
`r ∈ C³(K)`. -/
theorem bnc03_classK_subset_C2 {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} (hK : UniqueDiffOn ℝ K)
    (hint : K ⊆ closure (interior K)) (hΩ : ContDiffOn ℝ 2 Ω2 K) (hr : ContDiffOn ℝ 2 r K)
    (hφ : ContDiffOn ℝ 2 φ K) (hpos : ∀ p ∈ K, 0 < Ω2 p)
    (hwr : ∀ p ∈ K, 2 * partialU K (partialV K r) p = Λ * Ω2 p * r p)
    (hRu : ∀ p ∈ K, partialU K (fun q => (Ω2 q)⁻¹ * partialU K r q) p =
      -((Ω2 p)⁻¹ * r p * partialU K φ p ^ 2))
    (hRv : ∀ p ∈ K, partialV K (fun q => (Ω2 q)⁻¹ * partialV K r q) p =
      -((Ω2 p)⁻¹ * r p * partialV K φ p ^ 2)) :
    ContDiffOn ℝ 3 r K := by
  have hΩinv : ContDiffOn ℝ 2 (fun q => (Ω2 q)⁻¹) K := hΩ.inv (fun q hq => (hpos q hq).ne')
  have hΩ1 : ContDiffOn ℝ 1 Ω2 K := hΩ.of_le (by norm_num)
  have hr1 : ContDiffOn ℝ 1 r K := hr.of_le (by norm_num)
  have pU : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 g K → ContDiffOn ℝ 1 (partialU K g) K :=
    fun hg => contDiffOn_partialU (n := 1) (hg.of_le (by norm_num)) hK
  have pV : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 g K → ContDiffOn ℝ 1 (partialV K g) K :=
    fun hg => contDiffOn_partialV (n := 1) (hg.of_le (by norm_num)) hK
  have dW : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 g K → ∀ p ∈ K, DifferentiableWithinAt ℝ g K p :=
    fun hg p hp => differentiableWithinAt_of_contDiffOn hg (by norm_num) hp
  refine contDiffOn_three_of_second_partials hr hK hint ?_ ?_ ?_
  · -- `∂_u² r = Ω² (-Ω⁻² r (∂_u φ)² - ∂_u(Ω⁻²) ∂_u r)`
    have hG : ContDiffOn ℝ 1 (fun p => Ω2 p * (-((Ω2 p)⁻¹ * r p * partialU K φ p ^ 2) -
        partialU K (fun q => (Ω2 q)⁻¹) p * partialU K r p)) K :=
      hΩ1.mul ((((hΩinv.of_le (by norm_num)).mul hr1).mul ((pU hφ).pow 2)).neg.sub
        ((pU hΩinv).mul (pU hr)))
    refine hG.congr (fun p hp => ?_)
    have e := hRu p hp
    rw [partialU_mul (hK p hp) (dW hΩinv p hp) (differentiableWithinAt_partialU hr hK hp)] at e
    have hne : Ω2 p ≠ 0 := (hpos p hp).ne'
    have e' : (Ω2 p)⁻¹ * partialU K (partialU K r) p = -((Ω2 p)⁻¹ * r p * partialU K φ p ^ 2) -
        partialU K (fun q => (Ω2 q)⁻¹) p * partialU K r p := by linarith
    rw [← e']; field_simp
  · -- `∂_u ∂_v r = Λ Ω² r / 2`
    have hG : ContDiffOn ℝ 1 (fun p => Λ * Ω2 p * r p / 2) K :=
      ((contDiffOn_const.mul hΩ1).mul hr1).div_const 2
    refine hG.congr (fun p hp => ?_)
    have e := hwr p hp
    linarith
  · -- `∂_v² r = Ω² (-Ω⁻² r (∂_v φ)² - ∂_v(Ω⁻²) ∂_v r)`
    have hG : ContDiffOn ℝ 1 (fun p => Ω2 p * (-((Ω2 p)⁻¹ * r p * partialV K φ p ^ 2) -
        partialV K (fun q => (Ω2 q)⁻¹) p * partialV K r p)) K :=
      hΩ1.mul ((((hΩinv.of_le (by norm_num)).mul hr1).mul ((pV hφ).pow 2)).neg.sub
        ((pV hΩinv).mul (pV hr)))
    refine hG.congr (fun p hp => ?_)
    have e := hRv p hp
    rw [partialV_mul (hK p hp) (dW hΩinv p hp) (differentiableWithinAt_partialV hr hK hp)] at e
    have hne : Ω2 p ≠ 0 := (hpos p hp).ne'
    have e' : (Ω2 p)⁻¹ * partialV K (partialV K r) p = -((Ω2 p)⁻¹ * r p * partialV K φ p ^ 2) -
        partialV K (fun q => (Ω2 q)⁻¹) p * partialV K r p := by linarith
    rw [← e']; field_simp

/-- **Graph node BNC-03, consequence** (L.66-67): a `C²` triple (`Ω², r, φ ∈ C²(K)`, `Ω² > 0`)
solving the five double-null equations on a region `K` lies in GT's class `𝒞²`
(`Ω² ∈ C²`, `r ∈ C³`, `φ ∈ C²`), i.e. it is a frozen `IsDoubleNullSolution 2`. -/
theorem bnc03_isDoubleNullSolution_two {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} (hK : UniqueDiffOn ℝ K)
    (hint : K ⊆ closure (interior K)) (hΩ : ContDiffOn ℝ 2 Ω2 K) (hr : ContDiffOn ℝ 2 r K)
    (hφ : ContDiffOn ℝ 2 φ K) (hpos : ∀ p ∈ K, 0 < Ω2 p)
    (heq : ∀ p ∈ K,
      2 * r p * partialU K (partialV K φ) p =
          -(partialU K r p * partialV K φ p) - partialV K r p * partialU K φ p ∧
      2 * partialU K (partialV K r) p = Λ * Ω2 p * r p ∧
      2 * partialU K (partialV K (fun q => Real.log (Ω2 q))) p =
          -2 * partialU K φ p * partialV K φ p + Λ * Ω2 p ∧
      partialU K (fun q => (Ω2 q)⁻¹ * partialU K r q) p = -((Ω2 p)⁻¹ * r p * partialU K φ p ^ 2) ∧
      partialV K (fun q => (Ω2 q)⁻¹ * partialV K r q) p = -((Ω2 p)⁻¹ * r p * partialV K φ p ^ 2)) :
    IsDoubleNullSolution 2 Λ K Ω2 r φ := by
  have h3 := bnc03_classK_subset_C2 hK hint hΩ hr hφ hpos (fun p hp => (heq p hp).2.1)
    (fun p hp => (heq p hp).2.2.2.1) (fun p hp => (heq p hp).2.2.2.2)
  exact ⟨le_rfl, hK, by exact_mod_cast hΩ, by exact_mod_cast h3, by exact_mod_cast hφ, hpos, heq⟩

end Model2
end CriticalCollapse
