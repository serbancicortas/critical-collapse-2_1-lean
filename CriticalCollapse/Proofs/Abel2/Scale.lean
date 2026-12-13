module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.CenterLine
public import CriticalCollapse.Proofs.DoubleNull.Reparam
public import CriticalCollapse.Proofs.Model2.Displays

@[expose] public section

/-!
# Exact scaling symmetry of the double-null system (graph node R1F-SCALE)

Source:.
-/

namespace CriticalCollapse
namespace Abel2

open Set DoubleNull Model2

/-- The rescaled domain `D_λ := {p̄ : (λ ū, λ v̄) ∈ D}` on which the rescaled fields of
 (`Ω²_λ(ū,v̄) := Ω²(λū,λv̄)`, …) are defined. -/
def scaleDom (lam : ℝ) (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (lam * p.1, lam * p.2)) ⁻¹' D

lemma scaleDom_eq_image {lam : ℝ} (hl : 0 < lam) (D : Set (ℝ × ℝ)) :
    scaleDom lam D = (fun q : ℝ × ℝ => (lam⁻¹ * q.1, lam⁻¹ * q.2)) '' D := by
  ext p
  simp only [scaleDom, mem_preimage, mem_image]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    ext <;> simp [hl.ne']
  · rintro ⟨q, hq, rfl⟩
    convert hq using 1
    ext <;> simp [hl.ne']

lemma isIncrDiffeoOn_scale (m : ℕ) {lam : ℝ} (hl : 0 < lam) :
    IsIncrDiffeoOn m (fun x => lam⁻¹ * x) (fun x => lam * x) univ univ where
  ordConnected := ordConnected_univ
  ordConnected' := ordConnected_univ
  nontrivial := nontrivial_univ
  mapsTo := mapsTo_univ _ _
  mapsTo_inv := mapsTo_univ _ _
  leftInvOn := fun x _ => by field_simp
  rightInvOn := fun x _ => by field_simp
  contDiffOn := (contDiff_const.mul contDiff_id).contDiffOn
  contDiffOn_inv := (contDiff_const.mul contDiff_id).contDiffOn
  strictMonoOn := fun a _ b _ h => mul_lt_mul_of_pos_left h (inv_pos.2 hl)

/-- Step 1 (null reparametrisation `(u,v) = (λū, λv̄)`, via GT-32): the fields
`(λ² Ω²(λ·), r(λ·), φ(λ·))` solve the system with the same `Λ` on `D_λ`. -/
lemma isDoubleNullSolution_scale_reparam {k : ℕ} {Λ lam : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hl : 0 < lam) (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) :
    IsDoubleNullSolution k Λ (scaleDom lam D)
      (fun p => lam ^ 2 * Ω2 (lam * p.1, lam * p.2))
      (fun p => r (lam * p.1, lam * p.2)) (fun p => φ (lam * p.1, lam * p.2)) := by
  have R : IsNullReparam (k + 1) (fun x => lam⁻¹ * x) (fun x => lam * x)
      (fun x => lam⁻¹ * x) (fun x => lam * x) univ univ univ univ D (scaleDom lam D) :=
    { hf := isIncrDiffeoOn_scale _ hl
      hg := isIncrDiffeoOn_scale _ hl
      sub := by simp
      image := scaleDom_eq_image hl D }
  have hne : lam ≠ 0 := hl.ne'
  refine isDoubleNullSolution_of_reparam R (fun q _ => ?_) (fun q _ => ?_) (fun q _ => ?_) hsol
  · simp only; congr 1; field_simp
  · simp only; congr 1; field_simp
  · have hd : ∀ x : ℝ, derivWithin (fun x => lam⁻¹ * x) univ x = lam⁻¹ := by
      intro x
      rw [derivWithin_univ]
      simp
    simp only [hd]
    have : (lam * (lam⁻¹ * q.1), lam * (lam⁻¹ * q.2)) = q := by
      ext <;> field_simp
    rw [this]
    field_simp

lemma partialU_affine {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p) (a b : ℝ) :
    partialU D (fun q => a * f q + b) p = a * partialU D f p := by
  rw [partialU_eq_of_hasFDerivWithinAt ((hf.hasFDerivWithinAt.const_mul a).add_const b) hD]
  simp [partialU]

lemma partialV_affine {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p) (a b : ℝ) :
    partialV D (fun q => a * f q + b) p = a * partialV D f p := by
  rw [partialV_eq_of_hasFDerivWithinAt ((hf.hasFDerivWithinAt.const_mul a).add_const b) hD]
  simp [partialV]

/-- Step 2 (constant rescaling of the fields): `(μ⁻² Ω², μ⁻¹ r, φ + b)` solves the system with
`μ² Λ` on the same domain. -/
lemma isDoubleNullSolution_const_scale {k : ℕ} {Λ mu b : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hmu : 0 < mu) (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) :
    IsDoubleNullSolution k (mu ^ 2 * Λ) D (fun p => (mu ^ 2)⁻¹ * Ω2 p)
      (fun p => mu⁻¹ * r p) (fun p => φ p + b) := by
  obtain ⟨hk, hU, hΩc, hrc, hφc, hΩpos, heq⟩ := hsol
  have hne : mu ≠ 0 := hmu.ne'
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  have hrc2 : ContDiffOn ℝ 2 r D := hrc.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1))
  have hφc2 : ContDiffOn ℝ 2 φ D := hφc.of_le hk2
  have hΩc2 : ContDiffOn ℝ 2 Ω2 D := hΩc.of_le hk2
  have hΩ0 : ∀ q ∈ D, Ω2 q ≠ 0 := fun q hq => (hΩpos q hq).ne'
  have dif : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 g D → ∀ q ∈ D, DifferentiableWithinAt ℝ g D q :=
    fun hg q hq => (hg.differentiableOn (by norm_num)) q hq
  have hrU : ContDiffOn ℝ 1 (partialU D r) D := contDiffOn_partialU (n := 1) hrc2 hU
  have hrV : ContDiffOn ℝ 1 (partialV D r) D := contDiffOn_partialV (n := 1) hrc2 hU
  have hφV : ContDiffOn ℝ 1 (partialV D φ) D := contDiffOn_partialV (n := 1) hφc2 hU
  have hLc : ContDiffOn ℝ 2 (fun q => Real.log (Ω2 q)) D := hΩc2.log hΩ0
  have hLV : ContDiffOn ℝ 1 (partialV D (fun q => Real.log (Ω2 q))) D :=
    contDiffOn_partialV (n := 1) hLc hU
  have hIc : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹) D := (hΩc2.inv hΩ0).of_le (by norm_num)
  have dif1 : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 g D → ∀ q ∈ D, DifferentiableWithinAt ℝ g D q :=
    fun hg q hq => (hg.differentiableOn (by norm_num)) q hq
  -- first partials of the new fields
  have rU : ∀ q ∈ D, partialU D (fun p => mu⁻¹ * r p) q = mu⁻¹ * partialU D r q := by
    intro q hq
    simpa using partialU_affine (hU q hq) (dif hrc2 q hq) mu⁻¹ 0
  have rV : ∀ q ∈ D, partialV D (fun p => mu⁻¹ * r p) q = mu⁻¹ * partialV D r q := by
    intro q hq
    simpa using partialV_affine (hU q hq) (dif hrc2 q hq) mu⁻¹ 0
  have φU : ∀ q ∈ D, partialU D (fun p => φ p + b) q = partialU D φ q := by
    intro q hq
    simpa using partialU_affine (hU q hq) (dif hφc2 q hq) 1 b
  have φV : ∀ q ∈ D, partialV D (fun p => φ p + b) q = partialV D φ q := by
    intro q hq
    simpa using partialV_affine (hU q hq) (dif hφc2 q hq) 1 b
  refine ⟨hk, hU, contDiffOn_const.mul hΩc, contDiffOn_const.mul hrc, hφc.add contDiffOn_const,
    fun p hp => mul_pos (by positivity) (hΩpos p hp), fun p hp => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := heq p hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [partialU_congr (fun q hq => φV q hq) hp, rU p hp, rV p hp, φU p hp, φV p hp]
    have := e1
    calc 2 * (mu⁻¹ * r p) * partialU D (partialV D φ) p
        = mu⁻¹ * (2 * r p * partialU D (partialV D φ) p) := by ring
      _ = _ := by rw [this]; ring
  · rw [partialU_congr (fun q hq => rV q hq) hp]
    rw [show partialU D (fun q => mu⁻¹ * partialV D r q) p = mu⁻¹ * partialU D (partialV D r) p by
      simpa using partialU_affine (hU p hp) (dif1 hrV p hp) mu⁻¹ 0]
    rw [show (2 : ℝ) * (mu⁻¹ * partialU D (partialV D r) p) =
      mu⁻¹ * (2 * partialU D (partialV D r) p) by ring, e2]
    field_simp
  · have hlog : EqOn (fun q => Real.log ((mu ^ 2)⁻¹ * Ω2 q))
        (fun q => 1 * Real.log (Ω2 q) + (-Real.log (mu ^ 2))) D := by
      intro q hq
      simp only
      rw [Real.log_mul (by positivity) (hΩ0 q hq), Real.log_inv]
      ring
    have hV : EqOn (partialV D (fun q => Real.log ((mu ^ 2)⁻¹ * Ω2 q)))
        (partialV D (fun q => Real.log (Ω2 q))) D := by
      intro q hq
      rw [partialV_congr hlog hq]
      rw [partialV_affine (hU q hq) (dif hLc q hq) 1 _, one_mul]
    rw [partialU_congr hV hp, φU p hp, φV p hp, e3]
    field_simp
  · have hH : EqOn (fun q => ((mu ^ 2)⁻¹ * Ω2 q)⁻¹ * partialU D (fun p => mu⁻¹ * r p) q)
        (fun q => mu * ((Ω2 q)⁻¹ * partialU D r q) + 0) D := by
      intro q hq
      simp only
      rw [rU q hq, show ((mu ^ 2)⁻¹ * Ω2 q)⁻¹ = mu * mu * (Ω2 q)⁻¹ by rw [mul_inv, inv_inv]; ring,
        add_zero]
      field_simp
    rw [partialU_congr hH hp, partialU_affine (f := fun q => (Ω2 q)⁻¹ * partialU D r q)
      (hU p hp) ((dif1 hIc p hp).mul
      (dif1 hrU p hp)) mu 0, e4, φU p hp]
    field_simp
  · have hH : EqOn (fun q => ((mu ^ 2)⁻¹ * Ω2 q)⁻¹ * partialV D (fun p => mu⁻¹ * r p) q)
        (fun q => mu * ((Ω2 q)⁻¹ * partialV D r q) + 0) D := by
      intro q hq
      simp only
      rw [rV q hq, show ((mu ^ 2)⁻¹ * Ω2 q)⁻¹ = mu * mu * (Ω2 q)⁻¹ by rw [mul_inv, inv_inv]; ring,
        add_zero]
      field_simp
    rw [partialV_congr hH hp, partialV_affine (f := fun q => (Ω2 q)⁻¹ * partialV D r q)
      (hU p hp) ((dif1 hIc p hp).mul
      (dif1 hrV p hp)) mu 0, e5, φV p hp]
    field_simp


/-- The rescaled fields of:
`Ω²_λ(p̄) = Ω²(λp̄)`. -/
def scaleΩ (lam : ℝ) (Ω2 : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => Ω2 (lam * p.1, lam * p.2)

/-- `r_λ(p̄) = λ⁻¹ r(λp̄)`. -/
noncomputable def scaleR (lam : ℝ) (r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => lam⁻¹ * r (lam * p.1, lam * p.2)

/-- `φ_λ(p̄) = φ(λp̄) + c log λ`. -/
noncomputable def scaleΦ (lam c : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => φ (lam * p.1, lam * p.2) + c * Real.log lam

/-- Graph node R1F-SCALE, solution clause: if `(Ω², r, φ)` is a
`C^k` solution of the system L.765–770 on `D` with constant `Λ` and `λ > 0`, then
`(Ω²(λ·), λ⁻¹ r(λ·), φ(λ·) + c log λ)` is a `C^k` solution on `D_λ = {p̄ : λp̄ ∈ D}` with
constant `λ² Λ`. -/
theorem r1fScale_isDoubleNullSolution {k : ℕ} {Λ lam : ℝ} (c : ℝ) {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hl : 0 < lam) :
    IsDoubleNullSolution k (lam ^ 2 * Λ) (scaleDom lam D) (scaleΩ lam Ω2) (scaleR lam r)
      (scaleΦ lam c φ) := by
  have h := isDoubleNullSolution_const_scale (b := c * Real.log lam) hl
    (isDoubleNullSolution_scale_reparam hl hsol)
  have hΩ : (fun p : ℝ × ℝ => (lam ^ 2)⁻¹ * (lam ^ 2 * Ω2 (lam * p.1, lam * p.2))) =
      scaleΩ lam Ω2 := by
    funext p
    simp only [scaleΩ]
    field_simp
  rw [hΩ] at h
  exact h

/-- The linear map `p ↦ λ p`. -/
def scaleCLM (lam : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ := lam • ContinuousLinearMap.id ℝ (ℝ × ℝ)

lemma scaleCLM_apply (lam : ℝ) (p : ℝ × ℝ) : scaleCLM lam p = (lam * p.1, lam * p.2) := by
  simp only [scaleCLM, smul_apply, ContinuousLinearMap.id_apply]
  ext <;> simp

lemma preimage_scaleCLM (lam : ℝ) (D : Set (ℝ × ℝ)) : scaleCLM lam ⁻¹' D = scaleDom lam D := by
  ext p
  simp [scaleDom, scaleCLM_apply]

lemma comp_scaleCLM (lam : ℝ) (f : ℝ × ℝ → ℝ) :
    f ∘ scaleCLM lam = fun p => f (lam * p.1, lam * p.2) := by
  funext p
  simp [scaleCLM_apply]

lemma partial_scale {lam : ℝ} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableWithinAt ℝ f D (lam * p.1, lam * p.2))
    (hD : UniqueDiffWithinAt ℝ (scaleDom lam D) p) :
    partialU (scaleDom lam D) (fun q => f (lam * q.1, lam * q.2)) p =
        lam * partialU D f (lam * p.1, lam * p.2) ∧
      partialV (scaleDom lam D) (fun q => f (lam * q.1, lam * q.2)) p =
        lam * partialV D f (lam * p.1, lam * p.2) := by
  have hL : HasFDerivWithinAt (scaleCLM lam) (scaleCLM lam) (scaleDom lam D) p :=
    (scaleCLM lam).hasFDerivWithinAt
  have hf' : HasFDerivWithinAt f (fderivWithin ℝ f D (scaleCLM lam p)) D (scaleCLM lam p) := by
    rw [scaleCLM_apply]; exact hf.hasFDerivWithinAt
  have hc := hf'.comp p hL (fun q hq => by simpa [← preimage_scaleCLM] using hq)
  rw [comp_scaleCLM] at hc
  refine ⟨?_, ?_⟩
  · rw [partialU_eq_of_hasFDerivWithinAt hc hD]
    simp only [ContinuousLinearMap.comp_apply, scaleCLM_apply, partialU, mul_one, mul_zero]
    rw [show ((lam : ℝ), (0 : ℝ)) = lam • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul]
  · rw [partialV_eq_of_hasFDerivWithinAt hc hD]
    simp only [ContinuousLinearMap.comp_apply, scaleCLM_apply, partialV, mul_one, mul_zero]
    rw [show ((0 : ℝ), (lam : ℝ)) = lam • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul]


/-- The self-similar centre data `F(t) = −c log(−t)` (arXiv v1 L.973). -/
noncomputable def selfSimilarData (c : ℝ) : ℝ → ℝ := fun t => -c * Real.log (-t)

lemma selfSimilarData_c_eq_zero {c : ℝ} (h : ContinuousAt (selfSimilarData c) 0) : c = 0 := by
  by_contra hc
  have h1 : ContinuousAt (fun t => selfSimilarData c (-t) / (-c)) 0 := by
    have : ContinuousAt (fun t : ℝ => -t) 0 := continuousAt_neg
    have h2 : ContinuousAt (selfSimilarData c) ((fun t : ℝ => -t) 0) := by simpa using h
    exact (h2.comp this).div_const _
  have h3 : (fun t => selfSimilarData c (-t) / (-c)) = Real.log := by
    funext t
    simp only [selfSimilarData, neg_neg]
    field_simp
  rw [h3] at h1
  exact (Real.continuousAt_log_iff.1 h1) rfl

lemma hasDerivAt_selfSimilarData (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (selfSimilarData c) (-c * t⁻¹) t := by
  have h := ((Real.hasDerivAt_log (neg_ne_zero.2 ht)).comp t (hasDerivAt_neg t)).const_mul (-c)
  convert h using 1
  · funext y; simp [selfSimilarData]
  · field_simp

lemma contDiffAt_selfSimilarData (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (selfSimilarData c) t :=
  contDiffAt_const.mul ((Real.contDiffAt_log.2 (neg_ne_zero.2 ht)).comp t contDiffAt_id.neg)

lemma mem_scaleDom {lam : ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ scaleDom lam D ↔ (lam * p.1, lam * p.2) ∈ D := Iff.rfl

/-- Graph node R1F-SCALE, gauge clause: for a solution, the
scaling preserves the centre-normalised gauge (`Γ = {u = v}`, `∂_v r_λ = 1/2` on `Γ`). -/
theorem r1fScale_centreNormalised {k : ℕ} {Λ lam : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hl : 0 < lam)
    (hN : IsCenterNormalized D r) : IsCenterNormalized (scaleDom lam D) (scaleR lam r) := by
  have hne : lam ≠ 0 := hl.ne'
  have hU' := (r1fScale_isDoubleNullSolution 0 hsol hl).2.1
  obtain ⟨hk, hU, -, hrc, -, -, -⟩ := hsol
  refine ⟨?_, fun u hu => ?_⟩
  · ext p
    have h := Set.ext_iff.1 hN.1 (lam * p.1, lam * p.2)
    simp only [mem_ofPred_eq, mem_inter_iff, centerLine] at h ⊢
    rw [mem_scaleDom, scaleR, mul_eq_zero, inv_eq_zero, or_iff_right hne, h]
    simp only [mul_right_inj' hne]
  · have hrd : DifferentiableWithinAt ℝ r D (lam * u, lam * u) :=
      (hrc.differentiableOn (by norm_num)) _ hu
    have hr : DifferentiableWithinAt ℝ (fun x => lam⁻¹ * r x + 0) D (lam * u, lam * u) :=
      (hrd.const_mul _).add_const _
    have h := (partial_scale hr (hU' _ hu)).2
    rw [partialV_affine (hU _ hu) hrd, hN.2 _ hu] at h
    rw [show scaleR lam r = fun q => lam⁻¹ * r (lam * q.1, lam * q.2) + 0 by
      funext q; simp [scaleR], h]
    field_simp


/-- Graph node R1F-SCALE, centre-data clause: for a solution with
data at the centre `F(t) = −c log(−t)` (arXiv v1 L.973, with `Ω² = 1`, `∂Ω² = 0` on `Γ`), the
rescaled solution `(Ω²_λ, r_λ, φ_λ)` has the same data at the centre. -/
theorem r1fScale_centreData {k : ℕ} {Λ lam : ℝ} (c : ℝ) {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hl : 0 < lam)
    (hC : HasCenterData D Ω2 φ (selfSimilarData c)) :
    HasCenterData (scaleDom lam D) (scaleΩ lam Ω2) (scaleΦ lam c φ) (selfSimilarData c) := by
  have hne : lam ≠ 0 := hl.ne'
  have hU' := (r1fScale_isDoubleNullSolution c hsol hl).2.1
  obtain ⟨hk, hU, hΩc, -, hφc, -, -⟩ := hsol
  have hk1 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  intro u hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hC _ hu
  have hφd : DifferentiableWithinAt ℝ φ D (lam * u, lam * u) :=
    ((hφc.differentiableOn hk1) _ hu)
  have hφd' : DifferentiableWithinAt ℝ (fun x => 1 * φ x + c * Real.log lam) D
      (lam * u, lam * u) := (hφd.const_mul _).add_const _
  have hΩd : DifferentiableWithinAt ℝ Ω2 D (lam * u, lam * u) :=
    ((hΩc.differentiableOn hk1) _ hu)
  have hφs := partial_scale hφd' (hU' _ hu)
  have hΩs := partial_scale hΩd (hU' _ hu)
  rw [partialU_affine (hU _ hu) hφd, h3] at hφs
  rw [partialV_affine (hU _ hu) hφd, h4] at hφs
  rw [h6] at hΩs
  rw [h7] at hΩs
  have eΦ : scaleΦ lam c φ = fun q => 1 * φ (lam * q.1, lam * q.2) + c * Real.log lam := by
    funext q; simp [scaleΦ]
  rw [eΦ, hφs.1, hφs.2, show scaleΩ lam Ω2 = fun q => Ω2 (lam * q.1, lam * q.2) from rfl,
    hΩs.1, hΩs.2]
  simp only [one_mul, mul_zero]
  rw [h5]
  by_cases hu0 : u = 0
  · subst hu0
    simp only [mul_zero] at h1 h2 ⊢
    have hc : c = 0 := selfSimilarData_c_eq_zero h1.continuousAt
    subst hc
    have hF : selfSimilarData 0 = fun _ => 0 := by funext t; simp [selfSimilarData]
    refine ⟨h1, ?_, ?_, ?_, trivial, trivial, trivial⟩
    · rw [h2]; simp [hF]
    · simp [hF]
    · simp [hF]
  · have hw : lam * u ≠ 0 := mul_ne_zero hne hu0
    have hdw := (hasDerivAt_selfSimilarData c hw).deriv
    have hdu := (hasDerivAt_selfSimilarData c hu0).deriv
    refine ⟨contDiffAt_selfSimilarData c hu0, ?_, ?_, ?_, rfl, trivial, trivial⟩
    · rw [h2]
      simp only [selfSimilarData]
      rw [show -(lam * u) = lam * -u by ring, Real.log_mul hne (neg_ne_zero.2 hu0)]
      ring
    · rw [hdw, hdu]; field_simp
    · rw [hdw, hdu]; field_simp


lemma iteratedFDerivWithin_scale {lam : ℝ} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f D) (hD : UniqueDiffOn ℝ D) (hD' : UniqueDiffOn ℝ (scaleDom lam D))
    {p : ℝ × ℝ} (hp : p ∈ scaleDom lam D) {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n)
    (v : Fin i → ℝ × ℝ) :
    iteratedFDerivWithin ℝ i (fun q => f (lam * q.1, lam * q.2)) (scaleDom lam D) p v =
      lam ^ i * iteratedFDerivWithin ℝ i f D (lam * p.1, lam * p.2) v := by
  have h := (scaleCLM lam).iteratedFDerivWithin_comp_right hf hD
    (by rwa [preimage_scaleCLM]) (x := p) (by rwa [scaleCLM_apply]) hi
  rw [preimage_scaleCLM, comp_scaleCLM] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, scaleCLM_apply]
  have hv : (fun j => scaleCLM lam (v j)) = fun j => (fun _ => lam) j • v j := by
    funext j; simp [scaleCLM]
  rw [hv, ContinuousMultilinearMap.map_smul_univ]
  simp

/-- Graph node R1F-SCALE, derivative clause: for `|β| = i ≥ 1`,
`∂^β φ(λp̄) = λ^{-i} ∂^β φ_λ(p̄)` (for `i ≤ k`) and `∂^β r(λp̄) = λ^{1-i} ∂^β r_λ(p̄)`
(for `i ≤ k+1`); `∂^β` is encoded as the `i`-th derivative within the domain applied to any
`i` directions (coordinate directions give the multi-index partials). -/
theorem r1fScale_derivScaling {k : ℕ} {Λ lam : ℝ} (c : ℝ) {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hl : 0 < lam)
    {i : ℕ} (hi1 : 1 ≤ i) {p : ℝ × ℝ} (hp : p ∈ scaleDom lam D) (v : Fin i → ℝ × ℝ) :
    (i ≤ k → iteratedFDerivWithin ℝ i φ D (lam * p.1, lam * p.2) v =
        (lam ^ i)⁻¹ * iteratedFDerivWithin ℝ i (scaleΦ lam c φ) (scaleDom lam D) p v) ∧
    (i ≤ k + 1 → iteratedFDerivWithin ℝ i r D (lam * p.1, lam * p.2) v =
        lam * (lam ^ i)⁻¹ * iteratedFDerivWithin ℝ i (scaleR lam r) (scaleDom lam D) p v) := by
  have hne : lam ≠ 0 := hl.ne'
  have hU' := (r1fScale_isDoubleNullSolution c hsol hl).2.1
  obtain ⟨hk, hU, -, hrc, hφc, -, -⟩ := hsol
  have hpD : (lam * p.1, lam * p.2) ∈ D := hp
  have hi0 : i ≠ 0 := by omega
  refine ⟨fun hik => ?_, fun hik => ?_⟩
  · have hf : ContDiffOn ℝ k (fun q => φ q + c * Real.log lam) D := hφc.add contDiffOn_const
    have h := iteratedFDerivWithin_scale hf hU hU' hp (by exact_mod_cast hik) v
    have e : (fun q : ℝ × ℝ => φ (lam * q.1, lam * q.2) + c * Real.log lam) = scaleΦ lam c φ :=
      rfl
    rw [e] at h
    rw [h, fun_iteratedFDerivWithin_add_apply ((hφc.of_le (by exact_mod_cast hik)) _ hpD)
      contDiffWithinAt_const hU hpD, iteratedFDerivWithin_const_of_ne hi0]
    simp only [Pi.zero_apply, add_zero]
    field_simp
  · have hf : ContDiffOn ℝ (k + 1 : ℕ) (fun q => lam⁻¹ * r q) D := contDiffOn_const.mul hrc
    have h := iteratedFDerivWithin_scale hf hU hU' hp (by exact_mod_cast hik) v
    have e : (fun q : ℝ × ℝ => lam⁻¹ * r (lam * q.1, lam * q.2)) = scaleR lam r := rfl
    rw [e] at h
    have hs : (fun q => lam⁻¹ * r q) = lam⁻¹ • r := by funext q; simp
    rw [h, hs, iteratedFDerivWithin_const_smul_apply ((hrc.of_le (by exact_mod_cast hik)) _ hpD)
      hU hpD]
    simp only [smul_apply, smul_eq_mul]
    field_simp

/-- Graph node R1F-SCALE, bundled: for a `C^k` solution
`(Ω², r, φ)` of L.765–770 on `D` with `Λ` and `λ > 0`, the rescaled triple
`(Ω²(λ·), λ⁻¹ r(λ·), φ(λ·) + c log λ)` solves L.765–770 on `D_λ` with `λ²Λ`; it preserves the
centre-normalised gauge and the centre data `F(t) = −c log(−t)`; and derivatives of order
`i ≥ 1` scale as `λ^{-i}` (φ) and `λ^{1-i}` (r). -/
theorem r1fScale {k : ℕ} {Λ lam : ℝ} (c : ℝ) {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hl : 0 < lam) :
    IsDoubleNullSolution k (lam ^ 2 * Λ) (scaleDom lam D) (scaleΩ lam Ω2) (scaleR lam r)
      (scaleΦ lam c φ) ∧
    (IsCenterNormalized D r → IsCenterNormalized (scaleDom lam D) (scaleR lam r)) ∧
    (HasCenterData D Ω2 φ (selfSimilarData c) →
      HasCenterData (scaleDom lam D) (scaleΩ lam Ω2) (scaleΦ lam c φ) (selfSimilarData c)) ∧
    (∀ i : ℕ, 1 ≤ i → ∀ p ∈ scaleDom lam D, ∀ v : Fin i → ℝ × ℝ,
      (i ≤ k → iteratedFDerivWithin ℝ i φ D (lam * p.1, lam * p.2) v =
        (lam ^ i)⁻¹ * iteratedFDerivWithin ℝ i (scaleΦ lam c φ) (scaleDom lam D) p v) ∧
      (i ≤ k + 1 → iteratedFDerivWithin ℝ i r D (lam * p.1, lam * p.2) v =
        lam * (lam ^ i)⁻¹ * iteratedFDerivWithin ℝ i (scaleR lam r) (scaleDom lam D) p v)) :=
  ⟨r1fScale_isDoubleNullSolution c hsol hl, r1fScale_centreNormalised hsol hl,
    r1fScale_centreData c hsol hl,
    fun _ hi1 _ hp v => r1fScale_derivScaling c hsol hl hi1 hp v⟩

end Abel2
end CriticalCollapse
