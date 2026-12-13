module

public import CriticalCollapse.Proofs.Inv216.Defs
public import CriticalCollapse.Proofs.GtCore148.CentreObjects

/-!
# GT-CT-MAIN#invariance (A0): jets of the cone radius `ϱ_F(v) = r_F(0,v)`

In the centre-normalised `(ρ,t)` chart the initial cone `u = 0` is the diagonal
`(ρ,t) = (v/2,v/2)`, so `ϱ_F(v) = r_F(v/2,v/2)` and `d/dv = ½(∂_ρ + ∂_t)`
.
-/

@[expose] public section
namespace CriticalCollapse.Inv216
open Set GtCt14 Loc4 Loc4b S0R

theorem cone_mem {δ v : ℝ} (hv : v ∈ Icc 0 δ) : ((v / 2, v / 2) : ℝ × ℝ) ∈ deltaJ 0 δ :=
  ⟨by linarith [hv.1], by linarith [hv.2], by simp, by linarith [hv.2]⟩

/-- Chain rule along the cone: `d/dv g(v/2,v/2) = ½(∂_ρ g + ∂_t g)(v/2,v/2)` (within `[0,δ]`). -/
theorem cone_hasDerivWithinAt {δ : ℝ} {g : ℝ × ℝ → ℝ} (hg : DifferentiableOn ℝ g (deltaJ 0 δ))
    {v : ℝ} (hv : v ∈ Icc 0 δ) :
    HasDerivWithinAt (fun v : ℝ => g (v / 2, v / 2))
      (1 / 2 * (partialU (deltaJ 0 δ) g (v / 2, v / 2) + partialV (deltaJ 0 δ) g (v / 2, v / 2)))
      (Icc 0 δ) v := by
  have hp := cone_mem hv
  have hmaps : MapsTo (fun v : ℝ => ((v / 2, v / 2) : ℝ × ℝ)) (Icc 0 δ) (deltaJ 0 δ) :=
    fun v hv => cone_mem hv
  have hf : HasDerivWithinAt (fun v : ℝ => ((v / 2, v / 2) : ℝ × ℝ))
      (((1 : ℝ) / 2, (1 : ℝ) / 2)) (Icc 0 δ) v := by
    have h1 : HasDerivAt (fun v : ℝ => v / 2) (1 / 2) v := by
      simpa using (hasDerivAt_id v).div_const 2
    exact (h1.prodMk h1).hasDerivWithinAt
  have h := (hg _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt v hf hmaps
  refine HasDerivWithinAt.congr_deriv h ?_
  have hdecomp : (((1 : ℝ) / 2, (1 : ℝ) / 2) : ℝ × ℝ) =
      (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  simp only [partialU, partialV]
  rw [hdecomp, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- `½(∂_ρ + ∂_t)`, the derivative along the cone. -/
noncomputable def half (D : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => 1 / 2 * (pd D true g p + pd D false g p)

theorem derivWithin_cone {δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (deltaJ 0 δ)) :
    EqOn (derivWithin (fun v : ℝ => g (v / 2, v / 2)) (Icc 0 δ))
      (fun v => half (deltaJ 0 δ) g (v / 2, v / 2)) (Icc 0 δ) := by
  intro v hv
  have h := (cone_hasDerivWithinAt hg hv).derivWithin ((uniqueDiffOn_Icc hδ) v hv)
  simpa [half, pd] using h

theorem half_contDiffOn {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ (n + 1 : ℕ) g (deltaJ 0 δ)) :
    ContDiffOn ℝ n (half (deltaJ 0 δ) g) (deltaJ 0 δ) := by
  have hu := uniqueDiffOn_deltaJ 0 hδ
  exact contDiffOn_const.mul ((pd_contDiffOn hu hg true).add (pd_contDiffOn hu hg false))

theorem iteratedDerivWithin_cone {δ : ℝ} (hδ : 0 < δ) :
    ∀ (k : ℕ) {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ k g (deltaJ 0 δ) →
      EqOn (iteratedDerivWithin k (fun v : ℝ => g (v / 2, v / 2)) (Icc 0 δ))
        (fun v => ((half (deltaJ 0 δ))^[k] g) (v / 2, v / 2)) (Icc 0 δ)
  | 0, g, _ => by intro v hv; simp
  | k + 1, g, hg => by
      intro v hv
      rw [iteratedDerivWithin_succ']
      have hg1 : DifferentiableOn ℝ g (deltaJ 0 δ) := hg.differentiableOn (by simp)
      have e1 := derivWithin_cone hδ hg1
      have h2 := iteratedDerivWithin_congr (n := k) e1 hv
      rw [h2]
      have ih := iteratedDerivWithin_cone hδ k (half_contDiffOn hδ hg)
      rw [ih hv, Function.iterate_succ_apply]

theorem pd_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) (d : Bool) {p : ℝ × ℝ}
    (hp : p ∈ D) : pd D d f p = pd D d g p := by
  cases d
  · exact Calc.partialV_congr h hp
  · exact Calc.partialU_congr h hp

theorem pd_half {δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (deltaJ 0 δ))
    (d : Bool) {p : ℝ × ℝ} (hp : p ∈ deltaJ 0 δ) :
    pd (deltaJ 0 δ) d (half (deltaJ 0 δ) g) p =
      1 / 2 * (pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) true g) p +
        pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) false g) p) := by
  have hu := uniqueDiffOn_deltaJ 0 hδ
  have h1 : DifferentiableOn ℝ (pd (deltaJ 0 δ) true g) (deltaJ 0 δ) :=
    (pd_contDiffOn hu hg true).differentiableOn (by norm_num)
  have h2 : DifferentiableOn ℝ (pd (deltaJ 0 δ) false g) (deltaJ 0 δ) :=
    (pd_contDiffOn hu hg false).differentiableOn (by norm_num)
  have hs : DifferentiableOn ℝ (fun q => pd (deltaJ 0 δ) true g q + pd (deltaJ 0 δ) false g q)
      (deltaJ 0 δ) := h1.add h2
  have e1 := pd_const_mul hu hs (1 / 2) d hp
  have e2 := pd_add hu h1 h2 d hp
  unfold half
  rw [e1]
  dsimp only
  rw [e2]

theorem pd_pd_half {δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (deltaJ 0 δ))
    (d e : Bool) {p : ℝ × ℝ} (hp : p ∈ deltaJ 0 δ) :
    pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) e (half (deltaJ 0 δ) g)) p =
      1 / 2 * (pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) e (pd (deltaJ 0 δ) true g)) p +
        pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) e (pd (deltaJ 0 δ) false g)) p) := by
  have hu := uniqueDiffOn_deltaJ 0 hδ
  have hg2 : ContDiffOn ℝ 2 g (deltaJ 0 δ) := hg.of_le (by norm_num)
  have h1 : DifferentiableOn ℝ (pd (deltaJ 0 δ) e (pd (deltaJ 0 δ) true g)) (deltaJ 0 δ) :=
    (pd_contDiffOn hu (pd_contDiffOn hu hg true) e).differentiableOn (by norm_num)
  have h2 : DifferentiableOn ℝ (pd (deltaJ 0 δ) e (pd (deltaJ 0 δ) false g)) (deltaJ 0 δ) :=
    (pd_contDiffOn hu (pd_contDiffOn hu hg false) e).differentiableOn (by norm_num)
  have hs : DifferentiableOn ℝ (fun q => pd (deltaJ 0 δ) e (pd (deltaJ 0 δ) true g) q +
      pd (deltaJ 0 δ) e (pd (deltaJ 0 δ) false g) q) (deltaJ 0 δ) := h1.add h2
  have hEq : EqOn (pd (deltaJ 0 δ) e (half (deltaJ 0 δ) g))
      (fun q => 1 / 2 * (pd (deltaJ 0 δ) e (pd (deltaJ 0 δ) true g) q +
        pd (deltaJ 0 δ) e (pd (deltaJ 0 δ) false g) q)) (deltaJ 0 δ) :=
    fun q hq => pd_half hδ hg2 e hq
  rw [pd_congr hEq d hp, pd_const_mul hu hs (1 / 2) d hp]
  dsimp only
  rw [pd_add hu h1 h2 d hp]

/-- Sharp first-order flatness on the ball ( integrated twice):
`|∂r − ∂ρ| ≤ Mρ²/2`, from `|∂²r| ≤ Mρ` and the Γ-conditions. -/
theorem ball_radius_pd_sub2 {Λ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ 0 δ F M) (d : Bool) {p : ℝ × ℝ} (hp : p ∈ deltaJ 0 δ) :
    |pd (deltaJ 0 δ) d X.1 p - (if d then 1 else 0)| ≤ M * p.1 ^ 2 / 2 := by
  set D := deltaJ 0 δ with hD
  have hu := uniqueDiffOn_deltaJ 0 hδ
  have hc : ContDiffOn ℝ 2 (pd D d X.1) D := pd_contDiffOn hu hX.1.1 d
  have hM := ball_M_nonneg hδ hX
  have hf1 : ContDiffOn ℝ 1 (fun q => pd D d X.1 q - (if d then 1 else 0)) D :=
    (hc.sub contDiffOn_const).of_le (by norm_num)
  have h0 : ∀ t, ((0 : ℝ), t) ∈ D →
      (fun q => pd D d X.1 q - (if d then (1 : ℝ) else 0)) (0, t) = 0 := by
    intro t ht
    cases d
    · have h := centre_tangent_zero hδ (hX.1.1.differentiableOn (by norm_num))
        (fun s hs => (hX.2.1 s hs).1) ht
      change partialV D X.1 (0, t) - 0 = 0
      exact sub_eq_zero.mpr h
    · simpa [pd, D] using sub_eq_zero.mpr (hX.2.1 t ht).2.1
  have hprim := radial_primitive hδ hf1 h0 hp
  have hU : ∀ q ∈ D, |partialU D (fun q => pd D d X.1 q - (if d then (1 : ℝ) else 0)) q| ≤
      M * q.1 := by
    intro q hq
    rw [partialU_sub hu (hc.differentiableOn two_ne_zero) (differentiableOn_const _) hq]
    dsimp only
    have hz : partialU D (fun _ => if d then (1 : ℝ) else 0) q = 0 := by
      cases d <;> simp [partialU]
    rw [hz, sub_zero]
    exact ball_radius_pd2 hδ hX true d hq
  change _ = p.1 * avgI 0 (partialU D _) p at hprim
  change |pd D d X.1 p - (if d then (1 : ℝ) else 0)| ≤ _
  rw [hprim, abs_mul, abs_of_nonneg hp.1]
  have hb : ‖avgI 0 (partialU D (fun q => pd D d X.1 q - (if d then (1 : ℝ) else 0))) p‖ ≤
      M * p.1 / 2 := by
    unfold avgI
    have hle := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := 1)
      (f := fun s => s ^ 0 * partialU D (fun q => pd D d X.1 q - (if d then (1 : ℝ) else 0))
        (scaleRho s p)) (g := fun s => M * p.1 * s) zero_le_one
      (Filter.Eventually.of_forall fun s hs => by
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
        have hq := hU _ (rhoStar_deltaJ 0 δ p hp s hs')
        simp only [pow_zero, one_mul, Real.norm_eq_abs, scaleRho] at hq ⊢
        calc _ ≤ M * (s * p.1) := hq
          _ = M * p.1 * s := by ring)
      (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) _ _)
    refine hle.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [Real.norm_eq_abs] at hb
  have h2 := mul_le_mul_of_nonneg_left hb hp.1
  nlinarith

/-- `|∂_a∂_b r| ≤ Mρ` for the ordered words (re-export of the landed ball lemma). -/
theorem cone_half_sub {Λ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ 0 δ F M) {p : ℝ × ℝ} (hp : p ∈ deltaJ 0 δ) :
    |half (deltaJ 0 δ) X.1 p - 1 / 2| ≤ M * p.1 ^ 2 / 2 := by
  have h1 := ball_radius_pd_sub2 hδ hX true hp
  have h2 := ball_radius_pd_sub2 hδ hX false hp
  have h1' : |pd (deltaJ 0 δ) true X.1 p - 1| ≤ M * p.1 ^ 2 / 2 := by simpa using h1
  have h2' : |pd (deltaJ 0 δ) false X.1 p| ≤ M * p.1 ^ 2 / 2 := by simpa using h2
  unfold half
  have : 1 / 2 * (pd (deltaJ 0 δ) true X.1 p + pd (deltaJ 0 δ) false X.1 p) - 1 / 2 =
      1 / 2 * ((pd (deltaJ 0 δ) true X.1 p - 1) + pd (deltaJ 0 δ) false X.1 p) := by ring
  rw [this, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have := abs_add_le (pd (deltaJ 0 δ) true X.1 p - 1) (pd (deltaJ 0 δ) false X.1 p)
  nlinarith

theorem cone_half2 {Λ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ 0 δ F M) {p : ℝ × ℝ} (hp : p ∈ deltaJ 0 δ) :
    |half (deltaJ 0 δ) (half (deltaJ 0 δ) X.1) p| ≤ M * p.1 := by
  have hg : ContDiffOn ℝ 2 X.1 (deltaJ 0 δ) := hX.1.1.of_le (by norm_num)
  have hM := ball_M_nonneg hδ hX
  have hρ : 0 ≤ p.1 := hp.1
  have hd (d : Bool) : |pd (deltaJ 0 δ) d (half (deltaJ 0 δ) X.1) p| ≤ M * p.1 := by
    rw [pd_half hδ hg d hp, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := abs_add_le (pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) true X.1) p)
      (pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) false X.1) p)
    have a1 := ball_radius_pd2 hδ hX d true hp
    have a2 := ball_radius_pd2 hδ hX d false hp
    nlinarith
  have hg1 : ContDiffOn ℝ 2 (half (deltaJ 0 δ) X.1) (deltaJ 0 δ) :=
    half_contDiffOn hδ (n := 2) hX.1.1
  have h := hd true
  have h' := hd false
  unfold half
  have := abs_add_le (pd (deltaJ 0 δ) true (fun q => 1 / 2 * (pd (deltaJ 0 δ) true X.1 q +
    pd (deltaJ 0 δ) false X.1 q)) p) (pd (deltaJ 0 δ) false (fun q => 1 / 2 *
    (pd (deltaJ 0 δ) true X.1 q + pd (deltaJ 0 δ) false X.1 q)) p)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  unfold half at h h'
  nlinarith

theorem cone_half3 {Λ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ 0 δ F M) {p : ℝ × ℝ} (hp : p ∈ deltaJ 0 δ) :
    |half (deltaJ 0 δ) (half (deltaJ 0 δ) (half (deltaJ 0 δ) X.1)) p| ≤ M := by
  have hg : ContDiffOn ℝ 3 X.1 (deltaJ 0 δ) := hX.1.1
  have hM := ball_M_nonneg hδ hX
  have hw (d e f : Bool) : |pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) e (pd (deltaJ 0 δ) f X.1)) p| ≤ M :=
    hX.2.2.1 p hp d e f
  have h2 (d e : Bool) : |pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) e (half (deltaJ 0 δ) X.1)) p| ≤ M := by
    rw [pd_pd_half hδ hg d e hp, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := abs_add_le (pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) e (pd (deltaJ 0 δ) true X.1)) p)
      (pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) e (pd (deltaJ 0 δ) false X.1)) p)
    have a1 := hw d e true
    have a2 := hw d e false
    nlinarith
  have hg1 : ContDiffOn ℝ 2 (half (deltaJ 0 δ) X.1) (deltaJ 0 δ) :=
    half_contDiffOn hδ (n := 2) hX.1.1
  have h1 (d : Bool) : |pd (deltaJ 0 δ) d (half (deltaJ 0 δ) (half (deltaJ 0 δ) X.1)) p| ≤ M := by
    rw [pd_half hδ hg1 d hp, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := abs_add_le (pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) true (half (deltaJ 0 δ) X.1)) p)
      (pd (deltaJ 0 δ) d (pd (deltaJ 0 δ) false (half (deltaJ 0 δ) X.1)) p)
    have a1 := h2 d true
    have a2 := h2 d false
    nlinarith
  have a := h1 true
  have b := h1 false
  have := abs_add_le (pd (deltaJ 0 δ) true (half (deltaJ 0 δ) (half (deltaJ 0 δ) X.1)) p)
    (pd (deltaJ 0 δ) false (half (deltaJ 0 δ) (half (deltaJ 0 δ) X.1)) p)
  conv_lhs => rw [half]
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  nlinarith

/-- Graph node GT-CT-MAIN#invariance, (A0): for `X` in the GT-CT-14 ball `𝔅(M)` on `Δ(0,δ)` with `4 ≤ M`, `Mδ ≤ 1`, the cone radius
`ϱ(v) = r(v/2,v/2)` is `C³` on `[0,δ]`, `ϱ(0) = 0`, `15/32 ≤ ϱ' ≤ 17/32`, `|ϱ''| ≤ 1/2` and
`|ϱ'''| ≤ M`. -/
theorem coneRadius_A0 {Λ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hM4 : 4 ≤ M) (hMδ : M * δ ≤ 1)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ 0 δ F M) :
    ContDiffOn ℝ 3 (GtCore148.centreConeRadius X) (Icc 0 δ) ∧
    GtCore148.centreConeRadius X 0 = 0 ∧
    (∀ v ∈ Icc 0 δ, 15 / 32 ≤ derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) v ∧
      derivWithin (GtCore148.centreConeRadius X) (Icc 0 δ) v ≤ 17 / 32) ∧
    (∀ v ∈ Icc 0 δ, |iteratedDerivWithin 2 (GtCore148.centreConeRadius X) (Icc 0 δ) v| ≤ 1 / 2) ∧
    (∀ v ∈ Icc 0 δ, |iteratedDerivWithin 3 (GtCore148.centreConeRadius X) (Icc 0 δ) v| ≤ M) := by
  have hmaps : MapsTo (fun v : ℝ => ((v / 2, v / 2) : ℝ × ℝ)) (Icc 0 δ) (deltaJ 0 δ) :=
    fun v hv => cone_mem hv
  have hM0 : 0 < M := by linarith
  have hδ4 : δ ≤ 1 / 4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]; nlinarith
  have hC : GtCore148.centreConeRadius X = fun v : ℝ => X.1 (v / 2, v / 2) := rfl
  rw [hC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hX.1.1.comp ((contDiffOn_id.div_const 2).prodMk (contDiffOn_id.div_const 2)) hmaps
  · have h := (hX.2.1 0 ⟨le_rfl, by linarith, by simp, by linarith⟩).1
    simpa using h
  · intro v hv
    rw [← iteratedDerivWithin_one]
    have e := iteratedDerivWithin_cone hδ 1 (hX.1.1.of_le (by norm_num)) hv
    rw [e]
    have hb := cone_half_sub hδ hX (cone_mem hv)
    simp only [Function.iterate_one]
    simp only at hb
    have hv2 : v ≤ δ := hv.2
    have hv0 : 0 ≤ v := hv.1
    have : M * (v / 2) ^ 2 / 2 ≤ 1 / 32 := by
      have h1 : v ^ 2 ≤ δ ^ 2 := by nlinarith
      have h2 : M * δ ^ 2 ≤ δ := by nlinarith
      nlinarith
    constructor <;> linarith [(abs_le.1 (hb.trans this)).1, (abs_le.1 (hb.trans this)).2]
  · intro v hv
    have e := iteratedDerivWithin_cone hδ 2 (hX.1.1.of_le (by norm_num)) hv
    rw [e]
    have hb := cone_half2 hδ hX (cone_mem hv)
    simp only at hb
    have hv2 : v ≤ δ := hv.2
    have hv0 : 0 ≤ v := hv.1
    have : M * (v / 2) ≤ 1 / 2 := by nlinarith
    exact (hb.trans this)
  · intro v hv
    have e := iteratedDerivWithin_cone hδ 3 hX.1.1 hv
    rw [e]
    exact cone_half3 hδ hX (cone_mem hv)

end CriticalCollapse.Inv216
