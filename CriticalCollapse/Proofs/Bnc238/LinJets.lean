module

public import CriticalCollapse.Proofs.Bnc238.Limit

/-!
# BNC09-00#corrector: jets of the linearised sources

For `X` in the GT-CT-14 ball `𝔅(M)` and any `Z ∈ C³ × C² × C²(Δ_J)` with
`‖Z‖ ≤ ε` (the max-jet `C³ × C² × C²` distance to `0`), the
linearised sources satisfy `‖H_r′Z‖_{C²}, ‖H_ω′Z‖_{C¹}, ‖N′Z‖_{C¹} ≤ K(M) ε`. These are the linear
versions of the landed GT-CT-14 step-5 source estimates (`GtCt14.sourceDifferenceJets`).
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- The zero triple. -/
def zeroTriple : Triple := (fun _ => 0, fun _ => 0, fun _ => 0)

section JetHelpers

variable {D : Set (ℝ × ℝ)}

theorem jb_add (hu : UniqueDiffOn ℝ D) {n : ℕ} {f g : ℝ × ℝ → ℝ} {a b : ℝ}
    (cf : ContDiffOn ℝ n f D) (cg : ContDiffOn ℝ n g D)
    (hf : JetDist n D f (fun _ => 0) a) (hg : JetDist n D g (fun _ => 0) b) :
    JetDist n D (fun q => f q + g q) (fun _ => 0) (a + b) :=
  (jetDist_add hu cf contDiffOn_const cg contDiffOn_const hf hg).congr (fun _ _ => rfl)
    (fun _ _ => by simp)

theorem jb_sub (hu : UniqueDiffOn ℝ D) {n : ℕ} {f g : ℝ × ℝ → ℝ} {a b : ℝ}
    (cf : ContDiffOn ℝ n f D) (cg : ContDiffOn ℝ n g D)
    (hf : JetDist n D f (fun _ => 0) a) (hg : JetDist n D g (fun _ => 0) b) :
    JetDist n D (fun q => f q - g q) (fun _ => 0) (a + b) :=
  (jetDist_subtract hu cf contDiffOn_const cg contDiffOn_const hf hg).congr (fun _ _ => rfl)
    (fun _ _ => by simp)

theorem jb_cmul (hu : UniqueDiffOn ℝ D) {n : ℕ} {f : ℝ × ℝ → ℝ} {a : ℝ}
    (cf : ContDiffOn ℝ n f D) (hf : JetDist n D f (fun _ => 0) a) (c : ℝ) :
    JetDist n D (fun q => c * f q) (fun _ => 0) (|c| * a) :=
  (jetDist_const_mul hu cf contDiffOn_const hf c).congr (fun _ _ => rfl) (fun _ _ => by simp)

theorem jb_nonneg {T : Set (ℝ × ℝ)} {n : ℕ} {f : ℝ × ℝ → ℝ} {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ T)
    (h : JetDist n T f (fun _ => 0) a) : 0 ≤ a :=
  (abs_nonneg _).trans (h.zero p hp)

end JetHelpers

theorem loc4R_zero (t₀ δ : ℝ) : loc4R t₀ δ (fun _ => 0) = fun _ => 0 := by
  funext p
  simp [loc4R, partialU_zero_fun]

/-- The jets of `Z_R = Y_r/ρ` (as `loc4R`) are bounded by the `C³` jets of `Z_r`. -/
theorem jetBound_R {t₀ δ ε : ℝ} (hδ : 0 < δ) {r : ℝ × ℝ → ℝ}
    (cr : ContDiffOn ℝ 3 r (deltaJ t₀ δ)) (h : JetDist 3 (deltaJ t₀ δ) r (fun _ => 0) ε) :
    JetDist 2 (deltaJ t₀ δ) (loc4R t₀ δ r) (fun _ => 0) ε := by
  have := jetDist_R hδ cr contDiffOn_const h
  rwa [loc4R_zero] at this

/-- The source comparison constant of the linearised sources (depends only on `M`). -/
def linJetConstant (M : ℝ) : ℝ := 1000 * (M + 1) ^ 4

/-- The linear scalar source in product form: `N′Z = R⁻¹ Num′(Z) − R⁻¹ R⁻¹ Z_R Num(X)`. -/
theorem linScalarSource_eq {t₀ δ : ℝ} {X Z : Triple} {p : ℝ × ℝ}
    (hR : loc4R t₀ δ X.1 p ≠ 0) :
    linScalarSource t₀ δ X Z p =
      (loc4R t₀ δ X.1 p)⁻¹ *
          (partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) p * partialV (deltaJ t₀ δ) Z.2.2 p -
            partialU (deltaJ t₀ δ) (loc4R t₀ δ X.1) p * partialU (deltaJ t₀ δ) Z.2.2 p +
            (partialV (deltaJ t₀ δ) X.2.2 p * partialV (deltaJ t₀ δ) (loc4R t₀ δ Z.1) p -
              partialU (deltaJ t₀ δ) X.2.2 p * partialU (deltaJ t₀ δ) (loc4R t₀ δ Z.1) p)) -
        (loc4R t₀ δ X.1 p)⁻¹ * ((loc4R t₀ δ X.1 p)⁻¹ *
          (loc4R t₀ δ Z.1 p * scalarNumerator t₀ δ X p)) := by
  simp only [linScalarSource, scalarNumerator]
  field_simp
  ring

/-- Graph node BNC09-00#corrector: for `X ∈ 𝔅(M)` and
`Z ∈ C³ × C² × C²(Δ_J)` with `‖Z‖ ≤ ε`, the linearised sources satisfy
`‖H_r′Z‖_{C²} ≤ K ε`, `‖H_ω′Z‖_{C¹} ≤ K ε`, `‖N′Z‖_{C¹} ≤ K ε` with `K = linJetConstant M`. -/
theorem linSource_jets {Λ t₀ δ M ε : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hδM : 4 * M * δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X Z : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hε : 0 ≤ ε)
    (cZ : ContDiffOn ℝ 3 Z.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Z.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Z.2.2 (deltaJ t₀ δ))
    (hZ : TripleDist (deltaJ t₀ δ) Z zeroTriple ε) :
    JetDist 2 (deltaJ t₀ δ) (linRadiusSource Λ X Z) (fun _ => 0) (linJetConstant M * ε) ∧
    JetDist 1 (deltaJ t₀ δ) (linLapseSource Λ t₀ δ X Z) (fun _ => 0) (linJetConstant M * ε) ∧
    JetDist 1 (deltaJ t₀ δ) (linScalarSource t₀ δ X Z) (fun _ => 0) (linJetConstant M * ε) := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨h4, -, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  have hm : 0 ≤ M := by linarith
  have hLM : |Λ| ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨br, bw, bR, bφ⟩ := ball_jetBounds hδ hδM hF hM hX
  obtain ⟨⟨cr, cw, cφ⟩, -, -⟩ := id hX
  have hZr : JetDist 3 D Z.1 (fun _ => 0) ε := hZ.1
  have hZw : JetDist 2 D Z.2.1 (fun _ => 0) ε := hZ.2.1
  have hZφ : JetDist 2 D Z.2.2 (fun _ => 0) ε := hZ.2.2
  have small := ball_lapse_small hδ hδM hM hX
  have cr2 : ContDiffOn ℝ 2 X.1 D := cr.of_le (by norm_num)
  have cZr2 : ContDiffOn ℝ 2 Z.1 D := cZ.1.of_le (by norm_num)
  have hK : ∀ k : ℝ, 0 ≤ k → k ≤ 1000 * (M + 1) ^ 4 → k * ε ≤ linJetConstant M * ε :=
    fun k _ hk => mul_le_mul_of_nonneg_right hk hε
  have hM1 : 1 ≤ M + 1 := by linarith
  have p2 : (M + 1) ^ 2 ≤ (M + 1) ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
  have p3 : (M + 1) ^ 3 ≤ (M + 1) ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · -- radius: `2|Λ| e^ω (r Z_ω + Z_r)`
    have be := jetBound_exp_two hu hm cw bw small
    have t1 := jetBound_mul hu hm hε cr2 cZ.2.1 br hZw
    have t2 := jb_add hu (cr2.mul cZ.2.1) cZr2 t1 hZr.lower
    have t3 := jetBound_mul hu (by positivity) (by positivity) cw.exp ((cr2.mul cZ.2.1).add cZr2)
      be t2
    have t4 := jb_cmul hu (cw.exp.mul ((cr2.mul cZ.2.1).add cZr2)) t3 (2 * |Λ|)
    have e : EqOn (fun q => 2 * |Λ| * (Real.exp (X.2.1 q) * (X.1 q * Z.2.1 q + Z.1 q)))
        (linRadiusSource Λ X Z) D := fun q _ => by simp only [linRadiusSource]; ring
    refine (t4.congr e (fun _ _ => rfl)).mono ?_
    rw [abs_mul, abs_two, abs_abs]
    have : 2 * |Λ| * (2 ^ 2 * (4 * (M + 1) ^ 2) * (2 ^ 2 * M * ε + ε)) ≤
        128 * (M + 1) ^ 4 * ε := by
      have h1 : 2 ^ 2 * M * ε + ε ≤ 4 * (M + 1) * ε := by nlinarith
      have h2 : 2 * |Λ| ≤ 2 * (M + 1) := by linarith
      calc 2 * |Λ| * (2 ^ 2 * (4 * (M + 1) ^ 2) * (2 ^ 2 * M * ε + ε))
          ≤ 2 * (M + 1) * (2 ^ 2 * (4 * (M + 1) ^ 2) * (4 * (M + 1) * ε)) := by
            gcongr
        _ = 128 * (M + 1) ^ 4 * ε := by ring
    calc _ ≤ 128 * (M + 1) ^ 4 * ε := this
      _ ≤ linJetConstant M * ε := by
          unfold linJetConstant; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ M + 1) 4]
  · -- lapse: `2 φ_t Z_{φ,t} − 2 φ_ρ Z_{φ,ρ} + 2|Λ| e^ω Z_ω`
    have cf := fun d => pd_contDiffOn hu (n := 1) cφ d
    have cz := fun d => pd_contDiffOn hu (n := 1) cZ.2.2 d
    have m := fun d => jetBound_mul hu hm hε (cf d) (cz d) (bφ d) (hZφ.pd_zero d)
    have mV := jb_cmul hu ((cf false).mul (cz false)) (m false) 2
    have mU := jb_cmul hu ((cf true).mul (cz true)) (m true) 2
    have s1 := jb_sub hu (contDiffOn_const.mul ((cf false).mul (cz false)))
      (contDiffOn_const.mul ((cf true).mul (cz true))) mV mU
    have be := jetBound_exp_one hu hm cw bw small
    have cw1 : ContDiffOn ℝ 1 X.2.1 D := cw.of_le (by norm_num)
    have cZw1 : ContDiffOn ℝ 1 Z.2.1 D := cZ.2.1.of_le (by norm_num)
    have t3 := jetBound_mul hu (by positivity) hε cw1.exp cZw1 be hZw.lower
    have t4 := jb_cmul hu (cw1.exp.mul cZw1) t3 (2 * |Λ|)
    have t5 := jb_add hu ((contDiffOn_const.mul ((cf false).mul (cz false))).sub
      (contDiffOn_const.mul ((cf true).mul (cz true)))) (contDiffOn_const.mul (cw1.exp.mul cZw1))
      s1 t4
    have e : EqOn (fun q => (2 * (pd D false X.2.2 q * pd D false Z.2.2 q) -
        2 * (pd D true X.2.2 q * pd D true Z.2.2 q)) +
        2 * |Λ| * (Real.exp (X.2.1 q) * Z.2.1 q)) (linLapseSource Λ t₀ δ X Z) D :=
      fun q _ => by simp only [linLapseSource, pd, Bool.false_eq_true, ite_false, ite_true]; ring
    refine (t5.congr e (fun _ _ => rfl)).mono ?_
    simp only [abs_two, abs_mul, abs_abs]
    have h2 : 2 * |Λ| ≤ 2 * (M + 1) := by linarith
    have : 2 * (2 ^ 1 * M * ε) + 2 * (2 ^ 1 * M * ε) +
        2 * |Λ| * (2 ^ 1 * (2 * (M + 1)) * ε) ≤ 16 * (M + 1) ^ 2 * ε := by
      have : 2 * |Λ| * (2 ^ 1 * (2 * (M + 1)) * ε) ≤ 2 * (M + 1) * (2 ^ 1 * (2 * (M + 1)) * ε) := by
        gcongr
      nlinarith
    calc _ ≤ 16 * (M + 1) ^ 2 * ε := this
      _ ≤ linJetConstant M * ε := by unfold linJetConstant; nlinarith
  · -- scalar
    have cR : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) D := (loc4Prod_R t₀ hδ 2 cr).1
    have cZR : ContDiffOn ℝ 2 (loc4R t₀ δ Z.1) D := (loc4Prod_R t₀ hδ 2 cZ.1).1
    have hZR := jetBound_R hδ cZ.1 hZr
    have hRh : ∀ p ∈ D, 1 / 2 ≤ loc4R t₀ δ X.1 p := fun p hp =>
      ball_R_ge_half hδ hmd2 hX hp
    have hne : ∀ p ∈ D, loc4R t₀ δ X.1 p ≠ 0 := fun p hp => by linarith [hRh p hp]
    have hI : 0 ≤ 4 * (M + 1) := by linarith
    have bi := jetBound_inv_one hu hm cR bR hRh
    have ci : ContDiffOn ℝ 1 (fun q => (loc4R t₀ δ X.1 q)⁻¹) D := (cR.of_le (by norm_num)).inv hne
    have cpR := fun d => pd_contDiffOn hu (n := 1) cR d
    have cpZR := fun d => pd_contDiffOn hu (n := 1) cZR d
    have cf := fun d => pd_contDiffOn hu (n := 1) cφ d
    have cz := fun d => pd_contDiffOn hu (n := 1) cZ.2.2 d
    have pRz := fun d => jetBound_mul hu hm hε (cpR d) (cz d) (bR.pd_zero d) (hZφ.pd_zero d)
    have pφZR := fun d => jetBound_mul hu hm hε (cf d) (cpZR d) (bφ d) (hZR.pd_zero d)
    have cn1 := ((cpR false).mul (cz false)).sub ((cpR true).mul (cz true))
    have cn2 := ((cf false).mul (cpZR false)).sub ((cf true).mul (cpZR true))
    have n1 := jb_sub hu ((cpR false).mul (cz false)) ((cpR true).mul (cz true)) (pRz false)
      (pRz true)
    have n2 := jb_sub hu ((cf false).mul (cpZR false)) ((cf true).mul (cpZR true)) (pφZR false)
      (pφZR true)
    have n3 := jb_add hu cn1 cn2 n1 n2
    have T1 := jetBound_mul hu hI (by positivity) ci (cn1.add cn2) bi n3
    have SN := scalarNumerator_jets hδ hδM le_rfl hF hF hM hM hX hX (TripleDist.refl le_rfl)
    have cN := SN.1
    have bN := SN.2.2.1
    have cZR1 : ContDiffOn ℝ 1 (loc4R t₀ δ Z.1) D := cZR.of_le (by norm_num)
    have T2 := jetBound_mul hu hε (by positivity) cZR1 cN hZR.lower bN
    have T3 := jetBound_mul hu hI (by positivity) ci (cZR1.mul cN) bi T2
    have T4 := jetBound_mul hu hI (by positivity) ci (ci.mul (cZR1.mul cN)) bi T3
    have T5 := jb_sub hu (ci.mul (cn1.add cn2)) (ci.mul (ci.mul (cZR1.mul cN))) T1 T4
    have e : EqOn (fun q => (loc4R t₀ δ X.1 q)⁻¹ *
          ((pd D false (loc4R t₀ δ X.1) q * pd D false Z.2.2 q -
              pd D true (loc4R t₀ δ X.1) q * pd D true Z.2.2 q) +
            (pd D false X.2.2 q * pd D false (loc4R t₀ δ Z.1) q -
              pd D true X.2.2 q * pd D true (loc4R t₀ δ Z.1) q)) -
        (loc4R t₀ δ X.1 q)⁻¹ * ((loc4R t₀ δ X.1 q)⁻¹ *
          (loc4R t₀ δ Z.1 q * scalarNumerator t₀ δ X q)))
        (linScalarSource t₀ δ X Z) D := fun q hq => by
      rw [linScalarSource_eq (hne q hq)]
      simp only [pd, Bool.false_eq_true, ite_false, ite_true]
      rfl
    refine (T5.congr e (fun _ _ => rfl)).mono ?_
    have a1 : M * (M + 1) ≤ (M + 1) ^ 4 := by nlinarith
    have a2 : M ^ 2 * (M + 1) ^ 2 ≤ (M + 1) ^ 4 := by
      have : M ^ 2 ≤ (M + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (M + 1))]
    have key : 2 ^ 1 * (4 * (M + 1)) * (2 ^ 1 * M * ε + 2 ^ 1 * M * ε +
        (2 ^ 1 * M * ε + 2 ^ 1 * M * ε)) + 2 ^ 1 * (4 * (M + 1)) * (2 ^ 1 * (4 * (M + 1)) *
          (2 ^ 1 * ε * (4 * M ^ 2))) =
        (64 * (M * (M + 1)) + 512 * (M ^ 2 * (M + 1) ^ 2)) * ε := by ring
    rw [key]
    unfold linJetConstant
    apply mul_le_mul_of_nonneg_right _ hε
    nlinarith

end CriticalCollapse.Bnc238
