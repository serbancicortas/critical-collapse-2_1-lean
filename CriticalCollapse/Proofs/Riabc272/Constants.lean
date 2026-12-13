module

public import CriticalCollapse.Proofs.Riabc272.Region

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set

/--: the explicit radius-error constant C_0,
with d=c². -/
noncomputable def radiusConstant (Λ d : ℝ) : ℝ := max 1 (180*|Λ|/(1-d))

/--: L_K, used in the source energy bound. -/
noncomputable def energyLogConstant (K : ℝ) : ℝ :=
  Real.sqrt (max 0 (Real.log (1/K)))+Real.sqrt (16/(7*Real.exp 1))

/--: the exact C_E after fixing C_0. -/
noncomputable def energyConstant (Λ d K : ℝ) : ℝ :=
  4*(radiusConstant Λ d)^2*(20*K^(1/2-d)+8*energyLogConstant K)^2

/--: L'_K in the gamma bound. -/
noncomputable def gammaLogConstant (K : ℝ) : ℝ :=
  Real.sqrt (max 0 (Real.log (1/K)))+Real.sqrt (16/(5*Real.exp 1))

/--: C_gamma, chosen after C_E and before U_BC. -/
noncomputable def gammaConstant (Λ d K : ℝ) : ℝ :=
  54*radiusConstant Λ d*K^(-d)+5*energyConstant Λ d K+
    8*Real.sqrt (energyConstant Λ d K)*gammaLogConstant K

/--: the largest cutoff satisfying (c1)–(c7).
The seven bounds are imposed in source order, with d=c², alpha=d(d+1),
delta1=(1-d)(3+2d)/2 and delta2=delta3=(2-alpha)/2. -/
noncomputable def bootstrapThreshold (Λ d K : ℝ) : ℝ :=
  let β := (2-d*(d+1))/2
  let δ := (1-d)*(3+2*d)/2
  min (min 1 ((1/2)*K^(-1/(d+1))))
    (min ((1/4:ℝ)^(1/β))
      (min ((1/(12*Real.exp 1*|Λ| *K^(-d)))^(1/(2-d*(d+1))))
        (min ((1/(64*radiusConstant Λ d*K^(-d)))^(1/(2-d*(d+1))))
          (min ((1/(2*radiusConstant Λ d*K^(-d)))^(1/β))
            (min ((1/(2*energyConstant Λ d K))^(1/δ))
              ((1/(2*gammaConstant Λ d K))^(1/β)))))))

/-- RIA-BC, constant order: C_0≥1,
C_E>0 and C_gamma>0 are fixed from the parameters alone. -/
theorem riaBc_constants_positive {Λ d K : ℝ} (hK : 0 < K) :
    1 ≤ radiusConstant Λ d ∧ 0 < energyConstant Λ d K ∧ 0 < gammaConstant Λ d K := by
  have hr : 1 ≤ radiusConstant Λ d := le_max_left _ _
  have hrpos : 0 < radiusConstant Λ d := lt_of_lt_of_le zero_lt_one hr
  have hL : 0 ≤ energyLogConstant K := by unfold energyLogConstant; positivity
  have hLp : 0 < 20*K^(1/2-d)+8*energyLogConstant K :=
    add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (Real.rpow_pos_of_pos hK _)) (by positivity)
  have hE : 0 < energyConstant Λ d K := by unfold energyConstant; positivity
  have hGL : 0 ≤ gammaLogConstant K := by unfold gammaLogConstant; positivity
  have hG : 0 < gammaConstant Λ d K := by unfold gammaConstant; positivity
  exact ⟨hr,hE,hG⟩

/-- RIA-BC, positive threshold:
U_BC is strictly positive for every admissible parameter pair. -/
theorem riaBc_threshold_positive {Λ d K : ℝ} (hΛ : Λ < 0)
    (_hd : 3/4 ≤ d) (_hd1 : d < 1) (hK : 0 < K) :
    0 < bootstrapThreshold Λ d K := by
  have hΛp : 0 < |Λ| := abs_pos.mpr hΛ.ne
  obtain ⟨hr,hE,hG⟩ := riaBc_constants_positive (Λ := Λ) (d := d) hK
  have hrp : 0 < radiusConstant Λ d := by linarith
  unfold bootstrapThreshold
  positivity

/-- RIA-BC, parameter continuity:
the source C_0, C_E and C_gamma vary continuously on the admissible
parameter set, with Lambda fixed. -/
theorem riaBc_constants_continuous (Λ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => radiusConstant Λ p.1)
      {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} ∧
    ContinuousOn (fun p : ℝ × ℝ => energyConstant Λ p.1 p.2)
      {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} ∧
    ContinuousOn (fun p : ℝ × ℝ => gammaConstant Λ p.1 p.2)
      {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} := by
  have hr : ∀ p : ℝ × ℝ, p.1 < 1 → ContinuousAt (fun q : ℝ × ℝ => radiusConstant Λ q.1) p := by
    intro p hp
    unfold radiusConstant
    fun_prop (disch := linarith)
  have hL : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt (fun q : ℝ × ℝ => energyLogConstant q.2) p := by
    intro p hp
    unfold energyLogConstant
    fun_prop (disch := positivity)
  have hG : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt (fun q : ℝ × ℝ => gammaLogConstant q.2) p := by
    intro p hp
    unfold gammaLogConstant
    fun_prop (disch := positivity)
  have hE : ∀ p : ℝ × ℝ, p.1 < 1 → 0 < p.2 →
      ContinuousAt (fun q : ℝ × ℝ => energyConstant Λ q.1 q.2) p := by
    intro p hp hK
    have hrc := hr p hp
    have hLc := hL p hK
    have hpow : ContinuousAt (fun q : ℝ × ℝ => q.2^(1/2-q.1)) p :=
      continuousAt_snd.rpow (continuousAt_const.sub continuousAt_fst) (Or.inl hK.ne')
    unfold energyConstant
    fun_prop (disch := positivity)
  refine ⟨fun p hp => (hr p hp.2.1).continuousWithinAt,
    fun p hp => (hE p hp.2.1 hp.2.2).continuousWithinAt,?_⟩
  intro p hp
  have hrc := hr p hp.2.1
  have hEc := hE p hp.2.1 hp.2.2
  have hGc := hG p hp.2.2
  have hK : 0 < p.2 := hp.2.2
  apply ContinuousAt.continuousWithinAt
  have hpow : ContinuousAt (fun q : ℝ × ℝ => q.2^(-q.1)) p :=
    continuousAt_snd.rpow continuousAt_fst.neg (Or.inl hK.ne')
  unfold gammaConstant
  fun_prop (disch := positivity)

/-- RIA-BC, continuous threshold: the explicit minimum U_BC is continuous on the full admissible
parameter set, before restricting to the compact parameter set. -/
theorem riaBc_threshold_continuous {Λ : ℝ} (hΛ : Λ < 0) :
    ContinuousOn (fun p : ℝ × ℝ => bootstrapThreshold Λ p.1 p.2)
      {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} := by
  let S : Set (ℝ × ℝ) := {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2}
  obtain ⟨hC,hE,hG⟩ := riaBc_constants_continuous Λ
  intro p hp
  have hd : 3/4 ≤ p.1 := hp.1
  have hd1 : p.1 < 1 := hp.2.1
  have hK : 0 < p.2 := hp.2.2
  have hΛp : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hdplus : 0 < p.1+1 := by linarith
  have hβ : 0 < 2-p.1*(p.1+1) := by
    nlinarith [mul_pos (by linarith : 0 < 1-p.1) (by linarith : 0 < p.1+2)]
  have hδ : 0 < (1-p.1)*(3+2*p.1) := mul_pos (by linarith) (by linarith)
  obtain ⟨hr,hEp,hGp⟩ := riaBc_constants_positive (Λ := Λ) (d := p.1) hK
  have hrp : 0 < radiusConstant Λ p.1 := by linarith
  have hCc := hC p hp
  have hEc := hE p hp
  have hGc := hG p hp
  have hpow : ContinuousWithinAt (fun q : ℝ × ℝ => q.2^(-q.1)) S p :=
    continuousWithinAt_snd.rpow continuousWithinAt_fst.neg (Or.inl hK.ne')
  have hpowp : 0 < p.2^(-p.1) := Real.rpow_pos_of_pos hK _
  have hpwr {f g : ℝ × ℝ → ℝ} (hf : ContinuousWithinAt f S p)
      (hg : ContinuousWithinAt g S p) (hbase : 0 < f p) :
      ContinuousWithinAt (fun q => f q^g q) S p := hf.rpow hg (Or.inl hbase.ne')
  have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => (1/2)*q.2^(-1/(q.1+1))) S p := by
    apply ContinuousWithinAt.const_mul
    apply hpwr
    · fun_prop
    · fun_prop (disch := positivity)
    · exact hK
  have h2 : ContinuousWithinAt (fun q : ℝ × ℝ => (1/4:ℝ)^(1/((2-q.1*(q.1+1))/2))) S p := by
    apply hpwr
    · fun_prop
    · fun_prop (disch := positivity)
    · norm_num
  have h3 : ContinuousWithinAt (fun q : ℝ × ℝ =>
      (1/(12*Real.exp 1*|Λ| *q.2^(-q.1)))^(1/(2-q.1*(q.1+1)))) S p := by
    apply hpwr
    · fun_prop (disch := positivity)
    · fun_prop (disch := positivity)
    · positivity
  have h4 : ContinuousWithinAt (fun q : ℝ × ℝ =>
      (1/(64*radiusConstant Λ q.1*q.2^(-q.1)))^(1/(2-q.1*(q.1+1)))) S p := by
    apply hpwr
    · fun_prop (disch := positivity)
    · fun_prop (disch := positivity)
    · positivity
  have h5 : ContinuousWithinAt (fun q : ℝ × ℝ =>
      (1/(2*radiusConstant Λ q.1*q.2^(-q.1)))^(1/((2-q.1*(q.1+1))/2))) S p := by
    apply hpwr
    · fun_prop (disch := positivity)
    · fun_prop (disch := positivity)
    · positivity
  have h6 : ContinuousWithinAt (fun q : ℝ × ℝ =>
      (1/(2*energyConstant Λ q.1 q.2))^(1/((1-q.1)*(3+2*q.1)/2))) S p := by
    apply hpwr
    · fun_prop (disch := positivity)
    · fun_prop (disch := positivity)
    · positivity
  have h7 : ContinuousWithinAt (fun q : ℝ × ℝ =>
      (1/(2*gammaConstant Λ q.1 q.2))^(1/((2-q.1*(q.1+1))/2))) S p := by
    apply hpwr
    · fun_prop (disch := positivity)
    · fun_prop (disch := positivity)
    · positivity
  exact (continuousWithinAt_const.inf h1).inf (h2.inf (h3.inf (h4.inf (h5.inf (h6.inf h7)))))

end CriticalCollapse.Riabc272
