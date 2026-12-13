module

public import CriticalCollapse.Proofs.Bnc293.CkAlgebra
public import CriticalCollapse.Proofs.Gcc258.LogData
public import CriticalCollapse.Proofs.Cext206.MixedGeometry

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology YClass Gcc258 Bnc181

/-- Graph node BNC-02(ii), norm estimate:
amplitude scaling is continuous in every finite within-interval Ck norm. -/
theorem bnc02_amplitude_ckNorm_bound {H : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 H)) (ε ε₀ : ℝ) :
    ckNorm k H (fun t => (1-ε)*f t-(1-ε₀)*f t) ≤ |ε-ε₀| * ckNorm k H f := by
  have he : (fun t => (1-ε)*f t-(1-ε₀)*f t) = fun t => (ε₀-ε)*f t := by
    funext t
    ring
  rw [he]
  apply ckNorm_le (mul_nonneg (abs_nonneg _) ckNorm_nonneg)
  intro j hj t ht
  rw [iteratedDerivWithin_const_mul_field,abs_mul,abs_sub_comm ε₀ ε]
  exact mul_le_mul_of_nonneg_left (abs_le_ckNorm hf hj ht) (abs_nonneg _)

/-- Graph node BNC-02(ii), norm continuity:
the amplitude-scaled data converge in every source finite Ck norm. -/
theorem bnc02_amplitude_ckNorm_tendsto {H ε₀ : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 H)) :
    Tendsto (fun ε => ckNorm k H (fun t => (1-ε)*f t-(1-ε₀)*f t))
      (𝓝 ε₀) (𝓝 0) := by
  have he : Tendsto (fun ε : ℝ => |ε-ε₀| * ckNorm k H f) (𝓝 ε₀) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => |ε-ε₀| * ckNorm k H f) := by fun_prop
    simpa using hc.tendsto ε₀
  exact squeeze_zero (fun _ => ckNorm_nonneg) (fun ε => bnc02_amplitude_ckNorm_bound hf ε ε₀) he

/-- Graph node BNC-02(ii), actual logarithmic centre data
: for every k the actual a_epsilon converges in
Ck on the fixed source interval, translated to [0,u_top-u_in] for ckNorm. -/
theorem bnc02_centreDatum_continuous {uIn uTop ε₀ q : ℝ}
    (hTop : uTop < 0) :
    ∀ k : ℕ, Tendsto (fun ε => ckNorm k (uTop-uIn)
      (fun t => bncCentreDatum q ε (uIn+t)-bncCentreDatum q ε₀ (uIn+t)))
      (𝓝 ε₀) (𝓝 0) := by
  intro k
  have hf : ContDiffOn ℝ k (fun t : ℝ => -q*Real.log (-(uIn+t))) (Icc 0 (uTop-uIn)) := by
    apply contDiffOn_const.mul
    apply ContDiffOn.log (by fun_prop)
    intro t ht
    have hu : uIn+t < 0 := by linarith [ht.2]
    exact (neg_pos.mpr hu).ne'
  convert bnc02_amplitude_ckNorm_tendsto (ε₀ := ε₀) hf using 1
  funext ε
  congr 1
  funext t
  unfold bncCentreDatum
  ring

/-- Graph node BNC-01, centre coordinate:
BN-01 monotonicity puts the entire epsilon-family centre in the part
where the fixed coordinate is exactly the identity. -/
theorem bnc01_centre_coordinate {εa εb vStar : ℝ} {h : ℝ → ℝ}
    (hεa : 0 < εa) (hStar : Elem.uEps εa < vStar)
    (hid : ∀ v ≤ vStar, h v = v) :
    ∀ ε ∈ Icc εa εb, ∀ u ≤ Elem.uEps ε, h u = u := by
  intro ε hε u hu
  apply hid
  have he := Elem.bn01_strictAntiOn.antitoneOn hεa (hεa.trans_le hε.1) hε.1
  exact (hu.trans he).trans hStar.le

/-- Graph node BNC-01, closed-domain geometry:
the retained domain in the fixed coordinate is convex, with unique
within-domain derivatives when its three endpoints are nondegenerate. -/
theorem bnc01_domain_geometry {uIn uEps Xsharp : ℝ}
    (hu : uIn < uEps) (hX : uEps < Xsharp) :
    Convex ℝ (bnc04Domain uIn uEps Xsharp) ∧
      UniqueDiffOn ℝ (bnc04Domain uIn uEps Xsharp) ∧
      bnc04Domain uIn uEps Xsharp ⊆ closure (interior (bnc04Domain uIn uEps Xsharp)) :=
  ⟨Cext206.bn17_convex _ _ _,Cext206.bn17_uniqueDiff hu hX,
    Cext206.bn17_mem_closure_interior hu hX⟩

end CriticalCollapse.BnChainA
