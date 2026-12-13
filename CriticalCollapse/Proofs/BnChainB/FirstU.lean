module

public import CriticalCollapse.Proofs.BPIds2.Centre
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-U1, centre lapse value (BNCD-CLOSE §3.4).
Raychaudhuri and the normalized centre trace derive both zero log-lapse
partials; the centre value is not assumed as an input. -/
theorem bncdU1_centre_lapse_zero {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hRC : BPIds2.RegularCentre Λ D Ω r φ)
    (hnorm : ∀ t : ℝ, (t,t) ∈ D → Ω (t,t) = 1)
    {t : ℝ} (hp : (t,t) ∈ D) (hpi : (t,t) ∈ closure (interior D)) :
    partialU D (fun q => Real.log (Ω q)) (t,t) = 0 ∧
      partialV D (fun q => Real.log (Ω q)) (t,t) = 0 := by
  have hlog : ContDiffOn ℝ 1 (fun q => Real.log (Ω q)) D :=
    hRC.lapseRegular.log (fun q hq => (hRC.lapsePositive q hq).ne')
  have hsum := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (c := (0 : ℝ)) (hlog.differentiableOn (by norm_num) _ hp)
    (fun s hs => by rw [hnorm s hs,Real.log_one])
    (BPIds2.gt04_uniqueDiff_centreTrace hRC.segments hp) (hRC.uniqueDiff _ hp) hp
  have he := hsol.2.2.2.2.2.2 (t,t) hp
  have hparity := (BPIds2.gt04_centre_rayParity hRC hp hpi he.2.2.2.1 he.2.2.2.2).1
  change partialV D (fun q => Real.log (Ω q)) (t,t)-
    partialU D (fun q => Real.log (Ω q)) (t,t) = 0 at hparity
  constructor <;> linarith

/-- Graph node BNCD-U1, singular square-root comparison
(BNCD-CLOSE §3.4 U1-phi). A derivative bounded by C/(2 sqrt(s))
gives a C sqrt(s) increment from the centre, including the endpoint.
The proof uses continuous barriers and no extra derivative at zero. -/
theorem bncdU1_sqrt_comparison {H C : ℝ} {F : ℝ → ℝ}
    (hH : 0 < H) (hF : ContinuousOn F (Icc 0 H)) (hzero : F 0 = 0)
    (hd : DifferentiableOn ℝ F (Ioo 0 H))
    (hbound : ∀ s ∈ Ioo 0 H, |deriv F s| ≤ C/(2*Real.sqrt s)) :
    ∀ s ∈ Icc 0 H, |F s| ≤ C*Real.sqrt s := by
  have hbarrier (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      MonotoneOn (fun s => C*Real.sqrt s+σ*F s) (Icc 0 H) := by
    have hc : ContinuousOn (fun s => C*Real.sqrt s+σ*F s) (Icc 0 H) :=
      (Real.continuous_sqrt.continuousOn.const_mul C).add (hF.const_mul σ)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · intro s hs
      rw [interior_Icc] at hs
      have hdF := ((hd s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
      have hh := (((Real.hasDerivAt_sqrt hs.1.ne').const_mul C).add (hdF.const_mul σ)).differentiableAt.differentiableWithinAt (s := Ioo 0 H)
      convert hh using 1
      exact interior_Icc
    · intro s hs
      rw [interior_Icc] at hs
      have hdF := ((hd s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
      have he := (((Real.hasDerivAt_sqrt hs.1.ne').const_mul C).add (hdF.const_mul σ)).deriv
      change 0 ≤ deriv ((fun y => C*Real.sqrt y)+(fun y => σ*F y)) s
      rw [he]
      have hb := abs_le.mp (hbound s hs)
      rcases hσ with rfl | rfl <;> simp only [one_mul,neg_one_mul,div_eq_mul_inv] at * <;>
        nlinarith
  intro s hs
  have hplus := hbarrier 1 (Or.inl rfl) ⟨le_rfl,hH.le⟩ hs hs.1
  have hminus := hbarrier (-1) (Or.inr rfl) ⟨le_rfl,hH.le⟩ hs hs.1
  simp only [Real.sqrt_zero,mul_zero,hzero,add_zero,one_mul,neg_one_mul] at hplus hminus
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Graph node BNCD-U1, scalar square-root transport (BNCD-CLOSE §3.4).
This is the source one-dimensional wave identity along a centre-starting
ray, with r >= m*s. The estimate uses no initial bound on the scalar's
ingoing derivative at the centre; continuity there is sufficient. -/
theorem bncdU1_scalar_transport {H m A B : ℝ} {r ψ ur pv : ℝ → ℝ}
    (hH : 0 < H) (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ContDiffOn ℝ 1 r (Icc 0 H)) (hψ : ContDiffOn ℝ 1 ψ (Icc 0 H))
    (hrzero : r 0 = 0) (hrlower : ∀ s ∈ Icc 0 H, m*s ≤ r s)
    (hur : ∀ s ∈ Ioo 0 H, |ur s| ≤ A)
    (hpv : ∀ s ∈ Ioo 0 H, |pv s| ≤ B)
    (hwave : ∀ s ∈ Ioo 0 H,
      2*r s*deriv ψ s = -(ur s*pv s)-deriv r s*ψ s) :
    ∀ s ∈ Icc 0 H, |ψ s| ≤ A*B/m := by
  let F := fun s => Real.sqrt (r s)*ψ s
  have hFc : ContinuousOn F (Icc 0 H) :=
    hr.continuousOn.sqrt.mul hψ.continuousOn
  have hFzero : F 0 = 0 := by simp [F,hrzero]
  have hrad (s : ℝ) (hs : s ∈ Ioo 0 H) : 0 < r s :=
    (mul_pos hm hs.1).trans_le (hrlower s ⟨hs.1.le,hs.2.le⟩)
  have hdr (s : ℝ) (hs : s ∈ Ioo 0 H) : HasDerivAt r (deriv r s) s :=
    ((hr.differentiableOn (by norm_num) s ⟨hs.1.le,hs.2.le⟩).differentiableAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
  have hdψ (s : ℝ) (hs : s ∈ Ioo 0 H) : HasDerivAt ψ (deriv ψ s) s :=
    ((hψ.differentiableOn (by norm_num) s ⟨hs.1.le,hs.2.le⟩).differentiableAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
  have hFd (s : ℝ) (hs : s ∈ Ioo 0 H) : HasDerivAt F
      (-(ur s*pv s)/(2*Real.sqrt (r s))) s := by
    have he := ((hdr s hs).sqrt (hrad s hs).ne').mul (hdψ s hs)
    have hroot : 0 < Real.sqrt (r s) := Real.sqrt_pos.mpr (hrad s hs)
    have hval : deriv r s/(2*Real.sqrt (r s))*ψ s+
        Real.sqrt (r s)*deriv ψ s = -(ur s*pv s)/(2*Real.sqrt (r s)) := by
      apply (eq_div_iff (by positivity : (2 : ℝ)*Real.sqrt (r s) ≠ 0)).mpr
      have hsquare := Real.sq_sqrt (hrad s hs).le
      field_simp
      rw [hsquare]
      linarith [hwave s hs]
    convert he using 1
    exact hval.symm
  have hFdB (s : ℝ) (hs : s ∈ Ioo 0 H) :
      |deriv F s| ≤ (A*B/Real.sqrt m)/(2*Real.sqrt s) := by
    rw [(hFd s hs).deriv,abs_div,abs_neg,abs_mul,
      abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hrad s hs)))]
    have hden : 2*Real.sqrt (m*s) ≤ 2*Real.sqrt (r s) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hrlower s ⟨hs.1.le,hs.2.le⟩)) (by norm_num)
    calc
      _ ≤ (A*B)/(2*Real.sqrt (m*s)) :=
        div_le_div₀ (mul_nonneg hA hB)
          (mul_le_mul (hur s hs) (hpv s hs) (abs_nonneg _) hA)
          (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hm hs.1))) hden
      _ = (A*B/Real.sqrt m)/(2*Real.sqrt s) := by
        rw [Real.sqrt_mul hm.le]
        ring
  have hcomp := bncdU1_sqrt_comparison hH hFc hFzero
    (fun s hs => (hFd s hs).differentiableAt.differentiableWithinAt) hFdB
  have hposbound (s : ℝ) (hs : s ∈ Ioc 0 H) : |ψ s| ≤ A*B/m := by
    have hrlo := hrlower s ⟨hs.1.le,hs.2⟩
    have hr0 : 0 < r s := (mul_pos hm hs.1).trans_le hrlo
    have he := hcomp s ⟨hs.1.le,hs.2⟩
    change |Real.sqrt (r s)*ψ s| ≤ _ at he
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at he
    have hlo : Real.sqrt m*Real.sqrt s ≤ Real.sqrt (r s) := by
      rw [← Real.sqrt_mul hm.le]
      exact Real.sqrt_le_sqrt hrlo
    have hle : Real.sqrt m*|ψ s| ≤ A*B/Real.sqrt m := by
      have hi := mul_le_mul_of_nonneg_right hlo (abs_nonneg (ψ s))
      have hs0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs.1
      nlinarith
    have hmroot : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    apply (le_div_iff₀ hm).mpr
    have ht := (le_div_iff₀ hmroot).mp hle
    calc
      |ψ s| *m = |ψ s| *(Real.sqrt m)^2 :=
        congrArg (fun v => |ψ s| *v) (Real.sq_sqrt hm.le).symm
      _ = Real.sqrt m*|ψ s| *Real.sqrt m := by ring
      _ ≤ A*B := ht
  have hclosed : IsClosed {s ∈ Icc (0 : ℝ) H | |ψ s| ≤ A*B/m} :=
    isClosed_Icc.isClosed_le hψ.continuousOn.abs continuousOn_const
  have hsub : Ioc (0 : ℝ) H ⊆ {s ∈ Icc (0 : ℝ) H | |ψ s| ≤ A*B/m} :=
    fun s hs => ⟨⟨hs.1.le,hs.2⟩,hposbound s hs⟩
  intro s hs
  have hmem : s ∈ closure (Ioc (0 : ℝ) H) := by rwa [closure_Ioc hH.ne]
  exact (closure_minimal hsub hclosed hmem).2

end CriticalCollapse.BnChainB
