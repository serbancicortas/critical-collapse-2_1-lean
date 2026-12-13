module

public import CriticalCollapse.Proofs.GtCt14d.JetBounds
public import CriticalCollapse.Proofs.GtCt14d.ScalarSource

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtCt14 Loc4b

/-- Graph node GT-22#higher-order-induction:
reciprocal coefficient jets have a uniform bound at every finite order.
The bound is selected from n, r₀ and the input jet bound before the domain
or function. The landed JetDist carrier records all ordered within-domain
partials through n; no global ContDiff premise is imposed. -/
theorem gt22_inverseJets_uniform (n : ℕ) (r₀ C : ℝ) (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ B ≥ 0, ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D → ∀ f : ℝ × ℝ → ℝ,
      ContDiffOn ℝ n f D → JetDist n D f (fun _ => 0) C →
      (∀ p ∈ D, r₀ ≤ f p) → JetDist n D (fun p => (f p)⁻¹) (fun _ => 0) B := by
  induction n with
  | zero =>
    refine ⟨r₀⁻¹,by positivity,?_⟩
    intro D hD f cf bf hf p hp
    simp only [sub_zero]
    rw [abs_of_pos (inv_pos.mpr (hr₀.trans_le (hf p hp)))]
    exact inv_anti₀ hr₀ (hf p hp)
  | succ n ih =>
    obtain ⟨B,hB,hInv⟩ := ih
    let K := 2^n*(2^n*B*B)*C
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨r₀⁻¹+K,by positivity,?_⟩
    intro D hD f cf bf hf
    have hne : ∀ p ∈ D, f p ≠ 0 := fun p hp => (hr₀.trans_le (hf p hp)).ne'
    have cfN : ContDiffOn ℝ n f D := cf.of_le (by norm_cast; omega)
    have ci : ContDiffOn ℝ n (fun p => (f p)⁻¹) D := cfN.inv hne
    have bi := hInv D hD f cfN bf.lower hf
    have bs := jetBound_mul hD hB hB ci ci bi bi
    have h0 : ∀ p ∈ D, |(f p)⁻¹| ≤ r₀⁻¹+K := by
      intro p hp
      rw [abs_of_pos (inv_pos.mpr (hr₀.trans_le (hf p hp)))]
      exact (inv_anti₀ hr₀ (hf p hp)).trans (le_add_of_nonneg_right hK)
    have hd : ∀ d : Bool,
        JetDist n D (pd D d (fun p => (f p)⁻¹)) (fun _ => 0) (r₀⁻¹+K) := by
      intro d
      have bp := jetBound_mul hD (by positivity : 0 ≤ 2^n*B*B) hC
        (ci.mul ci) (pd_contDiffOn hD cf d) bs (bf.pd_zero d)
      have bn := jetDist_neg hD ((ci.mul ci).mul (pd_contDiffOn hD cf d)) contDiffOn_const bp
      have bn' : JetDist n D (fun p => -((f p)⁻¹*(f p)⁻¹*pd D d f p)) (fun _ => 0) K := by
        simpa only [neg_zero,K,mul_assoc] using bn
      apply (bn'.mono (le_add_of_nonneg_left (inv_nonneg.mpr hr₀.le))).congr
        (fun p hp => ?_) (fun _ _ => rfl)
      rw [pd_inv hD (cf.differentiableOn (by simp)) d hp (hne p hp)]
      ring
    rw [jetDist_zero_succ]
    exact ⟨h0,by simpa [pd] using hd true,by simpa [pd] using hd false⟩

/-- Graph node GT-22#higher-order-induction:
exponential coefficient jets are uniformly bounded at every finite order
using the zeroth-order bound on exp(omega) and the omega jet bound. Thus no
interior top-order lapse size enters the mixed-derivative coefficients. -/
theorem gt22_expJets_uniform (n : ℕ) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ B ≥ 0, ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D → ∀ f : ℝ × ℝ → ℝ,
      ContDiffOn ℝ n f D → JetDist n D f (fun _ => 0) C →
      (∀ p ∈ D, Real.exp (f p) ≤ L) →
      JetDist n D (fun p => Real.exp (f p)) (fun _ => 0) B := by
  induction n with
  | zero =>
    refine ⟨L,hL,?_⟩
    intro D hD f cf bf hf p hp
    simpa only [sub_zero,abs_of_pos (Real.exp_pos _)] using hf p hp
  | succ n ih =>
    obtain ⟨B,hB,hExp⟩ := ih
    let K := 2^n*B*C
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨L+K,by positivity,?_⟩
    intro D hD f cf bf hf
    have cfN : ContDiffOn ℝ n f D := cf.of_le (by norm_cast; omega)
    have ce := cfN.exp
    have be := hExp D hD f cfN bf.lower hf
    have hd : ∀ d : Bool, JetDist n D (pd D d (fun p => Real.exp (f p))) (fun _ => 0) (L+K) := by
      intro d
      have bp := jetBound_mul hD hB hC ce (pd_contDiffOn hD cf d) be (bf.pd_zero d)
      apply (bp.mono (show K ≤ L+K by linarith)).congr
        (fun p hp => ?_) (fun _ _ => rfl)
      exact (pd_exp hD (cf.differentiableOn (by simp)) d hp).symm
    rw [jetDist_zero_succ]
    exact ⟨fun p hp => by rw [abs_of_pos (Real.exp_pos _)]; exact (hf p hp).trans (le_add_of_nonneg_right hK),
      by simpa [pd] using hd true,by simpa [pd] using hd false⟩

end CriticalCollapse.GtCore148
