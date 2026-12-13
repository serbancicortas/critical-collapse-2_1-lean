module

public import CriticalCollapse.Proofs.GtCt14d.JetAlgebra

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b

/-- Graph node GT-CT-14 (proof L.356–362): packaging bounds through order one. -/
theorem jetBound_one {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (h0 : ∀ p ∈ D, |f p| ≤ B) (h1 : ∀ p ∈ D, ∀ d, |pd D d f p| ≤ B) :
    JetDist 1 D f (fun _ => 0) B := by
  rw [jetDist_zero_succ]
  exact ⟨h0, jetDist_zero_of_bound (fun p hp => h1 p hp true),
    jetDist_zero_of_bound (fun p hp => h1 p hp false)⟩

/-- Graph node GT-CT-14 (proof L.356–362): packaging bounds through order two. -/
theorem jetBound_two {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (h0 : ∀ p ∈ D, |f p| ≤ B) (h1 : ∀ p ∈ D, ∀ d, |pd D d f p| ≤ B)
    (h2 : ∀ p ∈ D, ∀ a b, |pd D a (pd D b f) p| ≤ B) :
    JetDist 2 D f (fun _ => 0) B := by
  rw [jetDist_zero_succ]
  exact ⟨h0, jetBound_one (fun p hp => h1 p hp true) (fun p hp d => h2 p hp d true),
    jetBound_one (fun p hp => h1 p hp false) (fun p hp d => h2 p hp d false)⟩

/-- Graph node GT-CT-14 (proof L.356–362): multiplying two uniformly bounded classical jets. -/
theorem jetBound_mul {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {n : ℕ}
    {f g : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (cf : ContDiffOn ℝ n f D) (cg : ContDiffOn ℝ n g D)
    (bf : JetDist n D f (fun _ => 0) A) (bg : JetDist n D g (fun _ => 0) B) :
    JetDist n D (fun q => f q * g q) (fun _ => 0) (2 ^ n * A * B) := by
  have hh := jetDist_mul hu hA hB cf contDiffOn_const cg contDiffOn_const
    bf (JetDist.refl (n := n) (f := fun _ => (0 : ℝ)) le_rfl) bf bg
  simpa only [zero_mul, add_zero, mul_assoc] using hh

/-- Graph node GT-CT-14 (proof L.356–362): multiplication by a constant on classical jets. -/
theorem jetDist_const_mul {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) :
    ∀ {n : ℕ} {f g : ℝ × ℝ → ℝ} {ε : ℝ}, ContDiffOn ℝ n f D → ContDiffOn ℝ n g D →
      JetDist n D f g ε → ∀ c : ℝ,
      JetDist n D (fun q => c * f q) (fun q => c * g q) (|c| * ε)
  | 0, f, g, ε, _, _, h, c => by
      intro p hp
      calc _ = |c| * |f p - g p| := by rw [← mul_sub, abs_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h p hp) (abs_nonneg _)
  | n + 1, f, g, ε, cf, cg, h, c => by
      have hd : ∀ d : Bool, JetDist n D (pd D d (fun q => c * f q))
          (pd D d (fun q => c * g q)) (|c| * ε) := by
        intro d
        exact (jetDist_const_mul hu (pd_contDiffOn hu cf d) (pd_contDiffOn hu cg d) (h.pd d) c).congr
          (fun p hp => (pd_const_mul hu (cf.differentiableOn (by simp)) c d hp).symm)
          (fun p hp => (pd_const_mul hu (cg.differentiableOn (by simp)) c d hp).symm)
      refine ⟨?_, hd true, hd false⟩
      intro p hp
      calc _ = |c| * |f p - g p| := by rw [← mul_sub, abs_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h.zero p hp) (abs_nonneg _)

/-- Graph node GT-CT-14 (proof L.356–362): negation preserves jet distances. -/
theorem jetDist_neg {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {n : ℕ}
    {f g : ℝ × ℝ → ℝ} {ε : ℝ} (cf : ContDiffOn ℝ n f D) (cg : ContDiffOn ℝ n g D)
    (h : JetDist n D f g ε) : JetDist n D (fun q => -f q) (fun q => -g q) ε := by
  simpa only [neg_one_mul, abs_neg, abs_one, one_mul] using jetDist_const_mul hu cf cg h (-1)

end CriticalCollapse.GtCt14
