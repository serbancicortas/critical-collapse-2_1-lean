module

public import CriticalCollapse.Proofs.LocexLean.JetScalar

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Finset Loc4 Loc4b

/-- Binomial convolution of derivative sequences,.
Repeated convolution is the iterated-binomial form of the displayed multinomial sums. -/
def jetProduct (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), (n.choose i : ℝ)*(f (n-i)*g i)

/-- Radial derivative sequence at a point, and L.390–404.
At p=(0,t), this is the centre jet sequence; derivatives are within D. -/
noncomputable def radialSequence (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (n : ℕ) : ℝ := (partialU D)^[n] f p

/-- Graph node LOCEX-JET: binomial convolution
respects equality of the finite derivative ranges that it actually consumes. -/
theorem locexJet_product_congr {n : ℕ} {f g f' g' : ℕ → ℝ}
    (hf : ∀ i ≤ n, f i = f' i) (hg : ∀ i ≤ n, g i = g' i) :
    jetProduct f g n = jetProduct f' g' n := by
  unfold jetProduct
  apply sum_congr rfl
  intro i hi
  rw [hf (n-i) (by omega),hg i (by have := mem_range.mp hi; omega)]

/-- Graph node LOCEX-JET: the within-domain
finite jet of a product is the exact binomial convolution. -/
theorem locexJet_sequence_mul {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (n : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    radialSequence D (fun q => f q*g q) p n =
      jetProduct (radialSequence D f p) (radialSequence D g p) n :=
  locexJet_product_rule hD n hf hg hp

/-- Graph node LOCEX-JET: four factors give the
exact balanced iterated-binomial form of the four-index multinomial sum. -/
theorem locexJet_sequence_four {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (n : ℕ) {f g h j : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D)
    (hh : ContDiffOn ℝ n h D) (hj : ContDiffOn ℝ n j D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    radialSequence D (fun q => (f q*g q)*(h q*j q)) p n =
      jetProduct (jetProduct (radialSequence D f p) (radialSequence D g p))
        (jetProduct (radialSequence D h p) (radialSequence D j p)) n := by
  rw [locexJet_sequence_mul hD n (hf.mul hg) (hh.mul hj) hp]
  apply locexJet_product_congr
  · intro k hk
    exact locexJet_sequence_mul hD k (hf.of_le (by exact_mod_cast hk))
      (hg.of_le (by exact_mod_cast hk)) hp
  · intro k hk
    exact locexJet_sequence_mul hD k (hh.of_le (by exact_mod_cast hk))
      (hj.of_le (by exact_mod_cast hk)) hp

/-- Graph node LOCEX-JET: three factors give the
exact iterated-binomial form of the three-index multinomial sum. -/
theorem locexJet_sequence_three {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (n : ℕ) {f g h : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) (hh : ContDiffOn ℝ n h D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    radialSequence D (fun q => (f q*g q)*h q) p n =
      jetProduct (jetProduct (radialSequence D f p) (radialSequence D g p))
        (radialSequence D h p) n := by
  rw [locexJet_sequence_mul hD n (hf.mul hg) hh hp]
  apply locexJet_product_congr
  · intro k hk
    exact locexJet_sequence_mul hD k (hf.of_le (by exact_mod_cast hk))
      (hg.of_le (by exact_mod_cast hk)) hp
  · intro _ _; rfl

/-- Graph node LOCEX-JET: addition of finite jets. -/
theorem locexJet_sequence_add {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (n : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    radialSequence D (fun q => f q+g q) p n = radialSequence D f p n+radialSequence D g p n := by
  simpa only [radialSequence,← partialU_eq_dirD] using iterate_dirD_add (e := (1,0)) hD n hf hg hp

/-- Graph node LOCEX-JET: subtraction of finite jets. -/
theorem locexJet_sequence_sub {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (n : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    radialSequence D (fun q => f q-g q) p n = radialSequence D f p n-radialSequence D g p n := by
  have hc : EqOn (fun q => f q-g q) (fun q => f q+(-1)*g q) D := by intro q _; ring
  have hg' : ContDiffOn ℝ n (fun q => (-1)*g q) D := contDiffOn_const.mul hg
  unfold radialSequence
  rw [iterU_congr n hc hp]
  have ha := locexJet_sequence_add hD n hf hg' hp
  have hm := locexJet_iterU_const_mul hD n hg (-1) hp
  dsimp only at hm
  change (partialU D)^[n] (fun q => f q+(-1)*g q) p = _ at ha
  unfold radialSequence at ha
  rw [ha,hm]
  ring

end CriticalCollapse.LocexLean
