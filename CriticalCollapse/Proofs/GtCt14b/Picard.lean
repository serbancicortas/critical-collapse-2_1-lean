module

public import CriticalCollapse.Proofs.GtCt14.Limit
public import CriticalCollapse.Proofs.GtCt14.FixedPoint

/-!
# GT-CT-14, steps 1 and 5: the Picard iteration on a closed set of triples

 (closed set), L.358–362 (contraction and Banach's fixed point
theorem), (LOCEX-EX: "the GT-CT-14 contraction run as a Picard iteration").

The distance is recorded as a bound predicate `JetDist n T f g ε`: every ordered within-`T`
coordinate partial of order `≤ n` of `f` and `g` differ by at most `ε` on `T`. This is the
product of the `C³, C², C²` sup-norms of L.343 (in max form). The abstract Picard theorem below
uses only: the set is closed under uniform convergence of jets, the map sends it into itself, the
map halves `JetDist`, and the set is nonempty.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Filter Topology

/-- `JetDist n T f g ε`: all ordered within-`T` coordinate partials of order `≤ n` of `f` and `g`
differ by at most `ε` on `T` (the `Cⁿ(T)` sup-norm distance of,
max form). -/
def JetDist : ℕ → Set (ℝ × ℝ) → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ → Prop
  | 0, T, f, g, ε => ∀ p ∈ T, |f p - g p| ≤ ε
  | n + 1, T, f, g, ε => (∀ p ∈ T, |f p - g p| ≤ ε) ∧
      JetDist n T (partialU T f) (partialU T g) ε ∧ JetDist n T (partialV T f) (partialV T g) ε

theorem JetDist.zero {T : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {ε : ℝ} :
    ∀ {n : ℕ}, JetDist n T f g ε → ∀ p ∈ T, |f p - g p| ≤ ε
  | 0, h => h
  | _ + 1, h => h.1

theorem JetDist.mono {T : Set (ℝ × ℝ)} :
    ∀ {n : ℕ} {f g : ℝ × ℝ → ℝ} {ε ε' : ℝ}, ε ≤ ε' → JetDist n T f g ε → JetDist n T f g ε'
  | 0, _, _, _, _, hε, h => fun p hp => (h p hp).trans hε
  | _ + 1, _, _, _, _, hε, h =>
      ⟨fun p hp => (h.1 p hp).trans hε, JetDist.mono hε h.2.1, JetDist.mono hε h.2.2⟩

theorem JetDist.symm {T : Set (ℝ × ℝ)} :
    ∀ {n : ℕ} {f g : ℝ × ℝ → ℝ} {ε : ℝ}, JetDist n T f g ε → JetDist n T g f ε
  | 0, _, _, _, h => fun p hp => by rw [abs_sub_comm]; exact h p hp
  | _ + 1, _, _, _, h =>
      ⟨fun p hp => by rw [abs_sub_comm]; exact h.1 p hp, JetDist.symm h.2.1, JetDist.symm h.2.2⟩

theorem JetDist.refl {T : Set (ℝ × ℝ)} :
    ∀ {n : ℕ} {f : ℝ × ℝ → ℝ} {ε : ℝ}, 0 ≤ ε → JetDist n T f f ε
  | 0, _, _, hε => fun p _ => by simpa using hε
  | _ + 1, _, _, hε => ⟨fun p _ => by simpa using hε, JetDist.refl hε, JetDist.refl hε⟩

theorem JetDist.trans {T : Set (ℝ × ℝ)} :
    ∀ {n : ℕ} {f g h : ℝ × ℝ → ℝ} {a b : ℝ}, JetDist n T f g a → JetDist n T g h b →
      JetDist n T f h (a + b)
  | 0, _, _, _, _, _, h₁, h₂ => fun p hp =>
      (abs_sub_le _ _ _).trans (add_le_add (h₁ p hp) (h₂ p hp))
  | _ + 1, _, _, _, _, _, h₁, h₂ =>
      ⟨fun p hp => (abs_sub_le _ _ _).trans (add_le_add (h₁.1 p hp) (h₂.1 p hp)),
        JetDist.trans h₁.2.1 h₂.2.1, JetDist.trans h₁.2.2 h₂.2.2⟩

/-- A uniform jet limit inherits eventual `JetDist` bounds. -/
theorem JetDist.of_limit {T : Set (ℝ × ℝ)} :
    ∀ {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ} {ε : ℝ}, UniformJetLimit n T fs f →
      (∀ᶠ m in atTop, JetDist n T g (fs m) ε) → JetDist n T g f ε
  | 0, _, _, _, _, hl, hd => fun p hp =>
      le_of_tendsto ((tendsto_const_nhds.sub (hl.tendsto_at hp)).abs)
        (hd.mono fun _ hm => hm p hp)
  | _ + 1, _, _, _, _, hl, hd =>
      ⟨fun p hp => le_of_tendsto ((tendsto_const_nhds.sub (hl.1.tendsto_at hp)).abs)
          (hd.mono fun _ hm => hm.1 p hp),
        JetDist.of_limit hl.2.1 (hd.mono fun _ hm => hm.2.1),
        JetDist.of_limit hl.2.2 (hd.mono fun _ hm => hm.2.2)⟩

/-- Geometric `JetDist` bounds give uniformly Cauchy jets. -/
theorem uniformJetCauchy_of_jetDist {T : Set (ℝ × ℝ)} {A : ℝ} :
    ∀ {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ},
      (∀ k m, k ≤ m → JetDist n T (fs k) (fs m) (A * (1 / 2) ^ k)) → UniformJetCauchy n T fs := by
  have hc : ∀ {fs : ℕ → ℝ × ℝ → ℝ}, (∀ k m, k ≤ m → ∀ p ∈ T, |fs k p - fs m p| ≤ A * (1 / 2) ^ k) →
      UniformCauchySeqOn fs atTop T := by
    intro fs h
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have ht : Tendsto (fun k : ℕ => A * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul A
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨N, fun m hm k hk p hp => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m k with hmk | hkm
    · exact (h m k hmk p hp).trans_lt (hN m hm)
    · rw [abs_sub_comm]; exact (h k m hkm p hp).trans_lt (hN k hk)
  intro n
  induction n with
  | zero => intro fs h; exact hc fun k m hkm => h k m hkm
  | succ n ih =>
      intro fs h
      exact ⟨hc fun k m hkm => (h k m hkm).1, ih fun k m hkm => (h k m hkm).2.1,
        ih fun k m hkm => (h k m hkm).2.2⟩

/-- Continuous jets on a compact carrier are at finite `JetDist`. -/
theorem exists_jetDist {T : Set (ℝ × ℝ)} (hT : IsCompact T) (hu : UniqueDiffOn ℝ T) :
    ∀ (n : ℕ) {f g : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f T → ContDiffOn ℝ n g T →
      ∃ ε, JetDist n T f g ε := by
  have h0 : ∀ {f g : ℝ × ℝ → ℝ}, ContinuousOn f T → ContinuousOn g T →
      ∃ ε, ∀ p ∈ T, |f p - g p| ≤ ε := by
    intro f g hf hg
    obtain ⟨C, hC⟩ := hT.exists_bound_of_continuousOn (hf.sub hg)
    exact ⟨C, fun p hp => by simpa [Real.norm_eq_abs] using hC p hp⟩
  intro n
  induction n with
  | zero =>
      intro f g hf hg
      exact h0 hf.continuousOn hg.continuousOn
  | succ n ih =>
      intro f g hf hg
      obtain ⟨a, ha⟩ := h0 hf.continuousOn hg.continuousOn
      obtain ⟨b, hb⟩ := ih (Calc.contDiffOn_partialU hu hf) (Calc.contDiffOn_partialU hu hg)
      obtain ⟨c, hc⟩ := ih (Calc.contDiffOn_partialV hu hf) (Calc.contDiffOn_partialV hu hg)
      refine ⟨max a (max b c), fun p hp => (ha p hp).trans (le_max_left _ _),
        hb.mono ((le_max_left _ _).trans (le_max_right _ _)),
        hc.mono ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The `C³ × C² × C²` distance of two triples (max form). -/
def TripleDist (T : Set (ℝ × ℝ)) (X Y : Triple) (ε : ℝ) : Prop :=
  JetDist 3 T X.1 Y.1 ε ∧ JetDist 2 T X.2.1 Y.2.1 ε ∧ JetDist 2 T X.2.2 Y.2.2 ε

theorem TripleDist.mono {T : Set (ℝ × ℝ)} {X Y : Triple} {ε ε' : ℝ} (hε : ε ≤ ε')
    (h : TripleDist T X Y ε) : TripleDist T X Y ε' :=
  ⟨h.1.mono hε, h.2.1.mono hε, h.2.2.mono hε⟩

theorem TripleDist.symm {T : Set (ℝ × ℝ)} {X Y : Triple} {ε : ℝ}
    (h : TripleDist T X Y ε) : TripleDist T Y X ε :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem TripleDist.trans {T : Set (ℝ × ℝ)} {X Y Z : Triple} {a b : ℝ}
    (h₁ : TripleDist T X Y a) (h₂ : TripleDist T Y Z b) : TripleDist T X Z (a + b) :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem TripleDist.refl {T : Set (ℝ × ℝ)} {X : Triple} {ε : ℝ} (hε : 0 ≤ ε) :
    TripleDist T X X ε :=
  ⟨JetDist.refl hε, JetDist.refl hε, JetDist.refl hε⟩

/-- Uniform convergence of the `C³ × C² × C²` jets of a sequence of triples. -/
def TripleJetLimit (T : Set (ℝ × ℝ)) (Xs : ℕ → Triple) (X : Triple) : Prop :=
  UniformJetLimit 3 T (fun k => (Xs k).1) X.1 ∧ UniformJetLimit 2 T (fun k => (Xs k).2.1) X.2.1 ∧
    UniformJetLimit 2 T (fun k => (Xs k).2.2) X.2.2

/-- and L.362 (Banach's fixed point theorem, run as the Picard
iteration of): on a compact convex carrier `T ⊆ closure (interior T)` with
unique differentiability, let `B` be a nonempty set of `C³ × C² × C²(T)` triples, closed under
uniform convergence of the jets, mapped into itself by `Φ`, on which `Φ` halves the
`C³ × C² × C²` distance. Then `Φ` has a fixed point in `B` (on `T`). -/
theorem picard_fixedPoint {T : Set (ℝ × ℝ)} (hT : IsCompact T) (hconv : Convex ℝ T)
    (hu : UniqueDiffOn ℝ T) (hcl : T ⊆ closure (interior T)) (B : Set Triple)
    (Φ : Triple → Triple)
    (hreg : ∀ X ∈ B, ContDiffOn ℝ 3 X.1 T ∧ ContDiffOn ℝ 2 X.2.1 T ∧ ContDiffOn ℝ 2 X.2.2 T)
    (hclosed : ∀ (Xs : ℕ → Triple) (X : Triple), (∀ k, Xs k ∈ B) →
      ContDiffOn ℝ 3 X.1 T → ContDiffOn ℝ 2 X.2.1 T → ContDiffOn ℝ 2 X.2.2 T →
      TripleJetLimit T Xs X → X ∈ B)
    (hmaps : ∀ X ∈ B, Φ X ∈ B)
    (hcontr : ∀ X ∈ B, ∀ Y ∈ B, ∀ ε, TripleDist T X Y ε → TripleDist T (Φ X) (Φ Y) (ε / 2))
    (hne : B.Nonempty) :
    ∃ X ∈ B, EqOn X.1 (Φ X).1 T ∧ EqOn X.2.1 (Φ X).2.1 T ∧ EqOn X.2.2 (Φ X).2.2 T := by
  obtain ⟨X₀, hX₀⟩ := hne
  set Xs : ℕ → Triple := fun k => Φ^[k] X₀ with hXs
  have hmem : ∀ k, Xs k ∈ B := by
    intro k
    induction k with
    | zero => exact hX₀
    | succ k ih =>
        simp only [hXs, Function.iterate_succ_apply']
        exact hmaps _ ih
  have hsucc : ∀ k, Xs (k + 1) = Φ (Xs k) := fun k => by
    simp only [hXs, Function.iterate_succ_apply']
  -- the first step has finite distance
  obtain ⟨hr₀, hω₀, hφ₀⟩ := hreg X₀ hX₀
  obtain ⟨hr₁, hω₁, hφ₁⟩ := hreg (Φ X₀) (hmaps X₀ hX₀)
  obtain ⟨a, ha⟩ := exists_jetDist hT hu 3 hr₀ hr₁
  obtain ⟨b, hb⟩ := exists_jetDist hT hu 2 hω₀ hω₁
  obtain ⟨c, hc⟩ := exists_jetDist hT hu 2 hφ₀ hφ₁
  set ε₀ := max 0 (max a (max b c)) with hε₀
  have hε₀0 : 0 ≤ ε₀ := le_max_left _ _
  have hstep0 : TripleDist T (Xs 0) (Xs 1) ε₀ :=
    ⟨ha.mono ((le_max_left _ _).trans (le_max_right _ _)),
      hb.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
      hc.mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  have hstep : ∀ k, TripleDist T (Xs k) (Xs (k + 1)) (ε₀ * (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, mul_one] using hstep0
    | succ k ih =>
        have := hcontr _ (hmem k) _ (hmem (k + 1)) _ ih
        rw [← hsucc k, ← hsucc (k + 1)] at this
        convert this using 1
        ring
  have hgeom : ∀ k m, TripleDist T (Xs k) (Xs (k + m))
      (2 * ε₀ * (1 / 2) ^ k - 2 * ε₀ * (1 / 2) ^ (k + m)) := by
    intro k m
    induction m with
    | zero => simpa using TripleDist.refl (T := T) (X := Xs k) (le_refl (0 : ℝ))
    | succ m ih =>
        have := ih.trans (hstep (k + m))
        rw [← add_assoc]
        convert this using 1
        ring
  have hcauchy : ∀ k m, k ≤ m → TripleDist T (Xs k) (Xs m) (2 * ε₀ * (1 / 2) ^ k) := by
    intro k m hkm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have h0 : 0 ≤ 2 * ε₀ * (1 / 2 : ℝ) ^ (k + j) := by positivity
    exact (hgeom k j).mono (by linarith)
  -- the limit
  have hconvT := hconv
  obtain ⟨r, hr, hrl⟩ := exists_contDiffOn_uniformJetLimit hconvT hu hcl 3 (fun k => (Xs k).1)
    (fun k => (hreg _ (hmem k)).1) (uniformJetCauchy_of_jetDist fun k m hkm => (hcauchy k m hkm).1)
  obtain ⟨w, hw, hwl⟩ := exists_contDiffOn_uniformJetLimit hconvT hu hcl 2 (fun k => (Xs k).2.1)
    (fun k => (hreg _ (hmem k)).2.1)
    (uniformJetCauchy_of_jetDist fun k m hkm => (hcauchy k m hkm).2.1)
  obtain ⟨f, hf, hfl⟩ := exists_contDiffOn_uniformJetLimit hconvT hu hcl 2 (fun k => (Xs k).2.2)
    (fun k => (hreg _ (hmem k)).2.2)
    (uniformJetCauchy_of_jetDist fun k m hkm => (hcauchy k m hkm).2.2)
  set X : Triple := (r, w, f) with hX
  have hXB : X ∈ B := hclosed Xs X hmem hr hw hf ⟨hrl, hwl, hfl⟩
  have hdistX : ∀ k, TripleDist T (Xs k) X (2 * ε₀ * (1 / 2) ^ k) := by
    intro k
    have hev : ∀ᶠ m in atTop, TripleDist T (Xs k) (Xs m) (2 * ε₀ * (1 / 2) ^ k) :=
      eventually_atTop.2 ⟨k, fun m hm => hcauchy k m hm⟩
    exact ⟨JetDist.of_limit hrl (hev.mono fun m hm => hm.1),
      JetDist.of_limit hwl (hev.mono fun m hm => hm.2.1),
      JetDist.of_limit hfl (hev.mono fun m hm => hm.2.2)⟩
  have hfix : ∀ k, TripleDist T (Φ X) X (2 * ε₀ * (1 / 2) ^ k) := by
    intro k
    have h1 := hcontr _ hXB _ (hmem k) _ (hdistX k).symm
    rw [← hsucc k] at h1
    have h2 := h1.trans (hdistX (k + 1))
    convert h2 using 1
    ring
  have hzero : ∀ {g h : ℝ × ℝ → ℝ}, (∀ k : ℕ, ∀ p ∈ T, |g p - h p| ≤ 2 * ε₀ * (1 / 2) ^ k) →
      EqOn g h T := by
    intro g h hk p hp
    have ht : Tendsto (fun k : ℕ => 2 * ε₀ * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 * ε₀)
    have hle : |g p - h p| ≤ 0 := ge_of_tendsto ht (Eventually.of_forall fun k => hk k p hp)
    have := abs_nonpos_iff.1 hle
    linarith
  refine ⟨X, hXB, ?_, ?_, ?_⟩
  · exact (hzero fun k => (hfix k).1.zero).symm
  · exact (hzero fun k => (hfix k).2.1.zero).symm
  · exact (hzero fun k => (hfix k).2.2.zero).symm

end CriticalCollapse.GtCt14
